"""
REC Active BMS live monitor  (READ-ONLY: it only sends '?' queries)

Left:  tall cell-voltage bars with the BMS voltage settings drawn as dashed levels.
Right: round pack-voltage dial with colour zones, plus state of charge, current,
       cell spread and temperatures around it.
Bottom: rolling history plots (about 5 minutes).
Settings...: edit voltage setpoints and calibration (WRITES to the BMS - each change is
             confirmed, written, then read back to verify).

Needs:  python -m pip install pyserial
Run:    python bms_monitor.py
Close the REC PC software first - only one program can use the COM port.
"""
import collections
import math
import queue
import struct
import threading
import time
import tkinter as tk
from tkinter import filedialog, messagebox, ttk

import serial
from serial.tools import list_ports

# ---- defaults (found with your unit) ---------------------------------------
DEFAULT_PORT = "COM3"
DEFAULT_BAUD = 56000
DEFAULT_ADDR = 2
POLL_SECONDS = 1.0        # BMS only measures cells ~0.8 times per second
HISTORY = 300             # points kept in the plots (~5 minutes)
CELL_AXIS = (2.4, 3.8)    # cell chart range in volts (LiFePO4); the dial uses this x number of cells
SETTINGS_REFRESH = 30     # re-read the BMS voltage settings every N updates

# Reference lines on the cell chart: (BMS setting name, colour)
LEVELS = [("CMAX", "#f85149"), ("BVOL", "#f778ba"), ("CHAR", "#3fb950"),
          ("BMIN", "#a78bfa"), ("CMIN", "#f85149")]
# Tick marks / legend on the dial (adds CLOW, where the discharge current starts to taper)
DIAL_LEVELS = [("CMAX", "#f85149"), ("BVOL", "#f778ba"), ("CHAR", "#3fb950"),
               ("BMIN", "#a78bfa"), ("CLOW", "#9aa4b2"), ("CMIN", "#f85149")]
LEVEL_NAMES = {"CMAX": "Cell Over Voltage", "BVOL": "Balance End", "CHAR": "End of Charge",
               "BMIN": "Balance Min", "CLOW": "Cell Low", "CMIN": "Cell Minimum"}
SETTING_KEYS = ["CMAX", "BVOL", "CHAR", "BMIN", "CLOW", "CMIN", "TMAX", "CAPA", "MODE", "SOCH"]
# Used until the real values are read from the BMS (the values your unit reported)
DEFAULT_LIMITS = {"CMAX": 3.65, "BVOL": 3.70, "CHAR": 3.50, "BMIN": 3.30,
                  "CLOW": 2.90, "CMIN": 2.50, "TMAX": 55.0}

# Editable settings (from the manual's RS-485 table): (key, name, (min, max), decimals written)
CHEM_NAMES = {1: "Li-Po (Kokam high power)", 2: "Li-Po (Kokam high capacity)", 3: "LiFePO4",
              4: "A123", 5: "Li-ion NMC/LiMn2O4", 6: "LTO", 7: "Li-ideal"}   # manual, Table 10
MODE_CHOICES = [(1, "1 - under + over voltage"), (2, "2 - under-voltage only")]
CHEM_CHOICES = [(v, f"{v} - {n}") for v, n in CHEM_NAMES.items()]
CANS_CHOICES = [
    (0, "100k, 11-bit"), (1, "125k, 11-bit"), (2, "250k, 11-bit"),
    (3, "500k, 11-bit (default)"), (4, "1M, 11-bit"),
    (128, "100k, 29-bit"), (129, "125k, 29-bit"), (130, "250k, 29-bit"),
    (131, "500k, 29-bit"), (132, "1M, 29-bit"),
]
# (key, label, (lo, hi), decimals, choices). choices=None means a free-text numeric field;
# otherwise it's a [(value, shown label), ...] list and the field is a locked dropdown.
EDIT_SECTIONS = [
    ("Voltage setpoints", [
        ("CMAX", "Cell Over Voltage (trip)", (2.0, 4.30), 3, None),
        ("MAXH", "Cell Over Voltage hysteresis", (0.005, 2.0), 3, None),
        ("CHAR", "End of Charge", (2.0, 4.30), 3, None),
        ("CHIS", "End of Charge hysteresis", (0.005, 2.0), 3, None),
        ("CFVC", "Maximum cell float voltage coefficient", (0.0, 1.0), 3, None),
        ("CLOW", "Cell Low (discharge taper)", (1.8, 4.20), 3, None),
        ("CMIN", "Cell Minimum (under-voltage trip)", (1.8, 4.00), 3, None),
        ("MINH", "Cell Minimum hysteresis", (0.005, 2.0), 3, None),
    ], "Volts per cell unless noted. Order must stay Cell Minimum < Cell Low < End of Charge < Cell Over Voltage. "
       "Each hysteresis is the gap the BMS waits for before clearing the matching trip, so it doesn't flicker on and off."),
    ("Temperature", [
        ("TMAX", "Cell over temperature switch-off (\u00b0C)", (-20.0, 65.0), 1, None),
        ("TMIN", "Under-temperature charging disable (\u00b0C)", (-30.0, 65.0), 1, None),
    ], "The BMS unit's own over-temperature limit (TBAL, BMTH) is on the Balancing tab, since balancing heat is what "
       "usually drives it up."),
    ("Balancing", [
        ("BMIN", "Balance Min (start, volts per cell)", (2.5, 4.30), 3, None),
        ("BVOL", "Balance End (volts per cell)", (2.5, 4.30), 3, None),
        ("UBDI", "End-of-charge cell difference allowed (V)", (0.001, 0.025), 3, None),
        ("RAZL", "Cells max difference, alarm 3 (V)", (0.005, 1.0), 3, None),
        ("TBAL", "BMS over-temperature switch-off (\u00b0C)", (-20.0, 65.0), 1, None),
        ("BMTH", "BMS over-temperature hysteresis (\u00b0C)", (1.0, 30.0), 1, None),
    ], "Balancing starts when the highest cell is above Balance Min while charging (more than 0.2 A) and always "
       "runs for any cell above Balance End. The BMS unit's own temperature limit protects it from balancing heat."),
    ("Battery pack", [
        ("CAPA", "Battery pack capacity (Ah)", (1.0, 3000.0), 1, None),
        ("CHEM", "Chemistry", (1, 7), 0, CHEM_CHOICES),
        ("SOCH", "SOC end-of-charge hysteresis", (0.005, 0.99), 3, None),
    ], "Capacity and chemistry drive the BMS's own SOC/SOH calculation - these should match your actual pack."),
    ("Victron / Wakespeed", [
        ("MODE", "MAIN relay task", (1, 2), 0, MODE_CHOICES),
        ("CHAC", "Charge coefficient (x Capacity = max charge current)", (0.01, 5.0), 3, None),
        ("DCHC", "Discharge coefficient (x Capacity = max discharge current)", (0.01, 5.0), 3, None),
        ("STRN", "Number of inverter/charger devices on the bus", (1, 6), 0, None),
        ("MAXC", "Maximum charge current per device (A)", (5.0, 420.0), 1, None),
        ("MAXD", "Maximum discharge current per device (A)", (5.0, 420.0), 1, None),
        ("CANS", "CAN bit-rate / ID length", (0, 132), 0, CANS_CHOICES),
    ], "CANS changes the live CAN bus speed to your Victron GX device or Wakespeed regulator - they must be set to "
       "match, or communication with them stops (this program's own RS-485 link is a separate bus and is not "
       "affected by it). The manual's GX-settings text calls this command 'CANF'; its own instruction table and the "
       "SW 2.94 changelog name it CANS, which is what this program sends - CANS is believed to be the current name."),
    ("Calibration", [
        ("CAL1", "Cell 1 voltage offset (V)", (-0.030, 0.030), 4, None),
        ("CAL2", "Cell 2 voltage offset (V)", (-0.030, 0.030), 4, None),
        ("CAL3", "Cell 3 voltage offset (V)", (-0.030, 0.030), 4, None),
        ("CAL4", "Cell 4 voltage offset (V)", (-0.030, 0.030), 4, None),
        ("IOJA", "Shunt coefficient (A per bit)", (0.0005, 0.5), 5, None),
        ("IOFF", "Current zero offset (A)", (-2.0, 2.0), 3, None),
    ], "Suggest = current offset + (meter reading - displayed cell voltage). Assumes the offset is added to the "
       "reading; if the error gets worse after applying, use the opposite sign."),
]
EDIT_ROWS = {k: (n, rng, dec, ch) for _, rows, _ in EDIT_SECTIONS for k, n, rng, dec, ch in rows}
ALL_KEYS = list(dict.fromkeys(SETTING_KEYS + list(EDIT_ROWS)))
INFO_KEYS = ["SERI", "HWVR", "SWVR", "CHEM"]       # unit information shown on the dial panel

# Every parameter "Save configuration" reads from the BMS, grouped and labelled as in the manual's Table 6.
# (key, label, unit, decimals). Diagnostic counters and RSBR/CANS are included for the record but are not
# editable anywhere in this program (RSBR/CANS change the comms link itself, so they are read-only here).
SAVE_MANIFEST = [
    ("VOLTAGE SETTINGS", [
        ("CMAX", "Cell over-voltage switch-off", "V", 3),
        ("MAXH", "Over-voltage switch-off hysteresis per cell", "V", 3),
        ("CMIN", "Cell-under voltage protection switch-off", "V", 3),
        ("MINH", "Under-voltage switch-off hysteresis per cell", "V", 3),
        ("CHAR", "Cell end of charging voltage", "V", 3),
        ("CHIS", "End of charging voltage hysteresis per cell", "V", 3),
        ("UBDI", "End of charging allowed cell voltage difference", "V", 3),
        ("CFVC", "Maximum cell float voltage coefficient", "", 3),
        ("RAZL", "Cells max difference", "V", 3),
        ("BMIN", "Balancing start voltage", "V", 3),
        ("BVOL", "Balance end voltage", "V", 3),
    ]),
    ("TEMPERATURE SETTINGS", [
        ("TMAX", "Cell over temperature switch-off", "\u00b0C", 1),
        ("TMIN", "Under-temperature charging disable", "\u00b0C", 1),
        ("TBAL", "BMS over-temperature switch-off", "\u00b0C", 1),
        ("BMTH", "BMS over-temperature switch-off hysteresis", "\u00b0C", 1),
    ]),
    ("CURRENT SETTINGS", [
        ("IOFF", "Current measurement zero offset", "A", 3),
        ("IOJA", "Voltage to current coefficient", "", 5),
    ]),
    ("BATTERY PACK SETTINGS", [
        ("CAPA", "Battery pack capacity", "Ah", 1),
        ("CHEM", "Li-ion chemistry (number)", "", 0),
        ("CYCL", "Number of full battery pack cycles made", "", 0),
    ]),
    ("SOC SETTINGS", [
        ("SOCH", "SOC end of charge hysteresis", "", 3),
    ]),
    ("VICTRON / WAKESPEED COMMUNICATION SETTINGS", [
        ("CHAC", "Charge coefficient", "1/h", 3),
        ("DCHC", "Discharge coefficient", "1/h", 3),
        ("STRN", "Number of inverter/charger devices on the bus", "", 0),
        ("MAXC", "Maximum charge current per inverter device", "A", 1),
        ("MAXD", "Maximum discharge current per inverter device", "A", 1),
        ("CLOW", "Cell under-voltage discharge protection", "V", 3),
        ("CANS", "CAN communication bit-rate code (read-only here)", "", 0),
    ]),
    ("ABMS SETTINGS", [
        ("MODE", "MAIN relay task (1 = under+over voltage, 2 = under-voltage only)", "", 0),
        ("CAL1", "Cell 1 calibration offset", "V", 4),
        ("CAL2", "Cell 2 calibration offset", "V", 4),
        ("CAL3", "Cell 3 calibration offset", "V", 4),
        ("CAL4", "Cell 4 calibration offset", "V", 4),
        ("RSBR", "RS-485 baud-rate selector, 1=56k 2=115k2 (read-only here)", "", 0),
    ]),
    ("DIAGNOSTIC COUNTERS (not configuration - kept for reference)", [
        ("VMAX", "Number of times a cell exceeded Cell Over Voltage", "", 0),
        ("VMIN", "Number of times a cell exceeded Cell Minimum", "", 0),
    ]),
]
SAVE_KEYS = [k for _, rows in SAVE_MANIFEST for k, *_ in rows]
ERRL_ENTRIES = 11     # the manual: "FIFO register of the last 11 errors"


def read_full_config(ser, addr, progress=None):
    """Reads every parameter in SAVE_MANIFEST, plus identification and the error log.
    progress(i, total), if given, is called after each read so the caller can show progress.
    Entirely read-only ('?' queries) - nothing is written to the BMS."""
    total = len(SAVE_KEYS) + 4 + ERRL_ENTRIES
    i = 0

    def tick():
        nonlocal i
        i += 1
        if progress:
            progress(i, total)

    ident = {}
    for key in ("IDN", "SERI", "HWVR", "SWVR"):
        t = read_text(ser, addr, "*IDN" if key == "IDN" else key)
        if t:
            ident[key] = t
        tick()
    values = {}
    for key in SAVE_KEYS:
        values[key] = read_setting(ser, addr, key)
        tick()
    errlog = []
    for _ in range(ERRL_ENTRIES):
        t = read_text(ser, addr, "ERRL")
        errlog.append(t)
        tick()
    return {"ident": ident, "values": values, "errlog": errlog}


def parse_errl_entry(text):
    """'xx,zz; hh:mm;dd.mm.yyyy' -> readable line, or the raw text if it doesn't parse."""
    if not text:
        return "(no reply)"
    try:
        nums, rest = text.split(";", 1)
        num_s, item_s = nums.split(",")
        num, item = int(num_s), int(item_s)
        when = rest.strip().replace(";", " ")
        if num == 0:
            return f"no error (raw: {text})"
        return f"error {num}: {ERRORS.get(num, 'unknown')}, item {item}, logged {when}"
    except (ValueError, IndexError):
        return f"(unparsed: {text})"


ERRORS = {
    1: "Cell over-voltage", 2: "Cell under-voltage", 3: "Cell imbalance too large",
    4: "Cell over-temperature", 5: "BMS over-temperature", 6: "Cell count / address not set",
    7: "Too cold to charge", 8: "Temperature sensor error", 9: "RS-485 communication error",
    10: "Cell short / fuse / measurement error", 11: "Main relay shorted",
    12: "Current measurement error / overcurrent", 13: "Wrong cell chemistry",
    14: "EEPROM data corruption", 15: "CAN baud rate error",
    16: "Internal communication failure", 17: "Current above limit",
}

# ---- colours ---------------------------------------------------------------
BG, PANEL, GRID = "#16181d", "#1f2229", "#343a46"
TEXT, DIM = "#e8eaed", "#8b93a1"
GOOD, WARN, BAD = "#3fb950", "#e3b341", "#f85149"
C_OK, C_HIGH, C_LOW = "#5b8def", "#f0883e", "#39c5cf"


# ---- protocol --------------------------------------------------------------
def crc16_arc(data):
    crc = 0
    for b in data:
        crc ^= b
        for _ in range(8):
            crc = (crc >> 1) ^ 0xA001 if crc & 1 else crc >> 1
    return crc


def frame(addr, instr):
    body = bytes([addr, 0x00, len(instr)]) + instr.encode("ascii")
    return b"\x55" + body + struct.pack(">H", crc16_arc(body)) + b"\xAA"


def parse(buf):
    """Split a byte stream into valid reply frames; returns list of payloads."""
    out, i = [], 0
    while i < len(buf):
        if buf[i] != 0x55 or i + 4 > len(buf):
            i += 1
            continue
        n = buf[i + 3]
        end = i + 4 + n + 3
        if end > len(buf):
            break
        body = buf[i + 1:i + 4 + n]
        crc = struct.unpack(">H", buf[i + 4 + n:i + 6 + n])[0]
        if buf[end - 1] == 0xAA and crc == crc16_arc(body):
            out.append(buf[i + 4:i + 4 + n])
        i = end
    return out


LAST_RAW = b""          # raw bytes received for the most recent query (used for write diagnostics)


def query(ser, addr, instr, want=2, timeout=1.0, settle=None):
    """Send one query, return payloads. Array replies = 2 frames (count, data).
    settle: if set, stop waiting this many seconds after the first frame arrives."""
    ser.reset_input_buffer()
    ser.write(frame(addr, instr))
    buf, frames = b"", []
    end = time.time() + timeout
    while time.time() < end:
        chunk = ser.read(256)
        if chunk:
            buf += chunk
            frames = parse(buf)
            if len(frames) >= want:
                break
            if frames and settle is not None:
                end = min(end, time.time() + settle)
    global LAST_RAW
    LAST_RAW = buf
    return frames


def read_setting(ser, addr, key):
    """Read one numeric setting such as CMAX; returns float or None."""
    f = query(ser, addr, key + "?", settle=0.15)
    try:
        return float(f[-1].decode("ascii").strip()) if f else None
    except (ValueError, UnicodeDecodeError):
        return None


def read_text(ser, addr, key):
    f = query(ser, addr, key + "?", settle=0.15)
    try:
        return f[-1].decode("ascii").strip() if f else None
    except UnicodeDecodeError:
        return None


def read_info(ser, addr):
    info = {}
    for key in INFO_KEYS:
        t = read_text(ser, addr, key)
        if t:
            info[key] = t
    if "CHEM" in info:
        try:
            info["CHEM"] = int(float(info["CHEM"]))
        except ValueError:
            del info["CHEM"]
    return info


def decode_wcib(frames):
    """WCIB? = which cell is being balanced. Reply format is undocumented, so accept
    ASCII text ('3' or '3.00000e0'), a single raw byte, or a 4-byte float.
    Returns (cell_number_or_None, raw_hex)."""
    if not frames:
        return None, ""
    p = frames[-1]
    raw = p.hex(" ")
    try:
        return int(round(float(p.decode("ascii").strip()))), raw
    except (ValueError, UnicodeDecodeError):
        pass
    if len(p) == 1:
        return p[0], raw
    if len(p) == 4:
        return int(round(struct.unpack("<f", p)[0])), raw
    return None, raw


def read_many(ser, addr, keys):
    got = {k: read_setting(ser, addr, k) for k in keys}
    return {k: v for k, v in got.items() if v is not None}


def sci5(v):
    """3.65 -> '3.65000e0' (the style the BMS uses when it reports values)."""
    mant, exp = f"{v:.5e}".split("e")
    return f"{mant}e{int(exp)}"


# decimals shown in the manual's instruction table where they differ from what we normally write
MANUAL_DEC = {"CMAX": 2, "BVOL": 2, "CAL1": 3, "CAL2": 3, "CAL3": 3, "CAL4": 3}
WRITE_FORMATS = [
    ("dec",    lambda k, v, d: f"{v:.{d}f}"),                       # full precision first (best for calibration)
    ("manual", lambda k, v, d: f"{v:.{MANUAL_DEC.get(k, d)}f}"),   # exactly as the manual's table shows
    ("dec5",   lambda k, v, d: f"{v:.5f}"),
    ("sci",    lambda k, v, d: sci5(v)),
]
FORMAT_FUNCS = dict(WRITE_FORMATS)


def log_line(text):
    """Append to write_log.txt (in the folder the program was started from) so replies can be inspected."""
    try:
        with open("write_log.txt", "a", encoding="utf-8") as f:
            f.write(time.strftime("%Y-%m-%d %H:%M:%S  ") + text + "\n")
    except OSError:
        pass


def describe_reply(frames, raw):
    if frames:
        p = frames[-1]
        return f"{p.decode('ascii', 'replace')!r} (hex {p.hex(' ')})"
    return f"unparsed bytes {raw.hex(' ')}" if raw else "nothing received"


def send_write(ser, addr, key, text):
    """Send 'KEY value'. Returns (frames, raw)."""
    instr = f"{key} {text}"
    log_line("SENT  " + frame(addr, instr).hex(" ") + f"   ({instr})")
    f = query(ser, addr, instr, settle=0.15)
    log_line("REPLY " + (LAST_RAW.hex(" ") if LAST_RAW else "(nothing)") + "   " + describe_reply(f, LAST_RAW))
    return f, LAST_RAW


def accepted(frames):
    """The BMS acknowledges a write with 'SET' (as the manual says) or 'OK' (what firmware 2.97 sends)."""
    return bool(frames) and frames[-1].strip().upper().startswith((b"SET", b"OK"))


def verify(ser, addr, key, val, dec):
    time.sleep(0.3)                            # let the BMS finish its EEPROM write
    back = read_setting(ser, addr, key)
    tol = 0.51 * 10 ** -dec + 1e-5 * abs(val)
    return back, (back is not None and abs(back - val) <= tol)


def do_write(ser, addr, changes, fmt="dec"):
    """changes = {key: (value, decimals)}. Writes 'KEY value', expects 'SET' or 'OK', reads back to verify.
    Stops at the first failure. Returns [(key, requested, status, detail)]."""
    results, failed = [], False
    fn = FORMAT_FUNCS.get(fmt, FORMAT_FUNCS["dec"])
    for key, (val, dec) in changes.items():
        if failed:
            results.append((key, val, "skipped", ""))
            continue
        f, raw = send_write(ser, addr, key, fn(key, val, dec))
        if not accepted(f):
            failed = True
            results.append((key, val, "rejected" if (f or raw) else "no reply", describe_reply(f, raw)))
            continue
        back, ok = verify(ser, addr, key, val, dec)
        if ok:
            results.append((key, val, "ok", back))
        else:
            failed = True
            results.append((key, val, "mismatch", back))
    return results


def probe_write(ser, addr, key, val, dec):
    """Re-send an UNCHANGED value in each plausible number format until the BMS answers SET.
    Returns (format_name_or_None, results_in_do_write_style)."""
    tried, lines = set(), []
    for name, fn in WRITE_FORMATS:
        text = fn(key, val, dec)
        if text in tried:
            continue
        tried.add(text)
        f, raw = send_write(ser, addr, key, text)
        if accepted(f):
            back, ok = verify(ser, addr, key, val, dec)
            return name, [(key, val, "ok" if ok else "mismatch", back)]
        lines.append(f"sent '{key} {text}'  ->  {describe_reply(f, raw)}")
    return None, [(key, val, "rejected", "\n".join(lines))]


def worker(port, baud, addr, out, stop, cmds):
    try:
        ser = serial.Serial(port, baud, 8, "N", 1, timeout=0.05)
    except Exception as e:
        msg = str(e)
        if "Access is denied" in msg or "PermissionError" in msg:
            msg = f"{port} is busy - close the REC software (or any other program using it)"
        out.put(("status", (msg, BAD)))
        out.put(("stopped", None))
        return
    try:
        with ser:
            ser.dtr = False
            out.put(("status", (f"Connected to {port} at {baud} baud", GOOD)))
            cycle = 0
            while not stop.is_set():
                while True:                   # commands from the Settings window
                    try:
                        cmd = cmds.get_nowait()
                    except queue.Empty:
                        break
                    if cmd[0] == "write":
                        if cmd[2] == "test":
                            (key, (val, dec)), = cmd[1].items()
                            name, res = probe_write(ser, addr, key, val, dec)
                            if name:
                                out.put(("write_fmt", name))
                        else:
                            res = do_write(ser, addr, cmd[1], cmd[3])
                        out.put(("write_result", (cmd[2], res)))
                    elif cmd[0] == "read":
                        out.put(("settings", read_many(ser, addr, ALL_KEYS)))
                        out.put(("info", read_info(ser, addr)))
                    elif cmd[0] == "save":
                        result = read_full_config(
                            ser, addr, progress=lambda i, total: out.put(("save_progress", (i, total))))
                        out.put(("save_result", result))
                if cycle % SETTINGS_REFRESH == 0:
                    out.put(("settings", read_many(ser, addr, ALL_KEYS if cycle == 0 else SETTING_KEYS)))
                    if cycle == 0:
                        out.put(("info", read_info(ser, addr)))
                cycle += 1
                t0 = time.time()
                data = {}
                f = query(ser, addr, "LCD1?")
                if f and len(f[-1]) == 28:
                    keys = ("vmin", "vmax", "amps", "temp", "pack", "soc", "soh")
                    data.update(zip(keys, struct.unpack("<7f", f[-1])))
                f = query(ser, addr, "CELL?")
                if f and len(f[-1]) >= 16 and len(f[-1]) % 4 == 0:
                    n = len(f[-1]) // 4
                    data["cells"] = struct.unpack(f"<{n}f", f[-1])
                f = query(ser, addr, "RINT?")
                if f and len(f[-1]) >= 16 and len(f[-1]) % 4 == 0:
                    data["rint"] = struct.unpack(f"<{len(f[-1]) // 4}f", f[-1])
                f = query(ser, addr, "LCD3?")
                if f and len(f[-1]) == 8:
                    data["ah"] = f[-1][6] * 256 + f[-1][7]       # Ah counter from LCD3 [6]=MSB, [7]=LSB
                f = query(ser, addr, "BTEM?")
                if f and len(f[-1]) == 4:
                    data["bms_temp"] = struct.unpack("<f", f[-1])[0]
                f = query(ser, addr, "WCIB?", settle=0.15)
                data["wcib"] = decode_wcib(f)
                f = query(ser, addr, "ERRO?")
                if f and len(f[-1]) == 4:
                    data["err"] = tuple(f[-1])
                if len(data) > 1 or data["wcib"][1]:
                    out.put(("data", data))
                else:
                    out.put(("status", ("No reply from BMS - check baud rate, address and wiring", WARN)))
                stop.wait(max(0.0, POLL_SECONDS - (time.time() - t0)))
    except Exception as e:
        out.put(("status", (f"Connection lost: {e}", BAD)))
    out.put(("stopped", None))


# ---- output status (inferred) ------------------------------------------------
# From the manual's error table (Table 13): (MAIN relay closed?, Relay 1 + Opto 2 enabled?, charging allowed?).
# None = the manual does not say. Errors not listed (9, 15, 17) leave the outputs as in normal operation.
OUTPUT_RULES = {
    0: (True, True, True),        # no error
    1: (False, True, False),      # cell over-voltage
    2: (False, True, True),       # cell under-voltage
    3: (True, True, True),        # cell imbalance
    4: (False, False, False),     # cell over-temperature
    5: (False, False, False),     # BMS over-temperature
    6: (False, False, False),     # cell count / address
    7: (True, True, False),       # too cold to charge
    8: (False, False, False),     # temperature sensor
    10: (False, False, False),    # cell short / fuse
    11: (False, False, False),    # MAIN relay shorted
    12: (False, False, False),    # current measurement / overcurrent
    13: (None, False, False),     # wrong chemistry (MAIN relay not stated)
    14: (True, True, True),       # EEPROM corruption: "all outputs are enabled"
    16: (False, False, False),    # internal communication failure
}


def infer_outputs(err_num, mode, full, soc_pct=None, soch=0.05):
    """Returns [(name, state_text, colour, reason)] for CHARGE Relay (BMS MAIN relay), DISCHARGE Relay (Relay 1), CHARGE Opto, DISCHARGE Opto (Opto 2).
    err_num: 0 = no error. mode: BMS MODE setting (2 = MAIN relay protects against under-voltage only).
    full: True once the pack has reached end of charge (charge optocoupler turns off then)."""
    main, enabled, charge = OUTPUT_RULES.get(err_num, OUTPUT_RULES[0])
    why = "no error" if err_num == 0 else f"error {err_num}: {ERRORS.get(err_num, 'unknown')}"
    main_why = why
    if err_num == 1 and mode == 2:
        main, main_why = True, "MODE 2: ignores over-voltage"
    items = []
    if main is None:
        items.append(("CHARGE Relay", "?", DIM, why + " (not stated)"))
    else:
        items.append(("CHARGE Relay", "CLOSED" if main else "OPEN", GOOD if main else BAD, main_why))
    items.append(("DISCHARGE Relay", "CLOSED" if enabled else "OPEN", GOOD if enabled else BAD, why))
    if not charge:
        items.append(("CHARGE Opto", "OPEN", BAD, "charging disabled - " + why))
    elif full:
        soc_note = f" (SOC {soc_pct:.1f} %, resets below {(1 - soch) * 100:.1f} %)" if soc_pct is not None else ""
        items.append(("CHARGE Opto", "OPEN", WARN, "end of charge reached" + soc_note))
    else:
        items.append(("CHARGE Opto", "CLOSED", GOOD, "charging allowed"))
    items.append(("DISCHARGE Opto", "CLOSED" if enabled else "OPEN", GOOD if enabled else BAD, why))
    return items


# ---- GUI -------------------------------------------------------------------
class Plot(tk.Canvas):
    def __init__(self, parent, title, unit, color, fmt="{:.2f}"):
        super().__init__(parent, bg=PANEL, highlightthickness=0, height=88)
        self.title, self.unit, self.color, self.fmt = title, unit, color, fmt
        self.vals = collections.deque(maxlen=HISTORY)
        self.bind("<Configure>", lambda e: self.redraw())

    def add(self, v):
        self.vals.append(v)
        self.redraw()

    def clear(self):
        self.vals.clear()
        self.redraw()

    def redraw(self):
        self.delete("all")
        w, h = self.winfo_width(), self.winfo_height()
        self.create_text(10, 6, anchor="nw", fill=DIM, text=self.title, font=("Segoe UI", 9))
        if len(self.vals) < 2 or w < 80:
            return
        lo, hi = min(self.vals), max(self.vals)
        pad = (hi - lo) * 0.15 or max(abs(hi) * 0.01, 0.1)
        lo, hi = lo - pad, hi + pad
        x0, x1, y0, y1 = 52, w - 10, 24, h - 8
        self.create_text(w - 10, 6, anchor="ne", fill=self.color, font=("Segoe UI", 10, "bold"),
                         text=self.fmt.format(self.vals[-1]) + " " + self.unit)
        for v in (hi, lo):
            y = y1 - (y1 - y0) * (v - lo) / (hi - lo)
            self.create_line(x0, y, x1, y, fill=GRID)
            self.create_text(x0 - 6, y, anchor="e", fill=DIM, font=("Segoe UI", 8), text=self.fmt.format(v))
        n = len(self.vals)
        pts = []
        for i, v in enumerate(self.vals):
            x = x1 - (x1 - x0) * (n - 1 - i) / (HISTORY - 1)
            y = y1 - (y1 - y0) * (v - lo) / (hi - lo)
            pts += [x, y]
        self.create_line(*pts, fill=self.color, width=2)


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        self.title("REC Active BMS monitor")
        self.configure(bg=BG)
        self.geometry("1180x880")
        self.minsize(1100, 800)
        self.q = queue.Queue()
        self.stop = threading.Event()
        self.thread = None
        self.cells = []
        self.vals = {}                      # latest readings (pack, amps, soc, ...)
        self.lim = dict(DEFAULT_LIMITS)     # BMS settings shown as levels / dial zones
        self.settings = {}                  # every setting read from the BMS (for the Settings window)
        self.info = {}                      # serial / hardware / software / chemistry
        self.err_num = None                 # active error number (0 = none), None until first reading
        self.err_age = None                  # time.time() of the last successful ERRO? reply
        self.full = False                   # pack has reached end of charge (charge optocoupler off)
        self.rint = []                      # internal resistance per cell (ohms)
        self.cmds = queue.Queue()           # commands for the worker thread (writes / reloads)
        self.dlg = None
        self.saving = False
        self.write_fmt = "dec"              # number format the BMS accepts for writes (found by the write test)
        self.balancing = None               # cell number being balanced (1-based) or None
        self.blink_on = True
        self._build()
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(150, self.poll_queue)
        self.after(500, self.blink)

    # -- layout
    def _build(self):
        bar = tk.Frame(self, bg=BG)
        bar.pack(fill="x", padx=12, pady=(10, 4))
        lab = dict(bg=BG, fg=DIM, font=("Segoe UI", 9))
        tk.Label(bar, text="Port", **lab).pack(side="left")
        ports = [p.device for p in list_ports.comports()]
        if DEFAULT_PORT not in ports:
            ports.insert(0, DEFAULT_PORT)
        self.port = ttk.Combobox(bar, values=ports, width=8)
        self.port.set(DEFAULT_PORT)
        self.port.pack(side="left", padx=(4, 12))
        tk.Label(bar, text="Baud", **lab).pack(side="left")
        self.baud = ttk.Entry(bar, width=8)
        self.baud.insert(0, str(DEFAULT_BAUD))
        self.baud.pack(side="left", padx=(4, 12))
        tk.Label(bar, text="BMS address", **lab).pack(side="left")
        self.addr = ttk.Entry(bar, width=4)
        self.addr.insert(0, str(DEFAULT_ADDR))
        self.addr.pack(side="left", padx=(4, 12))
        self.btn = ttk.Button(bar, text="Connect", command=self.toggle)
        self.btn.pack(side="left")
        ttk.Button(bar, text="Settings...", command=self.open_settings).pack(side="left", padx=(8, 0))
        self.b_save = ttk.Button(bar, text="Save configuration...", command=self.save_config)
        self.b_save.pack(side="left", padx=(8, 0))
        self.status = tk.Label(bar, text="Not connected", bg=BG, fg=DIM, font=("Segoe UI", 9), anchor="e")
        self.status.pack(side="right", fill="x", expand=True)

        statrow = tk.Frame(self, bg=BG)
        statrow.pack(fill="x", padx=14, pady=(2, 0))
        self.err = tk.Label(statrow, text="", bg=BG, fg=DIM, font=("Segoe UI", 10, "bold"), anchor="w")
        self.err.pack(side="left")
        self.bal = tk.Label(statrow, text="", bg=BG, fg=DIM, font=("Segoe UI", 10, "bold"), anchor="e")
        self.bal.pack(side="right")

        self.outcv = tk.Canvas(self, bg=PANEL, height=50, highlightthickness=0)
        self.outcv.pack(fill="x", padx=12, pady=(4, 0))
        self.outcv.bind("<Configure>", lambda e: self.draw_outputs())

        # split screen: cell bars (left) | round dial (right)
        body = tk.Frame(self, bg=BG)
        body.pack(fill="both", expand=True, padx=12, pady=6)
        body.columnconfigure(0, weight=9)       # cell bars
        body.columnconfigure(1, weight=11)      # dial (wider)
        body.rowconfigure(0, weight=1)
        self.cellcv = tk.Canvas(body, bg=PANEL, highlightthickness=0, width=10, height=10)
        self.cellcv.grid(row=0, column=0, sticky="nsew", padx=(0, 4))
        self.gauge = tk.Canvas(body, bg=PANEL, highlightthickness=0, width=10, height=10)
        self.gauge.grid(row=0, column=1, sticky="nsew", padx=(4, 0))
        self.cellcv.bind("<Configure>", lambda e: self.draw_cells())
        self.gauge.bind("<Configure>", lambda e: self.draw_gauge())

        strip = tk.Frame(self, bg=BG)
        strip.pack(fill="x", padx=12, pady=(0, 4))
        for i in range(3):
            strip.columnconfigure(i, weight=1, uniform="plots")
        self.p_amps = Plot(strip, "Current (+ = into battery)", "A", C_HIGH, "{:+.1f}")
        self.p_pack = Plot(strip, "Pack voltage", "V", C_OK, "{:.2f}")
        self.p_spread = Plot(strip, "Cell spread (max - min)", "mV", C_LOW, "{:.0f}")
        for i, p in enumerate((self.p_amps, self.p_pack, self.p_spread)):
            p.grid(row=0, column=i, sticky="nsew", padx=3)
        tk.Label(self, text="Read-only monitor. Plots show roughly the last 5 minutes.",
                 bg=BG, fg=DIM, font=("Segoe UI", 8)).pack(pady=(0, 6))

    # -- connect / disconnect
    def toggle(self):
        if self.thread and self.thread.is_alive():
            self.stop.set()
            self.btn.config(state="disabled")
            return
        try:
            baud, addr = int(self.baud.get()), int(self.addr.get())
        except ValueError:
            self.set_status("Baud and address must be numbers", BAD)
            return
        self.stop = threading.Event()
        for p in (self.p_amps, self.p_pack, self.p_spread):
            p.clear()
        self.thread = threading.Thread(
            target=worker, args=(self.port.get().strip(), baud, addr, self.q, self.stop, self.cmds), daemon=True)
        self.thread.start()
        self.btn.config(text="Disconnect")
        self.set_status("Connecting...", DIM)

    def open_settings(self):
        if not (self.thread and self.thread.is_alive()):
            self.set_status("Connect to the BMS first, then open Settings", WARN)
            return
        if self.dlg is not None and self.dlg.winfo_exists():
            self.dlg.lift()
            return
        self.dlg = SettingsDialog(self)

    def save_config(self):
        if not (self.thread and self.thread.is_alive()):
            self.set_status("Connect to the BMS first, then Save configuration", WARN)
            return
        if self.saving:
            return
        self.saving = True
        self.b_save.config(state="disabled")
        self.set_status("Saving configuration...", DIM)
        self.cmds.put(("save",))

    def finish_save(self, result):
        self.saving = False
        self.b_save.config(state="normal")
        text = build_config_report(self, result)
        serial_no = result["ident"].get("SERI", "unknown")
        default_name = f"REC_BMS_config_{serial_no}_{time.strftime('%Y%m%d_%H%M%S')}.txt"
        path = filedialog.asksaveasfilename(
            parent=self, title="Save BMS configuration", initialfile=default_name,
            defaultextension=".txt", filetypes=[("Text file", "*.txt"), ("All files", "*.*")])
        if not path:
            self.set_status("Save configuration cancelled", DIM)
            return
        try:
            with open(path, "w", encoding="utf-8") as f:
                f.write(text)
            self.set_status(f"Configuration saved to {path}", GOOD)
        except OSError as e:
            self.set_status(f"Could not save file: {e}", BAD)

    def on_close(self):
        self.stop.set()
        self.destroy()

    def set_status(self, text, color):
        self.status.config(text=text, fg=color)

    # -- incoming data
    def poll_queue(self):
        try:
            while True:
                kind, payload = self.q.get_nowait()
                if kind == "status":
                    self.set_status(*payload)
                elif kind == "settings":
                    self.settings.update(payload)
                    self.lim.update({k: v for k, v in payload.items() if k in DEFAULT_LIMITS})
                    self.draw_cells()
                    self.draw_gauge()
                    if self.dlg is not None and self.dlg.winfo_exists():
                        self.dlg.refresh()
                elif kind == "info":
                    self.info.update(payload)
                    self.draw_gauge()
                elif kind == "write_fmt":
                    self.write_fmt = payload
                elif kind == "save_progress":
                    i, total = payload
                    self.set_status(f"Saving configuration... ({i}/{total})", DIM)
                elif kind == "save_result":
                    self.finish_save(payload)
                elif kind == "write_result":
                    tag, results = payload
                    for key, val, status, detail in results:
                        if status in ("ok", "mismatch") and detail is not None:
                            self.settings[key] = detail
                            if key in DEFAULT_LIMITS:
                                self.lim[key] = detail
                    self.draw_cells()
                    self.draw_gauge()
                    if self.dlg is not None and self.dlg.winfo_exists():
                        self.dlg.show_result(tag, results)
                elif kind == "data":
                    self.show(payload)
                elif kind == "stopped":
                    self.btn.config(text="Connect", state="normal")
        except queue.Empty:
            pass
        self.after(150, self.poll_queue)

    def show(self, d):
        v = self.vals
        for k in ("pack", "amps", "soc", "soh", "temp", "bms_temp", "vmin", "vmax", "ah"):
            if k in d:
                v[k] = d[k]
        if "cells" in d:
            self.cells = list(d["cells"])
            v["vmin"], v["vmax"] = min(self.cells), max(self.cells)
        if "rint" in d:
            self.rint = list(d["rint"])
        if "pack" in d:
            self.p_pack.add(d["pack"])
        if "amps" in d:
            self.p_amps.add(d["amps"])
        if "cells" in d or "vmin" in d:
            self.p_spread.add((v["vmax"] - v["vmin"]) * 1000)
        if "wcib" in d:
            cell, raw = d["wcib"]
            n = len(self.cells) or 4
            if cell is not None and 1 <= cell <= n:
                self.balancing = cell
                self.bal.config(text=f"\u26a1 Balancing cell {cell}", fg=WARN)
            elif cell is not None:
                self.balancing = None
                self.bal.config(text="Not balancing", fg=DIM)
            else:
                self.balancing = None
                self.bal.config(text=("Balancing: unrecognised reply " + raw) if raw else "Balancing: no reply", fg=DIM)
        soc = v.get("soc")
        if soc is not None:                          # end-of-charge latch: BMS's own SOCH (SOC end-of-charge hysteresis)
            soch = self.settings.get("SOCH", 0.05)    # manual's default is 0.05 (5 %); read from the BMS once connected
            if soc >= 0.995:
                self.full = True
            elif soc <= 1.0 - soch:
                self.full = False
        if "err" in d:
            flag, unit, num, item = d["err"]
            self.err_num = 0 if flag == 0 else num
            self.err_age = time.time()
            if flag == 0:
                self.err.config(text="No BMS errors", fg=GOOD)
            else:
                self.err.config(text=f"BMS ERROR {num}: {ERRORS.get(num, 'unknown')} (unit {unit}, item {item})", fg=BAD)
        self.set_status(time.strftime("Last update %H:%M:%S"), DIM)
        self.draw_outputs()
        self.draw_cells()
        self.draw_gauge()

    def blink(self):
        self.blink_on = not self.blink_on
        if self.balancing:
            self.draw_cells()
        self.after(500, self.blink)

    # -- output status strip (inferred)
    def draw_outputs(self):
        c = self.outcv
        c.delete("all")
        w = c.winfo_width()
        if w < 500:
            return
        stale = self.err_age is not None and time.time() - self.err_age > 3 * POLL_SECONDS
        c.create_text(12, 17, anchor="w", fill=DIM, font=("Segoe UI", 8, "bold"), text="OUTPUTS")
        c.create_text(12, 34, anchor="w",
                      fill=BAD if stale else DIM, font=("Segoe UI", 8),
                      text=("STALE - BMS not answering ERRO?" if stale else "inferred, not measured"))
        if self.err_num is None:
            return
        mode = int(round(self.settings.get("MODE", 1)))
        x0 = 150
        colw = (w - x0 - 8) / 4
        soch = self.settings.get("SOCH", 0.05)
        soc_pct = self.vals.get("soc", None)
        soc_pct = soc_pct * 100 if soc_pct is not None else None
        for i, (name, state, color, reason) in enumerate(infer_outputs(self.err_num, mode, self.full, soc_pct, soch)):
            x = x0 + i * colw
            c.create_oval(x, 10, x + 13, 23, fill=color, outline="")
            c.create_text(x + 20, 17, anchor="w", fill=TEXT, font=("Segoe UI", 9, "bold"), text=f"{name}  {state}")
            c.create_text(x + 20, 35, anchor="w", fill=DIM, font=("Segoe UI", 8),
                          text=reason if len(reason) <= 40 else reason[:39] + "\u2026")

    # -- left: tall narrow cell bars
    def draw_cells(self):
        c = self.cellcv
        c.delete("all")
        w, h = c.winfo_width(), c.winfo_height()
        if w < 300 or h < 200:
            return
        top, bot = 30, h - 84
        lo_v, hi_v = CELL_AXIS
        right = w - 180            # plot area ends here; level labels sit to the right

        def ypos(v):
            v = min(max(v, lo_v), hi_v)
            return bot - (bot - top) * (v - lo_v) / (hi_v - lo_v)

        c.create_text(10, 8, anchor="nw", fill=DIM, text="CELL VOLTAGES   (under each cell: mV vs average, internal resistance)", font=("Segoe UI", 9, "bold"))
        gv = 2.4
        while gv <= hi_v + 1e-6:
            y = ypos(gv)
            c.create_line(48, y, right, y, fill=GRID)
            c.create_text(42, y, anchor="e", fill=DIM, font=("Segoe UI", 8), text=f"{gv:.1f}")
            gv += 0.2

        cells = self.cells
        if cells:
            n = len(cells)
            slot = (right - 54) / n
            bw = min(25, slot * 0.4)             # narrow bars
            mean, vmin, vmax = sum(cells) / n, min(cells), max(cells)
            hi_alarm, lo_alarm = self.lim["CMAX"], self.lim["CMIN"]
            for i, v in enumerate(cells):
                cx = 54 + slot * (i + 0.5)
                y = ypos(v)
                if v >= hi_alarm or v <= lo_alarm:
                    color = BAD
                elif vmax - vmin < 0.0005:
                    color = C_OK
                elif v == vmax:
                    color = C_HIGH
                elif v == vmin:
                    color = C_LOW
                else:
                    color = C_OK
                is_bal = (self.balancing == i + 1)
                if is_bal:
                    glow = WARN if self.blink_on else "#7a6420"
                    c.create_rectangle(cx - bw / 2 - 5, y - 5, cx + bw / 2 + 5, bot + 3, outline=glow, width=3)
                c.create_rectangle(cx - bw / 2, y, cx + bw / 2, bot, fill=color, outline="")
                c.create_text(cx, y - 12, fill=TEXT, font=("Segoe UI", 10, "bold"), text=f"{v:.3f} V")
                c.create_text(cx, bot + 14, fill=WARN if is_bal else TEXT,
                              font=("Segoe UI", 9, "bold"), text=f"Cell {i + 1}")
                c.create_text(cx, bot + 30, fill=DIM, font=("Segoe UI", 8), text=f"{(v - mean) * 1000:+.0f} mV")
                if i < len(self.rint):
                    c.create_text(cx, bot + 46, fill=DIM, font=("Segoe UI", 8), text=f"{self.rint[i] * 1000:.2f} m\u03a9")
                if is_bal:
                    c.create_text(cx, bot + 62, fill=WARN, font=("Segoe UI", 8, "bold"), text="\u26a1 balancing")

        # BMS setting levels: dashed lines across the chart, labels on the right (spaced so they don't overlap)
        levels = sorted(((ypos(self.lim[k]), k, col) for k, col in LEVELS if self.lim.get(k) is not None))
        last_y = -99
        for y, k, col in levels:
            c.create_line(48, y, right, y, fill=col, dash=(5, 3))
            ly = max(y, last_y + 13)
            last_y = ly
            c.create_text(right + 6, ly, anchor="w", fill=col, font=("Segoe UI", 8, "bold"),
                          text=f"{LEVEL_NAMES[k]} {self.lim[k]:.2f} V")

    # -- right: round dial (as large as the panel allows; readings sit in a row above it)
    def draw_gauge(self):
        c = self.gauge
        c.delete("all")
        w, h = c.winfo_width(), c.winfo_height()
        if w < 300 or h < 330:
            return
        v, lim = self.vals, self.lim
        n = len(self.cells) or 4
        top_h, legend_h = 88, 58
        # largest radius that fits: width (ring + tick labels each side) and height (readout row, dial, SOC text, legend)
        r = max(60, min((h - legend_h - top_h - 24) / 2.0, (w / 2 - 62) / 1.0425))
        ring = max(10, r * 0.085)
        cx, cy = w / 2, top_h + r + ring / 2 + 8
        lo_v, hi_v = CELL_AXIS[0] * n, CELL_AXIS[1] * n

        def frac(volts):
            return min(max((volts - lo_v) / (hi_v - lo_v), 0.0), 1.0)

        def ang(f):                      # 270 degree sweep, starts lower-left, ends lower-right
            return 225 - 270 * f

        def pt(f, rad):
            a = math.radians(ang(f))
            return cx + rad * math.cos(a), cy - rad * math.sin(a)

        def arc(f1, f2, rad, width, color):
            if f2 - f1 > 1e-4:
                c.create_arc(cx - rad, cy - rad, cx + rad, cy + rad, start=ang(f2),
                             extent=270 * (f2 - f1), style="arc", outline=color, width=width)

        c.create_text(10, 8, anchor="nw", fill=DIM, text="BATTERY BANK", font=("Segoe UI", 9, "bold"))
        bits = []
        if self.info.get("SERI"):
            bits.append(f"Serial {self.info['SERI']}")
        if self.info.get("HWVR"):
            bits.append(f"HW {self.info['HWVR']}")
        if self.info.get("SWVR"):
            bits.append(f"SW {self.info['SWVR']}")
        if self.info.get("CHEM") is not None:
            bits.append(CHEM_NAMES.get(self.info["CHEM"], f"chemistry {self.info['CHEM']}"))
        if bits:
            c.create_text(w - 10, 8, anchor="ne", fill=DIM, font=("Segoe UI", 8, "bold"), text="    ".join(bits))

        # ---- readings row (above the dial, so nothing competes with it)
        def temp_color(t):
            tmax = lim["TMAX"]
            return BAD if t >= tmax else (WARN if t >= tmax - 10 else TEXT)

        pack, amps = v.get("pack"), v.get("amps")
        slots = [("CURRENT", "--", "", DIM), ("CELL SPREAD", "--", "", DIM), ("CELL TEMP", "--", "", DIM),
                 ("BMS UNIT TEMP", "--", "", DIM), ("CAPACITY", "--", "", DIM)]
        if amps is not None and pack is not None:
            slots[0] = ("CURRENT", f"{amps:+.1f} A", f"{pack * amps:+.0f} W",
                        GOOD if amps > 0.5 else (WARN if amps < -0.5 else TEXT))
        if "vmin" in v:
            mv = (v["vmax"] - v["vmin"]) * 1000
            slots[1] = ("CELL SPREAD", f"{mv:.0f} mV", f"{v['vmin']:.3f} - {v['vmax']:.3f} V",
                        GOOD if mv < 30 else (WARN if mv < 100 else BAD))
        if "temp" in v:
            slots[2] = ("CELL TEMP", f"{v['temp']:.1f} \u00b0C", f"limit {lim['TMAX']:.0f} \u00b0C", temp_color(v["temp"]))
        if "bms_temp" in v:
            slots[3] = ("BMS UNIT TEMP", f"{v['bms_temp']:.1f} \u00b0C", "BMS unit, internal", temp_color(v["bms_temp"]))
        capa, used = self.settings.get("CAPA"), v.get("ah")
        if used is not None and capa is not None and used <= capa:
            slots[4] = ("CAPACITY", f"{capa - used:.0f} Ah left", f"{used:.0f} used of {capa:.0f} Ah", TEXT)
        elif used is not None:
            slots[4] = ("CAPACITY", f"{used:.0f} Ah used", "", TEXT)
        elif capa is not None:
            slots[4] = ("CAPACITY", f"{capa:.0f} Ah", "bank size", TEXT)
        colw = (w - 28) / len(slots)
        for i, (title, value, sub, color) in enumerate(slots):
            x = 14 + i * colw
            c.create_text(x, 32, anchor="nw", fill=DIM, font=("Segoe UI", 8), text=title)
            c.create_text(x, 45, anchor="nw", fill=color, font=("Segoe UI", 15, "bold"), text=value)
            c.create_text(x, 71, anchor="nw", fill=DIM, font=("Segoe UI", 8), text=sub)

        # ---- colour zones on the pack-voltage ring (cell limits x number of cells)
        cmin, clow, chg, cmax = (lim[k] * n for k in ("CMIN", "CLOW", "CHAR", "CMAX"))
        for a_, b_, col in ((lo_v, cmin, BAD), (cmin, clow, WARN), (clow, chg, GOOD),
                            (chg, cmax, WARN), (cmax, hi_v, BAD)):
            arc(frac(a_), frac(b_), r, ring, col)

        # tick marks + values outside the ring
        for k, col in DIAL_LEVELS:
            f = frac(lim[k] * n)
            x1, y1 = pt(f, r + ring / 2 + 2)
            x2, y2 = pt(f, r + ring / 2 + 9)
            c.create_line(x1, y1, x2, y2, fill=col, width=3)
            tx, ty = pt(f, r + ring / 2 + 17)
            cosv = math.cos(math.radians(ang(f)))
            anchor = "w" if cosv > 0.25 else ("e" if cosv < -0.25 else "s")
            c.create_text(tx, ty, anchor=anchor, fill=col, font=("Segoe UI", 8, "bold"), text=f"{lim[k] * n:.2f}")

        # state-of-charge ring (inside the voltage ring)
        rs, sw = r * 0.80, max(7, ring * 0.65)
        arc(0, 1, rs, sw, GRID)
        soc = v.get("soc")
        if soc is not None:
            arc(0, min(max(soc, 0), 1), rs, sw, BAD if soc < 0.15 else (WARN if soc < 0.30 else GOOD))

        # pointer
        if pack is not None:
            f = frac(pack)
            x1, y1 = pt(f, r * 0.62)
            x2, y2 = pt(f, r + ring / 2 + 2)
            c.create_line(x1, y1, x2, y2, fill=TEXT, width=3)
            px, py = pt(f, r)
            c.create_oval(px - 6, py - 6, px + 6, py + 6, fill=TEXT, outline=PANEL, width=2)

        # centre: pack voltage
        c.create_text(cx, cy - r * 0.30, fill=DIM, font=("Segoe UI", 9, "bold"), text="PACK VOLTAGE")
        c.create_text(cx, cy, fill=TEXT, font=("Segoe UI", -int(max(22, r * 0.30)), "bold"),
                      text=f"{pack:.2f} V" if pack is not None else "--")
        if pack is not None:
            c.create_text(cx, cy + r * 0.27, fill=DIM, font=("Segoe UI", 9), text=f"{pack / n:.3f} V avg per cell")

        # SOC in the gap at the bottom of the dial
        if soc is not None:
            big = max(18, r * 0.17)
            c.create_text(cx, cy + r * 0.80, fill=TEXT, font=("Segoe UI", -int(big), "bold"), text=f"{soc * 100:.1f} %")
            c.create_text(cx, cy + r * 0.80 + big * 0.95, fill=DIM, font=("Segoe UI", 8),
                          text=f"STATE OF CHARGE   |   health {v.get('soh', 0) * 100:.0f} %")

        # ---- legend: pack-voltage level for each setting (cell setting x number of cells)
        ly = h - legend_h
        c.create_text(cx, ly + 4, anchor="n", fill=DIM, font=("Segoe UI", 8),
                      text=f"Dial levels = cell settings x {n}   |   green normal, amber caution, red limit")
        lw = (w - 28) / 3
        for i, (k, col) in enumerate(DIAL_LEVELS):
            colx = 14 + (i % 3) * lw
            y = ly + 28 + (i // 3) * 16
            c.create_line(colx, y, colx + 14, y, fill=col, width=3)
            c.create_text(colx + 20, y, anchor="w", fill=TEXT, font=("Segoe UI", 8),
                          text=f"{LEVEL_NAMES[k]}  {lim[k] * n:.2f} V")


def build_config_report(app, result):
    """Formats a read_full_config() result, plus the app's own live readings (no extra BMS queries
    needed for those - they are already on screen), into one human-readable text report."""
    ident, values, errlog = result["ident"], result["values"], result["errlog"]
    lines = []
    lines.append("REC Active BMS configuration snapshot")
    lines.append(f"Saved: {time.strftime('%Y-%m-%d %H:%M:%S')}")
    lines.append(f"Link: {app.port.get().strip()} at {app.baud.get().strip()} baud, BMS address {app.addr.get().strip()}")
    lines.append("This file is a READ-ONLY snapshot - nothing was written to the BMS to produce it.")
    lines.append("")
    lines.append("IDENTIFICATION")
    lines.append(f"  Identification string       {ident.get('IDN', '--')}")
    lines.append(f"  Serial number                {ident.get('SERI', '--')}")
    lines.append(f"  Hardware version             {ident.get('HWVR', '--')}")
    lines.append(f"  Software version             {ident.get('SWVR', '--')}")
    chem = values.get("CHEM")
    if chem is not None:
        lines.append(f"  Chemistry                    {CHEM_NAMES.get(int(round(chem)), chem)}")
    lines.append("")

    lines.append("LIVE READINGS AT TIME OF SAVE")
    v = app.vals
    if "pack" in v:
        lines.append(f"  Pack voltage                 {v['pack']:.3f} V")
    for i, cv in enumerate(app.cells):
        extra = f"   (internal resistance {app.rint[i] * 1000:.2f} m\u03a9)" if i < len(app.rint) else ""
        lines.append(f"  Cell {i + 1} voltage               {cv:.4f} V{extra}")
    if "amps" in v:
        lines.append(f"  Current                      {v['amps']:+.2f} A  (+ = into battery)")
    if "soc" in v:
        lines.append(f"  State of charge              {v['soc'] * 100:.1f} %")
    if "soh" in v:
        lines.append(f"  State of health              {v['soh'] * 100:.1f} %")
    if "temp" in v:
        lines.append(f"  Cell temperature              {v['temp']:.1f} \u00b0C")
    if "bms_temp" in v:
        lines.append(f"  BMS unit temperature          {v['bms_temp']:.1f} \u00b0C")
    if "ah" in v:
        lines.append(f"  Ah counter (used from full)  {v['ah']:.0f} Ah")
    lines.append(f"  BMS error line now shown      {app.err.cget('text') or '--'}")
    lines.append(f"  Cell being balanced           {('cell ' + str(app.balancing)) if app.balancing else 'none'}")
    lines.append(f"  Outputs (inferred, see OUTPUTS strip for the reasons behind each):")
    mode = int(round(values.get("MODE", app.settings.get("MODE", 1)) or 1))
    soch = values.get("SOCH", app.settings.get("SOCH", 0.05)) or 0.05
    soc_pct = v.get("soc", None)
    soc_pct = soc_pct * 100 if soc_pct is not None else None
    if app.err_num is not None:
        for name, state, _color, reason in infer_outputs(app.err_num, mode, app.full, soc_pct, soch):
            lines.append(f"    {name:<16s} {state:<7s} ({reason})")
    lines.append("")

    for title, rows in SAVE_MANIFEST:
        lines.append(title)
        for key, label, unit, dec in rows:
            val = values.get(key)
            if val is None:
                text = "-- (no reply)"
            elif dec == 0:
                text = f"{val:.0f}" + (f" {unit}" if unit else "")
            else:
                text = f"{val:.{dec}f}" + (f" {unit}" if unit else "")
            lines.append(f"  {key:<6s} {label:<58s} {text}")
        lines.append("")

    lines.append(f"ERROR LOG (FIFO, last up to {ERRL_ENTRIES} entries as returned by the BMS, oldest call first)")
    for i, raw in enumerate(errlog):
        lines.append(f"  entry {i + 1:2d}: {parse_errl_entry(raw)}")
    lines.append("")
    lines.append("Calibration offsets (CAL1-4), the shunt coefficient (IOJA) and the current zero offset (IOFF)")
    lines.append("shift the BMS's own measured readings - keep this file if you ever need to undo a change.")
    return "\n".join(lines) + "\n"


INTRO = ("These values are WRITTEN to the BMS and change how it protects your battery. Each change is "
         "confirmed, written, then read back from the BMS to check it. Calibration offsets and the shunt "
         "coefficient change the measured values - compare with a meter afterwards. If the BMS refuses "
         "a write, the message shows exactly what it replied.")


def fmt_setting(key, v):
    if v is None:
        return "--"
    choices = EDIT_ROWS[key][3]
    if choices:
        iv = int(round(v))
        for val, label in choices:
            if val == iv:
                return label
        return f"{iv} (not in the known list)"
    return f"{v:.{EDIT_ROWS[key][2]}f}"


class SettingsDialog(tk.Toplevel):
    def __init__(self, app):
        super().__init__(app)
        self.app = app
        self.title("BMS settings - writes to the BMS")
        self.configure(bg=BG)
        self.geometry("1080x860")
        self.minsize(1040, 780)
        self.cur, self.new, self.meter = {}, {}, {}
        tk.Label(self, text=INTRO, bg=BG, fg=WARN, justify="left", wraplength=830,
                 font=("Segoe UI", 9)).pack(anchor="w", padx=16, pady=(12, 6))

        self.nb = ttk.Notebook(self)
        self.nb.pack(fill="x", padx=16, pady=4)
        for title, rows, note in EDIT_SECTIONS:
            grid = tk.Frame(self.nb, bg=PANEL)
            self.nb.add(grid, text=f"   {title}   ")
            has_meter = any(k.startswith("CAL") for k, *_ in rows)
            heads = ("Setting", "Current (BMS)", "New value", "Allowed range") + (("Meter reading (V)",) if has_meter else ())
            for ci, head in enumerate(heads):
                tk.Label(grid, text=head, bg=PANEL, fg=DIM, font=("Segoe UI", 8, "bold")).grid(
                    row=0, column=ci, sticky="w", padx=8, pady=(10, 2))
            r = 1
            for key, name, (lo, hi), dec, choices in rows:
                tk.Label(grid, text=f"{name}  [{key}]", bg=PANEL, fg=TEXT, font=("Segoe UI", 9)).grid(
                    row=r, column=0, sticky="w", padx=8, pady=3)
                cur_w = max((len(label) for _, label in choices), default=10) + 1 if choices else 10
                self.cur[key] = tk.Label(grid, text="--", bg=PANEL, fg=TEXT, font=("Segoe UI", 10, "bold"), width=cur_w, anchor="w")
                self.cur[key].grid(row=r, column=1, sticky="w", padx=8)
                if choices:
                    self.new[key] = ttk.Combobox(grid, values=[label for _, label in choices],
                                                 state="readonly", width=24)
                    range_text = "from the list"
                else:
                    self.new[key] = self._entry(grid)
                    range_text = f"{lo:g} to {hi:g}"
                self.new[key].grid(row=r, column=2, sticky="w", padx=8)
                tk.Label(grid, text=range_text, bg=PANEL, fg=DIM, font=("Segoe UI", 8)).grid(
                    row=r, column=3, sticky="w", padx=8)
                if key.startswith("CAL"):
                    cell_no = int(key[3])
                    box = tk.Frame(grid, bg=PANEL)
                    box.grid(row=r, column=4, sticky="w", padx=8)
                    self.meter[key] = self._entry(box)
                    self.meter[key].pack(side="left")
                    ttk.Button(box, text="Suggest", width=8,
                               command=lambda n=cell_no: self.suggest(n)).pack(side="left", padx=4)
                r += 1
            tk.Label(grid, text=note, bg=PANEL, fg=DIM, font=("Segoe UI", 8), wraplength=780, justify="left").grid(
                row=r, column=0, columnspan=5, sticky="w", padx=8, pady=(10, 10))

        btns = tk.Frame(self, bg=BG)
        btns.pack(fill="x", padx=16, pady=8)
        self.b_reload = ttk.Button(btns, text="Reload from BMS", command=self.reload)
        self.b_test = ttk.Button(btns, text="Test write access", command=self.test_write)
        self.b_apply = ttk.Button(btns, text="Apply changes...", command=self.apply)
        for b in (self.b_reload, self.b_test, self.b_apply):
            b.pack(side="left", padx=(0, 8))
        ttk.Button(btns, text="Close", command=self.destroy).pack(side="right")
        self.msg = tk.Label(self, text="", bg=BG, fg=DIM, justify="left", anchor="nw", wraplength=830,
                            font=("Segoe UI", 9))
        self.msg.pack(fill="both", expand=True, padx=16, pady=(0, 12))
        self.refresh()

    @staticmethod
    def _entry(parent):
        return tk.Entry(parent, width=11, bg="#2a2f39", fg=TEXT, insertbackground=TEXT, relief="flat",
                        font=("Segoe UI", 10))

    def say(self, text, color=DIM):
        self.msg.config(text=text, fg=color)

    def set_busy(self, busy):
        for b in (self.b_reload, self.b_test, self.b_apply):
            b.config(state="disabled" if busy else "normal")

    def refresh(self):
        for key, lab in self.cur.items():
            lab.config(text=fmt_setting(key, self.app.settings.get(key)))

    def reload(self):
        self.app.cmds.put(("read",))
        self.say("Reloading settings from the BMS...")

    # -- calibration helper
    def suggest(self, n):
        key = f"CAL{n}"
        try:
            meter = float(self.meter[key].get())
        except ValueError:
            self.say(f"Type the voltage your meter reads across cell {n} first.", WARN)
            return
        cells, cur = self.app.cells, self.app.settings.get(key)
        if len(cells) < n or cur is None:
            self.say("Need live cell readings and the current offset - wait for data or press Reload.", WARN)
            return
        new = cur + (meter - cells[n - 1])
        lo, hi = EDIT_ROWS[key][1]
        self.new[key].delete(0, "end")
        self.new[key].insert(0, f"{new:.4f}")
        note = "" if lo <= new <= hi else f"  This is outside the allowed range ({lo:g} to {hi:g}); the BMS cannot correct that much."
        self.say(f"Cell {n}: displayed {cells[n - 1]:.3f} V, meter {meter:.3f} V -> suggested offset {new:+.4f} V "
                 f"(was {cur:+.4f}).{note}", WARN if note else DIM)

    # -- write access test: re-send one unchanged value
    def test_write(self):
        cur = self.app.settings.get("CMAX")
        if cur is None:
            self.say("CMAX has not been read yet - press Reload first.", WARN)
            return
        self.set_busy(True)
        self.say("Testing: re-sending the existing Cell Over Voltage value (no change), trying the possible "
                 "number formats until the BMS accepts one...")
        self.app.cmds.put(("write", {"CMAX": (round(cur, 3), 3)}, "test", self.app.write_fmt))

    # -- apply
    def apply(self):
        app, errors, changes = self.app, [], {}
        for key, (name, (lo, hi), dec, choices) in EDIT_ROWS.items():
            if choices:
                sel = self.new[key].get()
                if not sel:
                    continue
                cmap = {label: val for val, label in choices}
                v = cmap.get(sel)
                if v is None:
                    errors.append(f"{name}: unrecognised selection '{sel}'")
                    continue
            else:
                txt = self.new[key].get().strip()
                if not txt:
                    continue
                try:
                    v = float(txt)
                except ValueError:
                    errors.append(f"{name}: '{txt}' is not a number")
                    continue
                if not lo <= v <= hi:
                    errors.append(f"{name}: {v:g} is outside the allowed range {lo:g} to {hi:g}")
                    continue
            cur = app.settings.get(key)
            if cur is not None and abs(v - cur) < 0.5 * 10 ** -dec:
                continue                                    # unchanged
            changes[key] = (round(v, dec), dec)
        prop = dict(app.settings)
        prop.update({k: v for k, (v, _) in changes.items()})
        for a, b in (("CMIN", "CLOW"), ("CLOW", "CHAR"), ("CHAR", "CMAX")):
            if a in prop and b in prop and not prop[a] < prop[b]:
                errors.append(f"{LEVEL_NAMES[a]} ({prop[a]:.3f}) must be below {LEVEL_NAMES[b]} ({prop[b]:.3f})")
        if errors:
            self.say("Not applied:\n- " + "\n- ".join(errors), BAD)
            return
        if not changes:
            self.say("Nothing to change - no new values were entered (or they match the BMS already).", WARN)
            return

        warns = []
        def val(k): return changes[k][0] if k in changes else None
        if val("CMAX") is not None and val("CMAX") > 3.65:
            warns.append("Cell Over Voltage above 3.65 V is higher than typical LiFePO4 limits.")
        if val("CHAR") is not None and val("CHAR") > 3.60:
            warns.append("End of Charge above 3.60 V is higher than typical LiFePO4 practice.")
        if val("CMIN") is not None and val("CMIN") < 2.50:
            warns.append("Cell Minimum below 2.50 V is lower than typical LiFePO4 limits.")
        if val("CLOW") is not None and val("CLOW") < 2.80:
            warns.append("Cell Low below 2.80 V lets the cells discharge deeper than typical.")
        if "BVOL" in prop and "CMAX" in prop and prop["BVOL"] > prop["CMAX"] and ("BVOL" in changes or "CMAX" in changes):
            warns.append("Balance End is above Cell Over Voltage, so the BMS will trip before it is reached.")
        if "BMIN" in prop and "BVOL" in prop and prop["BMIN"] >= prop["BVOL"] and ("BMIN" in changes or "BVOL" in changes):
            warns.append("Balance Min should be below Balance End.")
        if val("TBAL") is not None and val("TBAL") > 60:
            warns.append("A BMS over-temperature limit above 60 \u00b0C lets the BMS unit itself run hot before it cuts out.")
        if "IOJA" in changes or "IOFF" in changes:
            warns.append("Changing the shunt coefficient/zero offset changes current, SOC and the charge limits calculated from it.")
        if any(k.startswith("CAL") for k in changes):
            warns.append("Check the displayed cell voltages against a meter afterwards.")
        if "CAPA" in changes:
            warns.append("Changing the pack capacity changes how SOC/SOH and the charge/discharge current limits "
                          "sent to the GX device are calculated.")
        if "CHEM" in changes:
            warns.append("Changing the chemistry changes the BMS's internal SOC/SOH model - make sure it matches "
                          "your actual cells.")
        if "MODE" in changes:
            warns.append("Changing MODE changes whether the MAIN relay (CHARGE Relay) reacts to over-voltage - "
                          "check the OUTPUTS panel afterwards.")
        if "CANS" in changes:
            warns.append("Changing CANS changes the live CAN bus speed. Your Victron GX device or Wakespeed "
                          "regulator must be set to the same speed, or communication with them will stop.")
        if any(k in changes for k in ("CHAC", "DCHC", "STRN", "MAXC", "MAXD")):
            warns.append("This changes the maximum charge/discharge current the BMS reports to the GX device.")

        lines = [f"{EDIT_ROWS[k][0]}:  {fmt_setting(k, app.settings.get(k))}  ->  {v:.{d}f}" for k, (v, d) in changes.items()]
        text = "Write these changes to the BMS?\n\n" + "\n".join(lines)
        if warns:
            text += "\n\nCAUTION (check your cell maker's datasheet):\n- " + "\n- ".join(warns)
        if not messagebox.askokcancel("Write to BMS?", text, icon="warning", parent=self):
            self.say("Cancelled - nothing was written.")
            return
        self.set_busy(True)
        self.say("Writing...")
        app.cmds.put(("write", changes, "apply", app.write_fmt))

    def show_result(self, tag, results):
        self.set_busy(False)
        self.refresh()
        ok = all(st == "ok" for _, _, st, _ in results)
        if tag == "test":
            if ok:
                self.say("Write access works: the BMS accepted a write and the value read back correctly "
                         f"(nothing changed). Number format that works: '{self.app.write_fmt}'.", GOOD)
            else:
                st, detail = results[0][2], results[0][3]
                if st == "mismatch":
                    self.say("The BMS answered SET but the value read back was not what was sent "
                             f"(BMS now reports {fmt_setting('CMAX', detail)}). Do not rely on writes from this program; "
                             "press Reload and check the value in the REC PC software.", BAD)
                else:
                    self.say("The BMS did not accept any of the test writes (nothing was changed):\n"
                             f"{detail}\n\nEverything sent and received is saved in write_log.txt (in the folder you "
                             "started this program from). Send me that file or the lines above.", BAD)
            return
        lines = []
        for key, v, st, detail in results:
            name = EDIT_ROWS[key][0]
            if st == "ok":
                lines.append(f"OK        {name}: now {fmt_setting(key, detail)} (verified by reading back)")
                if EDIT_ROWS[key][3]:
                    self.new[key].set("")
                else:
                    self.new[key].delete(0, "end")
            elif st == "mismatch":
                lines.append(f"MISMATCH  {name}: wrote {v:g} but the BMS reports {fmt_setting(key, detail)}")
            elif st == "skipped":
                lines.append(f"SKIPPED   {name}: not written (an earlier change failed)")
            else:
                lines.append(f"FAILED    {name}: BMS {st}" + (f" - {detail}" if detail else ""))
        tail = "" if ok else ("\nStopped at the first failure. Press Reload to see what the BMS holds now." +
                              ("\nThe BMS may need unlocking before it accepts writes." if any(
                                  st in ("rejected", "no reply") for _, _, st, _ in results) else ""))
        self.say("\n".join(lines) + tail, GOOD if ok else BAD)


if __name__ == "__main__":
    App().mainloop()
