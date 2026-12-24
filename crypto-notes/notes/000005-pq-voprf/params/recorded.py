"""The figures of recorded.json, for writeup/facts.py, figures/draw.py and evidence/prf/costs.py."""
import json
from math import floor, log10
from pathlib import Path

FIGURES = json.loads(Path(__file__).with_suffix(".json").read_text())["figures"]
BYTES = {"B": 1, "kB": 1000, "KiB": 1024, "KB": 1000}  # KB: the source does not say, and the figure is kept as printed


def number(key):
    x = eval(FIGURES[key]["value"], {"__builtins__": {}})
    return int(x) if x == int(x) else x


def kB(*keys): return sum(number(k) * BYTES[FIGURES[k]["unit"]] for k in keys) / 1000


def cut(x, digits=3):
    """x with this many significant digits, rounded down."""
    e = floor(log10(x)) - digits + 1
    return f"{floor(x / 10 ** e + 1e-9) * 10 ** e:.{max(0, -e)}f}"


def shown(key):
    """A size in kB of 1000 bytes: as printed if the source counts so, otherwise converted. Any other figure as a number."""
    f = FIGURES[key]
    if f["unit"] not in BYTES: return str(number(key))
    return f["value"] if f["unit"] in ("kB", "KB") else cut(kB(key), f.get("digits", 3))
