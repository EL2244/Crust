"""Figures of Sections B.3, B.5 and B.7 of notes/systems/hash-node-design.md.

The formulas of Theorem T come from bounds.py. Bits are rounded down.
"""

from contextlib import redirect_stdout
from io import StringIO
from math import floor, log2
from pathlib import Path
from runpy import run_path

with redirect_stdout(StringIO()):
    BOUNDS = run_path(str(Path(__file__).with_name("bounds.py")))
theorem_T, bits, show = BOUNDS["theorem_T"], BOUNDS["bits"], BOUNDS["show"]
ANY, D40 = BOUNDS["ANY"], BOUNDS["D40"]
EVENTS = (
    ("supply, by queries", "supply", False),
    ("supply, by length", "supply", True),
    ("single spend, by length", "single spend", True),
    ("spend authority, by length", "authority", True),
)

print("B.3, Theorem B(e): log2 of q at which (2q + 1)^2 delta reaches 1")
for name, rate in (("L34", 278.6), ("D87", 227), ("MK", 174.8)):
    show(name, [floor(10 * log2((2.0 ** (rate / 2) - 1) / 2)) / 10])
show("log2 of Lemma X's term for eight keys", [log2(8**2 * 2.0**-183)])

scan = 2.0 ** (14.5 + 30 + 40)  # units per wallet and cell, wallets, cells
print("\nB.5, with scanning as honest work: classical, quantum, D = 2^40")
show("log2 of the work of scanning", [log2(scan)])
for label, event, by_length in EVENTS:
    f = theorem_T(event, by_length, extra=scan)
    show(label, [bits(f, D) for D in (None, ANY, D40)])
f = theorem_T(extra=scan)
show("log2 of the bound on supply at T = 0", [log2(f(0, D)) for D in (None, ANY)])

print("\nB.5, with 2^83 calls of mining as honest work: classical, quantum, D = 2^40")
for label, event, by_length in EVENTS:
    f = theorem_T(event, by_length, extra=2.0**83)
    show(label, [bits(f, D) for D in (None, ANY, D40)])
for label, event, by_length in EVENTS[:2]:
    f = theorem_T(event, by_length, extra=2.0**83)
    for name, target in (("2^-20", 2.0**-20), ("1/2", 0.5)):
        show(f"{label}, to reach {name}", [bits(f, D, target) for D in (None, ANY)])
    f = theorem_T(event, by_length, cells=48, extra=2.0**83)
    show(f"{label}, 2^48 cells, quantum", [bits(f, ANY)])

print("\nB.7, step W0: bits with a single candidate, from three 64-bit keys")
for s in "WD":
    blocks = int(BOUNDS["SHAPES"][s].split(",")[0])
    show(s, [192 - log2(2 ** (3 * (blocks - 5)) + 2**13)])
