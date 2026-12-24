#!/usr/bin/env python3
"""madd.py CRATE: in a copy of code/, rewrites the x86-64 generator so that VPMADDWD and VPADDD stand for
each VPDPWSSD, and runs it. The routines keep their names and contracts.

The product needs a register. In wino it overwrites a factor. In vnni and vl two more registers are taken
from those that hold round keys, and vnni's rounds go in stages of four and four.
"""
import pathlib
import subprocess
import sys

EDITS = [
    ("def mac(m, a, acc):", "def mac(m, a, acc, t):"),
    (
        '[f"vpdpwssd {z_(m)}, {z_(a)}, {z_(acc)}"]',
        '[f"vpmaddwd {z_(m)}, {z_(a)}, {z_(t)}", f"vpaddd {z_(t)}, {z_(acc)}, {z_(acc)}"]',
    ),
    ("mac(20 + k, 16 + g, 4 * g + k)", "mac(20 + k, 16 + g, 4 * g + k, 24 + g)"),
    ("mac(8 + p, 16 + 2 * p, 0)", "mac(8 + p, 16 + 2 * p, 0, 12)"),
    ("mac(8 + p, 17 + 2 * p, 1)", "mac(8 + p, 17 + 2 * p, 1, 13)"),
    ('"vnni": (5, 3)', '"vnni": (4, 4)'),
    ("range(2 if wino else 1)", "range(2 if wino else 3)"),
    ("mac(a, b, k)", "mac(a, b, k, a)"),
    ("mac(spare[0], now[q], 8 * q + k)", "mac(spare[0], now[q], 8 * q + k, spare[1 + q])"),
    ("mac(now[0], now[1], 8)", "mac(now[0], now[1], 8, spare[0])"),
    ("mac(9, 10, k)", "mac(9, 10, k, 9)"),
]

crate = pathlib.Path(sys.argv[1]).resolve()
if crate == pathlib.Path(__file__).resolve().parents[2] / "code":
    sys.exit("CRATE has to be a copy of code/")
path = crate / "src/frodo/asm/gen_frodo_x86_64.py"
text = path.read_text()
for old, new in EDITS:
    assert text.count(old) == 1, old
    text = text.replace(old, new)
path.write_text(text)
subprocess.run([sys.executable, path], check=True)
