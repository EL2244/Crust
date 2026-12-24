"""The cost of a block under the option, from times.out. A payment is one cell, and blocks come every 75 s."""
import os
import re
from math import ceil

BASE, TOWER_SEAL, BLOCKS = 2279, 60019, 365.25 * 86400 / 75  # the base design's bytes per payment with L34, and its seal
STUB, BODY = {112: 211, 124: 236}, {112: 49008, 124: 52620}
text = open(os.path.join(os.path.dirname(os.path.abspath(__file__)), "times.out")).read().split("\nL\n")[0]
pattern = r"set (\d+), 12 rounds, (\d+) slots, (\d+) cells.*bytes (\d+).*\n  proving ([\d.]+) ms.*seal (\d+) ms"
seals = {(int(s), int(n), int(c) > int(n) * 3 // 4): (int(b), float(p), int(v)) for s, n, c, b, p, v in re.findall(pattern, text)}

for name in STUB:
    print(f"{name}-bit set: {64 + 32 + 120 + STUB[name]} more bytes on chain for one cell, {64 + 120 + STUB[name]} for each further cell;",
          f"32 value proofs take {32 * (STUB[name] + BODY[name]) / 1e6:.2f} MB")
for name, cells, slots, full in ((112, 75, 128, False), (112, 7500, 4096, True), (112, 7500, 2048, True), (124, 7500, 1024, True)):
    size, prove, check = seals[name, slots, full]
    count = ceil(cells / slots)
    more = 216 + STUB[name] + count * size / cells
    evidence = TOWER_SEAL + count * size + cells * STUB[name]
    print(f"{name}-bit set, {cells} cells, {count} x {slots} slots: value seals {count * size / 1e3:.0f} kB, a payment grows by {more:.0f} bytes",
          f"({100 * more / (BASE + TOWER_SEAL / cells):.0f}%); evidence {evidence / 1e6:.3f} MB, of which stubs {cells * STUB[name] / 1e6:.3f},",
          f"{evidence * BLOCKS / 1e12:.2f} TB a year; checking {count * check / 1e3:.2f} s; sealing {prove * (count * slots if full else cells) / 1e3:.1f} core-s",
          f"on {cells * BODY[name] / 1e6:.0f} MB of bodies")
