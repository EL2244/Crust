"""What falling widths save on cores (proofs/large-lines.md, section 4): kept bits, a core net of the lost passes, and a later signature of Serac for large groups.

Run:  python3 large_codes_widths.py        (a few seconds)

A core is counted as its kept bits and 40 more for dealing, lifts and low digits, over the chance (1 - cut / q)^1536 that no place is lost, as best_core does.
A signature is the least kB sent within 10.3 rounds on pair keys in the model of moulin_large_costs.py, with equal widths 18 to 22 and with the widths 22, 21, 20, 19, 18.
"""
import sys

import _large_codes as LC
from _large import Large
from moulin_large_costs import pick, rows

FALLING, bad = [22, 21, 20, 19, 18], []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


net = lambda c: (c["kept"] + 40) / (1 - c["cut"] / LC.Q) ** 1536
saved = []
for M, f, T, size in ((50, 16, 34, (14, 14, 36, 288)), (64, 21, 43, (12, 12, 44, 264)), (100, 33, 67, (8, 8, 68, 272))):
    code, e = LC.CODES[M, f], Large(M, f, 2, w=8, lanes=4)
    flat, fall = LC.best_core(code, extra=40, graded=False), LC.core(code, FALLING)
    a = pick(rows(e, T, size=size, chains=[LC.core(code, b) for b in (18, 19, 20, 21, 22)]), 10.3)["kB"]
    b = pick(rows(e, T, size=size, chains=[fall]), 10.3)["kB"]
    saved.append([100 * (1 - y / x) for x, y in ((flat["kept"], fall["kept"]), (net(flat), net(fall)), (a, b))])
    print("   %d of %d, f = %d: kept bits %.0f at width %d, %.0f falling; points lost %d, %d; kB sent %.1f, %.1f; saved %.1f%% of kept bits, %.1f%% of a core, %.1f%% of a signature"
          % (T, M, f, flat["kept"], flat["last"], fall["kept"], flat["cut"] + 16, fall["cut"] + 16, a, b, *saved[-1]))
low, high = [min(x) for x in zip(*saved)], [max(x) for x in zip(*saved)]
check("the saving is 1.5 to 4% of the kept bits, 2 to 3% of a core and about 1% of a signature", (round(low[0], 1), round(high[0]), round(low[1]), round(high[1]), round(low[2]), round(high[2])) == (1.5, 4, 2, 3, 1, 1))
code = LC.CODES[100, 33]
check("control: widths that fall by two digits an adder cost a core more than equal widths", net(LC.core(code, [23, 21, 19, 17, 15])) > net(LC.best_core(code, extra=40, graded=False)))
sys.exit(1 if bad else 0)
