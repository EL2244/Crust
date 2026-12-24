#!/usr/bin/env python3
"""Values of kits from calc/variants/_ogive.py, the script behind the proof, which shares no code with the crate or this reference.

Run: python3 pins.py kits      prints ../vectors/kits.txt
     python3 pins.py making    prints values of src/making/tests.rs, as words that stand in a row there (tools/reference.py)
"""
import sys
from pathlib import Path

from mpmath import mp

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "calc" / "variants"))
from _ogive import alias, kit_counts, layers, pool_bytes

if sys.argv[1:] not in (["kits"], ["making"]):
    sys.exit(__doc__)
mp.prec = 300
tables = {g: alias(g) for g in (3, 4)}
if sys.argv[1] == "kits":
    print("# The alias tables of a kit's low part, for g = 3 and 4: the threshold of 80 bits and the alias of each index.")
    print("# They are alias(3) and alias(4) of calc/variants/_ogive.py, which computes the masses at 300 bits.")
    for g, (thr, other, _) in tables.items():
        print(f"thr {g} =", *(f"{x:020x}" for x in thr))
        print(f"alias {g} =", *other)
else:
    grids = {1: (3, 6, 2), 4: (4, 7, 2)}  # the steps, the circle and the blocks under zero of rows 1 and 4
    counts = {row: kit_counts(*g) for row, g in grids.items()}
    print(*(x for row, g in grids.items() for x in (row, *counts[row], layers(*g))))
    print(*(x for row, kits in ((1, 16), (1, 1024), (4, 1024)) for x in (row, kits, pool_bytes(kits, *counts[row]), layers(*grids[row]) + 5)))
    for g, spans in (3, [(0, 4)]), (4, [(1, 4), (4, 7)]):
        print("alias", g, 1, *tables[g][1])
        for a, b in spans:
            print("alias", g, 0, *[a] * (a > 0), b, *(hex(x) if x else 0 for x in tables[g][0][a:b]))
