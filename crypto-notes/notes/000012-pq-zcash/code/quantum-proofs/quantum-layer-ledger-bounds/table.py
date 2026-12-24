#!/usr/bin/env python3
"""The two tables of Section F. Rows through the levels assume (S1)-(S4) with no loss."""

import sys

sys.dont_write_bytecode = True
from bits import BLOCK, D62, SETS, SUPPLY, TRIPLE, bits, bound, crossing, tenth

DEPTHS = {"P1": TRIPLE, "P1 as specified": TRIPLE, "P2": (None,), "P2 as specified": (None,), "wide PD": (D62,)}


def row(name, terms, **kw):
    print(name, *(bits(P, terms, DEPTHS[s], **kw) for s, P in SETS.items()), sep=" | ")


print("bound", *SETS, sep=" | ")
row("one layer", ("layer",))
row("the fold", ("fold",))
row("supply integrity and burning (c1)", ("c1",))
row("blocking (c1 + c2)", ("c1", "c2"))
print()
for L in (0, 10, 14):
    row(f"supply integrity and burning, L = {L}", SUPPLY, L=L)
row("blocking, L = 14", BLOCK)
row("supply integrity, L = 14, at 1/2", SUPPLY, level=0.5)
print(
    "supply integrity, L = 14, classical attacker",
    *(tenth(crossing(lambda C: bound(0, None, P, SUPPLY, classical=C))) for P in SETS.values()),
    sep=" | ",
)
