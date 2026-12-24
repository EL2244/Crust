"""The row of security/margins.md whose key has the widths (0.7, 0.5): on its floor, the narrower key, and at the price of these widths.

Run: python3 narrow_half_rows.py
"""
import os

import _margins as margins

DATA = os.path.join(os.path.dirname(os.path.abspath(__file__)), "_data")
NAMES = ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further", "quoted/narrow-keys")
ROWS = (("Rime with earned responses on small groups, under adaptive corruption", "rime-earned-groups", {"T": 17, "N": 25, "att": 112}, {"Ad": 1}),)
FLOOR = "mlwe-glaze87-late"
instances, designs = margins.load([os.path.join(DATA, f + ".json") for f in NAMES])

print("row | key | margin in gates; at depth 2^40; at depth 2^64")
for name, ident, cell, counts in ROWS:
    entries = [d for d in designs if d["id"] == ident and not margins.is_strong(d) and all(d["setting"].get(k) == v for k, v in cell.items())]
    for key in (FLOOR, "narrow-half"):
        pricers = {m: margins.Pricer({**instances, FLOOR: instances[key]}, designs, x) for m, x in margins.models().items()}
        out = {}
        for oracle in ("ROM", "QROM"):
            out.update(margins.row(next(d for d in entries if d["model"] == oracle), pricers, counts, False))
        print("%s | %s | %s" % (name, instances[key]["label"], "; ".join("%+.2f" % out[m]["margin"] for m in ("gates", "q40", "q64") if m in out)))
