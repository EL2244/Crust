"""What the relation of proofs/pingo-fixed.md saves, beside the form with 21 squares and ten levels of folding.

Run: python3 shared_fixed_costs.py   (seconds)
Both forms take the same masks. Rounds count from the message on, and spare commitments wait for the repeats of failed blocks.
The control is the count of entries and the bytes that the model gives for the relation of proofs/pingo-fixed.md, the form with nine levels.
"""
import json

import _pingo as model
from _pingo import *

NEW = dict(ENTRIES)
OLD = dict(direction=(9, 257), rank=(35, 1), small=(0, 29), carry=(1, 1), radius=(16, 1), pad=(20, 1), product=(57, 1),
           **{f"squares {k}": (m, 3) for k, m in enumerate((10, 36, 17, 12, 12, 34, 34))})
size = lambda entries, levels: lambda t, f, a: (ceil(sum(n * bits(m, t, f, 43) for m, n in entries.values()) / 8), (2 * levels + 1) * 32)
stream = lambda entries, levels: sum(n * (4 + 2 * (m + 43) / 8) for m, n in entries.values()) + (2 * levels + 1) * 32
F = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}
assert sum(n for _, n in OLD.values()) == 312 and sum(n for _, n in NEW.values()) == 311
print("T | bytes of entries and folding: ten levels, nine levels | bytes of streams for one seed and proof: ten levels, nine levels")
for t, f in F.items():
    print(f"{t} | {size(OLD, 10)(t, f, t)}, {size(NEW, 9)(t, f, t)} | {stream(OLD, 10):.0f}, {stream(NEW, 9):.0f}")
assert all(size(NEW, 9)(t, f, t) == proof_bytes(t, f, t) != size(OLD, 10)(t, f, t) for t, f in F.items())
TIGHT = {k: v for k, v in NEW.items() if "squares" not in k and "gap" not in k and k != "rank_root"} | {f"squares {k}": (m, 3) for k, m in enumerate((9, 31, 15, 11, 11, 33, 33))}
print("21 squares at the tight sizes, bytes of entries:", [size(TIGHT, 9)(t, f, t)[0] for t, f in F.items()])
print("row | kB sent and received at 5 rounds, with spare commitments ready: ten levels; nine levels")
for name, (b, top, n, first, second) in json.loads((Path(model.__file__).absolute().parent / "_pingo_rows.json").read_text()).items():
    if name.startswith("ramp"):
        (t, a), found = map(int, name.split()[1::2]), []
        for form in (size(OLD, 10), size(NEW, 9)):
            model.proof_bytes = form
            points = schedules(t, F[t], a, top, HINTS(second) * z_rate(PS, first) - model._fit.MARGIN, n)
            found.append((at_rounds(points, 5), other(points, 5, 3)))
        print(f"{name} | {found[0][0]:.2f}, {found[0][1]:.2f}; {found[1][0]:.2f}, {found[1][1]:.2f}")
