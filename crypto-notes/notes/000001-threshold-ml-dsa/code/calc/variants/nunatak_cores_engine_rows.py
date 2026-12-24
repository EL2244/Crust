"""Rows of Nunatak on cores and of its form with the hash left alone on the proved engines, beside those of cores_joined_costs.py.

Run:  python3 nunatak_cores_engine_rows.py      (about two minutes)

Each entry is kB sent by the busiest party / kB received for a later signature, core-seconds and rounds after the message, in batches
of 32 attempts unless a line names another size. Engines, counts and searches are those of cores_joined_costs.py. A key keeps one
profile, so first batches and first signatures take the constants that the search gives for later signatures.
"""
import contextlib
import io
import sys
from pathlib import Path

import numpy      # both serve the scripts that are read below
import scipy

HERE, bad = Path(__file__).resolve().parent, []
J = {"__file__": str(HERE / "cores_joined_costs.py"), "__name__": "joined"}
with contextlib.redirect_stdout(io.StringIO()):
    exec((HERE / "cores_joined_costs.py").read_text().split('print("1. Controls")')[0], J)
GC, PL, CO, DE, PK = J["GC"], J["PL"], J["CO"], J["DE"], J["PK"]
seeds, Slots, nun, pla, show = J["seeds"], J["Slots"], J["nun"], J["pla"], J["show"]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def own(e, top, stages, **k):
    """The signer's own count, which also takes parts of the nonce and the ring top."""
    GC["price"] = J["reader"]
    try:
        return GC["best"](e, top, stages, **k)
    finally:
        GC["price"] = J["nunatak"]


def fixed(space, search, *a):
    """The row of the search, and the kB of a first batch of 32 with its signature, without it, and of the cheapest first signature, at the constants of this row."""
    price, seen = space["price"], []

    def keep(*x, **y):
        seen.append((price(*x, **y), x, y))
        return seen[-1][0]
    space["price"] = keep
    try:
        row = search(*a)
    finally:
        space["price"] = price
    x, y = next((x, y) for r, x, y in seen if r == row)
    whole = price(*x, **y, first=32)
    return row, (whole[0], whole[0] - whole[7], min(price(*x, **y, first=K)[0] for K in (4, 8))), whole


print("1. Nunatak on cores, all seeds: three stages | batches of 128 | six stages and five parts of the nonce | the ring top | a first batch of 32 with its signature, and without it")
three, first = {}, {}
for f in (2, 3, 4, 6, 8, 10, 12):
    e = seeds(f)
    three[f], first[f], _ = fixed(GC, nun, e, 3)
    rows = three[f], nun(e, 3, size=128), own(e, "binary", 6, parts=5), own(e, "ring", 3)
    print(f"   {f + 1} of {2 * f + 1} |", " | ".join(map(show, rows)), "| %.0f, %.0f" % first[f][:2], "; saved by 128: %.1f%%, by parts: %.1f%%" % tuple(100 * (1 - x[0] / rows[0][0]) for x in rows[1:3]), flush=True)
check("three stages return 96, 120, 132, 158, 184, 207, 231", [round(three[f][0]) for f in three] == [96, 120, 132, 158, 184, 207, 231])
check("at 9 of 17 the first batch lies within 5% of the 1.5 MB of the runs", abs(first[8][1] / 1500 - 1) < 0.05)
check("control: constants that are searched for the first batch alone lie over 5% lower", nun(seeds(8), 3, first=32)[0] < 0.95 * first[8][0])
check("both counts agree on whole messages", abs(own(seeds(8), "binary", 3)[0] - three[8][0]) < 1e-6)
for f in (2, 8, 12):
    print("   %d of %d: %.1f attempts, %.2f cores, %.2f nonces, %.0f kB after the message" % (f + 1, 2 * f + 1, *three[f][4:8]))
turns = [nun(seeds(8), s, among=17) for s in (1, 3)]
print("   17 prepare, nine sign in turns among them, one stage | three stages:", " | ".join(map(show, turns)), flush=True)
check("control: turns send less than nine fixed signers", turns[1][0] < three[8][0] - 10)
print("   nine slots among 25, batches of 128, fixed | in turns among 17:", " | ".join(show(nun(Slots(25, 8, 9, 9), 3, size=128, among=a)) for a in (None, 17)))
print("   nine slots among 25, a first batch of 32 with its signature: %.0f kB sent, %.0f received, %.0f s" % fixed(GC, nun, Slots(25, 8, 9, 9), 3)[2][:3])
print("   packed wires among 25, in turns among 17, one stage, keys of 5, 3 and 2:", " | ".join(show(nun(PK["Packed"](25, 8, 9, g, 5), 1, among=17)) for g in (5, 3, 2)), flush=True)

print("\n2. The hash left alone: one stage | three stages | a first batch of 32 with its signature, and without it | first signature (batches of 4 and 8)")
for f in (2, 3, 4, 6, 8, 10, 12):
    e = seeds(f)
    three[f], first[f], _ = fixed(vars(PL), pla, e, 3)
    print(f"   {f + 1} of {2 * f + 1}, all seeds |", show(pla(e, 1)), "|", show(three[f]), "| %.0f, %.0f | %.0f" % first[f], flush=True)
check("three stages return 139, 207, 277, 333, 434", [round(three[f][0]) for f in (2, 4, 6, 8, 12)] == [139, 207, 277, 333, 434])
check("at 9 of 17 the first batch lies within 5% of the 2.0 MB of the runs", abs(first[8][1] / 2000 - 1) < 0.05)
print("   in turns among all 2f + 1 preparers, three stages, f = 3 and 8:", " | ".join(show(pla(seeds(f), 3, among=2 * f + 1)) for f in (3, 8)), flush=True)
print("   masks of nine values, three stages, 13 of 25:", show(PL.best(seeds(12), 3, -1)), flush=True)
groups = PL.groups
PL.groups = lambda e, n: groups(CO.Engine(e.M, e.f, e.T) if isinstance(e, DE["Dealt"]) else e, n)      # as in part 3 there
pairs = {f: fixed(vars(PL), pla, DE["Dealt"](2 * f + 1, f, f + 1, 2), 3) for f in (6, 8, 12)}
print("   pair keys, three stages, 7 of 13, 9 of 17 and 13 of 25:", " | ".join(show(x[0]) for x in pairs.values()))
print("   pair keys, nine in turns among 17:", show(pla(DE["Dealt"](17, 8, 9, 2), 3, among=17)), "; a first batch of 32 at 13 of 25 with its signature, and without it: %.0f, %.0f" % pairs[12][1][:2])
check("13 of 25 on pair keys returns 1248", round(pairs[12][0][0]) == 1248)
sys.exit(1 if bad else 0)
