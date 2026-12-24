"""Prices on circulant codes of the signers whose batches can be spoiled (proofs/cores-circulant.md), where a group keeps to one item.

Run:  python3 cores_circulant_reuse.py              (about a quarter of an hour)

The counts and searches are those of cores_joined_costs.py and seed_outside_costs.py. Only the code changes. An entry gives kB sent / kB received
for a later signature, as printed -> on the code named. A first signature takes a batch of six on both sides, so its left cell lies above the printed one, which takes four. Places of an item that fill no set of groups take the cheapest code or matrix.
"""
import contextlib
import io
import sys
from pathlib import Path

import _circulant as CI

HERE, ALL, bad, got, down = Path(__file__).resolve().parent, "--all" in sys.argv, [], {}, {}


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(name, mark):
    space = {"__file__": str(HERE / name), "__name__": name}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().split(mark)[0], space)
    CI.patch(space)
    return space


PICK = {"5,2:1,2,2b", "7,2:2,3,4b", "7,3:2,4,5b", "9,4:1,2,3", "9,4:4,9,11", "10,3:4,6,9", "13,4:3,5,8b", "13,6:3,7,10", "17,8:4,9,15", "17,8:2,5,8", "25,8:1,2,4", "25,8:2,3,7", "21,10:3,7,13", "25,12:2,5,9"}
J = part("cores_joined_costs.py", 'print("1. Controls")')
seeds, Slots, Dealt, Packed, PL = J["seeds"], J["Slots"], J["DE"]["Dealt"], J["PK"]["Packed"], J["PL"]
groups = PL.groups
PL.groups = lambda e, n: groups(J["CO"].Engine(e.M, e.f, e.T) if isinstance(e, Dealt) and e.k == 1 else e, n)


def line(name, e, work, plans, at=1, secs=2, **k):
    codes = [m for m in CI.usable(e) if ALL or m["name"] in PICK]
    out, key = [], plans[len(plans) > 1]
    new = [(CI.under(m, lambda: work(e, key[0], **dict(k, **key[1])), stages=key[0]), m) for m in codes]
    if ALL:
        print("        ", [(m["name"], round(x[0], 1), round(x[at])) for x, m in new])
    m = min(new, key=lambda x: x[0][0] + x[0][at] / 10)[1]
    for s, o in plans:
        few = [x for x in codes if x is m or s > key[0]]
        out.append((work(e, s, **dict(k, **o)), min((CI.under(x, lambda: work(e, s, **dict(k, **o)), stages=s) for x in few), key=lambda x: x[0])))
    got[name], down[name] = out, [(x[:at + 1], y[:at + 1]) for x, y in out]
    print("  ", name, "|", m["name"], "|", ", ".join("%.0f/%.0f -> %.0f/%.0f" % (x[0], x[at], y[0], y[at]) for x, y in out), "| %.2g -> %.2g s" % (out[len(plans) > 1][0][secs], out[len(plans) > 1][1][secs]), flush=True)


SPARE = ((7, 2, 3), (10, 3, 4), (13, 4, 5), (25, 8, 9))
print("1. Nunatak on cores, batches of 32: one, three and six stages, three with top bits first, and a first signature from a batch of six")
print("   Rows on keys give the first two. Rows on slots give one and three stages, then three with top bits first.")
plans = ((1, {}), (3, {}), (6, {}), (3, dict(plan=2)), (3, dict(first=6)))
for f in (3, 4, 6, 8, 10, 12):
    line(f"N {f + 1} of {2 * f + 1}", seeds(f), J["nun"], plans)
for g in (7, 5, 3, 2):
    line(f"N 13 of 25, keys of {g}", Dealt(25, 12, 13, g), J["nun"], plans[:2])
for g in (7, 5, 3, 2):
    e = Dealt(25, 12, 13, g)
    e.xi = "input"
    line(f"N 13 of 25, keys of {g}, inputs of residues", e, J["nun"], plans[:2])
print("   on the code with one output, 13 of 25 on seeds and on keys of five:", ["%.0f" % CI.under(CI.MATRIX["25,12:1,3,5"], lambda: J["nun"](e, 3)[0], stages=3) for e in (seeds(12), Dealt(25, 12, 13, 5))])
for M, f, k in SPARE:
    for among in (None, 2 * f + 1):
        line(f"N {f} among {M}, {k} slots, " + (f"in turns among {among}" if among else "fixed"), Slots(M, f, f + 1, k), J["nun"], plans[:2] + plans[3:4], among=among)
for g in (5, 3, 2):
    line(f"N 8 among 25, packed keys of {g}, in turns", Packed(25, 8, 9, g, 5), J["nun"], plans[:2], among=17)
check("with the switch off the printed rows return", [round(got[n][1][0][0]) for n in ("N 5 of 9", "N 9 of 17", "N 13 of 25", "N 13 of 25, keys of 7", "N 13 of 25, keys of 2", "N 8 among 25, 9 slots, fixed", "N 8 among 25, 9 slots, in turns among 17", "N 8 among 25, packed keys of 5, in turns")] == [132, 184, 231, 299, 742, 64, 46, 107])
print("2. The hash left alone, batches of 32: one and three stages on seeds, three stages on keys and on slots")
for f in (4, 6, 8, 12):
    line(f"P {f + 1} of {2 * f + 1}", seeds(f), J["pla"], plans[:2])
for g in (7, 5, 3, 2):
    line(f"P 13 of 25, keys of {g}", Dealt(25, 12, 13, g), J["pla"], plans[1:2])
for M, f, k in SPARE[1:]:
    for among in (None, 2 * f + 1):
        line(f"P {f} among {M}, {k} slots, " + (f"in turns among {among}" if among else "fixed"), Slots(M, f, f + 1, k), J["pla"], plans[1:2], among=among)
check("with the switch off the printed rows return", [round(got[n][-1][0][0]) for n in ("P 5 of 9", "P 9 of 17", "P 13 of 25", "P 13 of 25, keys of 5", "P 8 among 25, 9 slots, fixed", "P 8 among 25, 9 slots, in turns among 17")] == [207, 333, 434, 611, 109, 78])
print("3. Helpers on cores for 17 signers, two stages of top bits: three blocks and one block; a helper's bytes")
O = part("seed_outside_costs.py", 'print("1. Cores with')
for name, e in O["ENGINES"][3:] + [("25; 8, keys of five", O["DE"]["Dealt"](25, 8, 9, 5)), ("25; 12, keys of five", O["DE"]["Dealt"](25, 12, 13, 5))]:
    line("H " + name, e, lambda e, s: O["SV"]["search"](e, 17, 2, s), ((3, {}), (1, {})), 4, 5)
    print("      signer %.1f -> %.1f, and %.1f -> %.1f in three blocks" % (got["H " + name][1][0][1], got["H " + name][1][1][1], got["H " + name][0][0][1], got["H " + name][0][1][1]))
check("with the switch off the printed rows return", [round(got["H " + n][1][0][0]) for n in ("7; 2, three slots", "13; 4, five slots", "17; 8, seeds", "25; 8, nine slots", "25; 12, keys of five")] == [79, 80, 335, 73, 610])
check("each row receives less, but beside two corrupt with fixed signers", all(y[-1] < x[-1] for n, v in down.items() for x, y in v if "2 among 7, 3 slots, fixed" not in n))
sys.exit(1 if bad else 0)
