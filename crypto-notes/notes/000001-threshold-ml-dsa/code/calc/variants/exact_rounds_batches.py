"""Yedoma in fewer rounds: the term that streams from AES add to Theorem 10' (proofs/exact-fewer-rounds.md, section 3).

Run:  python3 exact_rounds_batches.py              (under a minute)
      python3 exact_rounds_batches.py --controls   puts sources and masks of a batch under one key and leaves out the streams of a turn; the three checks must then fail
The term is a sum over the keys that one hidden seed gives AES, of the square of the blocks over 2^129, on mean batches of 32 to 36 attempts that do not fail.
Forms, loads and picks are those of exact_rounds_costs.py: the forms with locks of section 2, on blocks of up to 24 attempts. The count is for the mean seed, lines count at their mean,
and all streams of an attempt in a run count as one. A residue takes 40 bits modulo q and 16 modulo p, as in exact_slots_costs.py, which is more than the engine's specification reads.
"""
import contextlib
import io
import sys
from inspect import signature
from math import ceil, log2
from pathlib import Path

from _exact_gates import CODES

HERE, bad, WRONG = Path(__file__).resolve().parent, [], "--controls" in sys.argv
sys.argv = sys.argv[:1]


def part(name):
    space = {"__file__": str(HERE / name), "__name__": "costs"}
    with contextlib.redirect_stdout(io.StringIO()):
        exec((HERE / name).read_text().rsplit('\nif __name__ == "__main__":', 1)[0], space)
    return space


Z, S = part("exact_rounds_costs.py"), part("exact_slots_costs.py")
Y, SE, plan, pick, HOT, SLOTS, p = (Z[x] for x in ("Y", "SE", "plan", "pick", "HOT", "SLOTS", "p"))
EB, EP, EQ = Y["EB"], Y["EP"], Y["EQ"]


def named(*a, **o):
    """plan(), with its arguments by name."""
    given = signature(plan).bind(*a, **o)
    given.apply_defaults()
    return dict(plan(*a, **o), form=given.arguments)


Z["plan"] = named


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def aes(x):
    """log2 of the term over 2^64 signatures, the bits in each stream of a batch and of its turn, and the signatures that a batch serves."""
    M, f, T, slots, k, form, kind, carry, chain, narrow = (x["form"][n] for n in "M f T slots k form turn carry chain narrow".split())
    flat, a, y, t, share = T > 3 * f, x["a"], x["y"], x["load"], (M - f) / M
    gates, per = (1 - (1 - p) ** k) * a / k, ceil(32 / slots) * slots / a      # gates for a signature, and signatures for a batch
    hot = (True,) * 3 if kind == "full" or chain and not flat else (form == "whole" and carry and not flat, False, False)
    rows, times, tabs = (SLOTS, (a, y, a), (a, y if form == "staged" else a, a)) if carry else (((26, 24, 64), (20, 20, 64)), (a, a), (a, a))
    tables = sum(n * j * HOT * h for n, (j, _, _), h in zip(tabs, rows, hot))
    b = SE["batch"](M, f, int((t["products"] + tables * (kind == "none")) * per), (t["in_q"] + t["in_p"] + gates * 1536 * (10 - narrow) * f) * per + 620 * M)
    drawn = 40 * t["lines"] + 1.6 * t["in_p"] / f if CODES[Y["LIKE"].get((M, f), (M, f))].get("set") else (t["in_q"] * 40 / 23 + t["in_p"] * 1.6) * share
    source = (drawn + gates * 1536 * (50 - narrow)) * per
    mask = (t["kept"] + tables * (kind == "none") + 16 * t["prod_p"] + (t["in_q"] + t["in_p"]) * share) * per + 8 * b["parts"]["link"] * (M - f)
    blind = 8 * M * slots * (2 * EB + 1.6 * (3 * EP + 2 * EQ))
    streams = [source + mask, blind] if WRONG else [source, mask, blind]
    if kind != "none" and not WRONG:      # the batch of (B3): tables, the values of R and S, levels, and blinds
        values = sum(n * j * 256 * (1 + (kind == "full")) for n, (j, _, _) in zip(times, rows))
        levels = Z["sealed"](M, f, max(tables, 1) * per, *[v * per for v in Z["turned"](times, rows, kind == "full")], slots)["values"]
        streams += [(tables + 16 * values) * per + 8 * levels * (EB + 1.6 * EP), 8 * M * slots * 2 * (EB + 1.6 * EP)]
    run = a * (8 * x["drawn"] / a) ** 2
    return log2((sum(v * v for v in streams) / per + run) / 2 ** 14 / 2 ** 129) + 64, streams, per


print("1. Controls")
base = lambda M, f, s, k=1: named(M, f, M, s, k, "staged", verdicts=True)
x, z = [aes(base(M, f, 1))[0] for M, f in ((3, 1), (17, 8), (25, 12))], [S["aes_plain"](M, f) for M, f in ((3, 1), (17, 8), (25, 12))]
check("for the base among 3, 17 and 25 the term is 2^%.1f, 2^%.1f and 2^%.1f, and exact_slots_costs.py gives 2^%.1f, 2^%.1f and 2^%.1f" % (*x, *z), all(abs(u - v) < 0.05 for u, v in zip(x, z)))
cells = ((4, 1, 2), (10, 3, 4), (13, 4, 5), (25, 8, 9))
x, z = [aes(base(*c))[0] for c in cells], [S["Row"](*c).later()["aes"] for c in cells]
check("on slots among 4, 10, 13 and 25 it is " + ", ".join("2^%.1f" % v for v in x) + ", and the finer count there gives " + ", ".join("2^%.1f" % v for v in z), all(abs(u - v) < 0.25 for u, v in zip(x, z)))
x, streams, per = aes(named(25, 12, 25, 1, 24, "whole", "full", carry=False))
hand = 32 * 46 * (1054 + 512 * 16)      # 46 slots, each with its tables and two vectors of 256 values
check("a full turn of 32 attempts among 25 with no K carried reads %.1f Mbit of masks, by hand %.1f, and the streams of %s Mbit give 2^%.1f for a batch, as the term over %.2f signatures does (2^%.1f)" % (
    streams[-2] / 1e6, hand / 1e6, ", ".join("%.1f" % (v / 1e6) for v in streams), log2(sum(v * v for v in streams[:2]) + hand * hand) - 143, per, x - 64 + log2(per)),
    abs(streams[-2] / hand - 1) < 0.01 and abs(log2(sum(v * v for v in streams[:2]) + hand * hand) - 143 - (x - 64 + log2(per))) < 0.02)
if WRONG:
    print(len(bad), "checks fail")
    sys.exit(len(bad) != 3)

AT, every = (4.5, 5, 6, 8, 12), []
ROWS = ((4, 1, 4, 2), (10, 3, 10, 4), (13, 4, 13, 5), (25, 8, 25, 9), (4, 1, 3, 2), (10, 3, 7, 4), (13, 4, 9, 5), (25, 8, 17, 9), (3, 1, 3, 1), (5, 2, 5, 1), (9, 4, 9, 1), (17, 8, 17, 1), (25, 12, 25, 1))
row = lambda res: [aes(x)[0] if x else None for x in (pick(res, r) for r in AT)]
show = lambda v: ", ".join("-" if x is None else "%.1f" % x for x in v)
print("\n2. log2 of the term over 2^64 signatures, at the cheapest form within", AT, "rounds | attempts for a signature | the base, one and eight at once")
for c in ROWS:
    res = Z["plans"](*c)
    every += [x for x in row(res) if x]
    print("  ", c, "|", show(row(res)), "|", show([x and x["a"] for x in (pick(res, r) for r in AT)]), "|", show([aes(named(*c, k, "staged", verdicts=True))[0] for k in (1, 8)]), flush=True)
print("   all these picks: 2^%.1f to 2^%.1f" % (min(every), max(every)))
for k in (12, 24):
    far = [max((y for y in Z["plans"](*c) if y["form"]["k"] == k), key=lambda y: aes(y)[0]) for c in ROWS]
    print("   the largest over all forms with blocks of %d, at %.1f attempts for a signature:" % (k, far[0]["a"]), show([aes(x)[0] for x in far]))
sys.exit(1 if bad else 0)
