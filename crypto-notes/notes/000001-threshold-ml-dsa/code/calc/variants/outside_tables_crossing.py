"""Frazil against Serac for outside signers (proofs/outside-tables.md, section 6): the committees in which Serac asks less of a helper.

Run:  python3 outside_tables_crossing.py   (about a minute on four cores)

Both counts are price() of outside_tables_costs.py and of outside_serac_costs.py, for 17 signers, in kB sent for a later signature as the mean over helpers. They run over all M up to 25
and h < M/2, on all seeds and on min(M - 2h, h + 1) slots. Where the check folds on slots, both take blocks for the products of one slot, and an Open in each slot.
Serac's bytes turn on the matrix of its cores. Parts 1 and 2 take the stored matrices for h or more cheaters. Part 3 adds others that row A3 on cores admits: each stored one less a dealer,
and two from a search, all under the test of rank of cores_engine.py. Better ones may exist, so part 3 bounds Serac's bytes from above.
"""
import contextlib
import io
import sys
from itertools import combinations
from multiprocessing import Pool
from pathlib import Path

HERE, bad = Path(__file__).resolve().parent, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def load(name, start="", end='\nprint("1. Controls")', **space):
    text, space = (HERE / name).read_text(), {"__file__": str(HERE / name), "__name__": name, **space}
    with contextlib.redirect_stdout(io.StringIO()):
        exec(text[text.index(start):text.index(end)], space)
    return space


FR, OS = load("outside_tables_costs.py"), load("outside_serac_costs.py")
PK, CO = OS["OJ"]["PK"], OS["CO"]
distance = load("cores_engine.py", "def det(", 'print("\\n2. Matrices', Q=CO.Q, combinations=combinations)["distance"]


def matrix(cols):
    cols, k = [[p, c] for p, c in cols if c], len(cols[0][0])
    return dict(f=distance(cols, k) - 1, k=k, dealers=sum(c for _, c in cols), weight=max(sum(abs(p[r]) * c for p, c in cols) for r in range(k)), cols=cols)


less = lambda m: [matrix([[p, c - (i == j)] for j, (p, c) in enumerate(m["cols"])]) for i in range(len(m["cols"]))]
FOUND = [matrix(x) for x in (      # columns, each with its number of dealers
    [[[0, 0, 1, 1], 2], [[0, 1, 0, 0], 1], [[0, 1, 1, 0], 1], [[0, 1, 1, -1], 1], [[1, 0, 0, 0], 1], [[1, 0, 0, 1], 2], [[1, -1, 0, 0], 1], [[1, -1, 1, 0], 1], [[1, -1, 1, -1], 1]],
    [[[0, 0, 0, 1], 1], [[0, 0, 1, 0], 1], [[0, 0, 1, 1], 2], [[0, 1, 0, 0], 2], [[0, 1, 0, 1], 1], [[1, 0, 0, 0], 1], [[1, 0, 0, 1], 1], [[1, 0, -1, 1], 1], [[1, 1, -1, 1], 2], [[1, -1, 0, 0], 1], [[1, -1, 1, 0], 2]])]
MORE = {}
for m in FOUND + [x for m in CO.MATRICES if m["f"] <= 12 for x in less(m)]:      # the fewest Shows for each shape
    shape = m["f"], m["k"], m["dealers"], m["weight"]
    MORE[shape] = min(MORE.get(shape, m), m, key=lambda m: CO.shows(m, 22))


def engine(M, h, k, codes, l=256):
    if k > 1:
        PK["FAM"].setdefault((M, h, k), PK["family"](M, h, k))
    e = OS["Slots"](M, h, h + 1, k, l) if k > 1 else OS["seeds"](M, h)
    e.opt, leaders, whole = dict(e.opt, flat=M > 3 * h), e.matrices()[:1], e.batch
    e.matrices = lambda: leaders + codes
    if k > 1 and M <= 3 * h:
        e.batch = lambda rows, leaves, ring=0: (lambda x: dict(x, sent=x["sent"] + (k - 1) * (l / 8 + l / 2 * bool(ring)) * (h + 1) / M))(whole(rows / k, leaves, ring / k))
    return e


serac = lambda M, h, k, codes: [OS["price"](engine(M, h, k, codes), 17, s, b, nonces=k * round(36 / k))["up"] for s, b in ((2, 1), (2, 2), (3, 3))]
fits = lambda M, h, codes: [m for m in codes if m["f"] >= h and m["dealers"] <= M]


def both(s):
    return serac(*s, fits(*s[:2], CO.MATRICES)), serac(*s, fits(*s[:2], CO.MATRICES + list(MORE.values()))), [FR["price"](*s, 17, n)["up"] for n in (1, 2, 0)]


ALL = [(M, h, k) for h in range(1, 13) for M in range(2 * h + 1, 26) for k in sorted({1, min(M - 2 * h, h + 1)})]
with Pool(4) as pool:
    rows = dict(zip(ALL, pool.map(both, ALL, 4)))
figures = lambda s, i: print("   %d; %d; %d |" % s, ", ".join("%.1f" % v for v in rows[s][i]), "|", ", ".join("%.1f" % v for v in rows[s][2]))


def spans(xs):
    runs = [[x for x in xs if x >= a and all(y in xs for y in range(a, x))] for a in xs if a - 1 not in xs]
    return ", ".join(str(r[0]) if len(r) == 1 else "%d to %d" % (r[0], r[-1]) for r in runs) or "none"


def leads(i):
    for supply, slots in (("all seeds", False), ("slots", True)):
        for h in range(1, 13 - slots):
            cell = lambda plan, rival: spans([s[0] for s, r in rows.items() if s[1] == h and (s[2] > 1) == slots and r[i][plan] < r[2][rival]])
            print("   %s, h = %d |" % (supply, h), " | ".join(cell(p, 0) + "; " + cell(p, 1) for p in range(3)))


print("1. Helpers; corrupt; slots | Serac in two stages, with two blocks, in three and three | Frazil with one position a step, two, and in the pipeline")
for s in ALL:
    if s[0] in ((2 * s[1] + 1, 25) if s[2] == 1 else (2 * s[1] + 2, 3 * s[1] + 1, 25)):
        figures(s, 0)
print("2. The M at which Serac sends less than Frazil with one position a step; with two | in two stages | with two blocks | in three and three")
leads(0)
print("3. The same with further matrices. From the search: cheaters, lines, dealers, weight", [(m["f"], m["k"], m["dealers"], m["weight"]) for m in FOUND])
leads(1)
for s in ALL:
    if s[0] - 2 * s[1] == s[2] <= 2 and rows[s][1][0] < rows[s][0][0] - 0.05:
        figures(s, 1)


def stored(name, plans):
    lines = [line.split("|") for line in (HERE / name).read_text().split("\n3. ")[0].splitlines() if "|" in line]
    pair = lambda x: (int(x.split(";")[0]), int(x.split(";")[1].split(",")[0]))
    return {(*pair(x[0]), pair(x[0])[0] - 2 * pair(x[0])[1], plans.index(x[1].strip())): int(x[2].split("/")[0]) for x in lines if x[1].strip() in plans}


old = stored("outside_serac_costs.out", ("two stages", "two stages, two blocks", "three stages, three blocks")), stored("outside_tables_costs.out", ("one position a step", "two", "pipeline"))
check("the %d and %d figures that the two scripts print for these schedules return" % tuple(map(len, old)), all(round(rows[s[:3]][2 * side][s[3]]) == v for side in (0, 1) for s, v in old[side].items()))
moved = sum(round(serac(*s[:3], fits(99, s[1], CO.MATRICES))[s[3]]) != v for s, v in old[0].items())
check("control: with matrices that have more dealers than helpers, %d figures of Serac move" % moved, moved)
FOLD, size = [s for s in ALL if s[2] > 1 and s[0] <= 3 * s[1]], (1280 * 91 * 36, 17, 1280 * 217)
gap = lambda s, e: abs(OS["SC"]["batch"](e, *size)["sent"] - FR["FR"]["ring_check"](*s, *size)["sent"])
ring = lambda s: 256 if s[0] + s[2] > 32 else 260
check("in the %d committees whose check folds on slots, both counts give a batch of nonces the same bytes" % len(FOLD), all(gap(s, engine(*s, [], ring(s))) < 1e-6 for s in FOLD))
check("control: counted on one slot it differs in each", all(gap(s, (lambda e: (setattr(e, "opt", dict(e.opt, l=ring(s), lr=ring(s))), e)[1])(engine(*s[:2], 1, []))) > 1 for s in FOLD))
check("the two matrices from the search keep their rank after any five and any seven dealers are removed", [m["f"] for m in FOUND] == [5, 7])
check("control: each loses this with some dealer less", all(min(x["f"] for x in less(m)) < m["f"] for m in FOUND))
sys.exit(1 if bad else 0)
