#!/usr/bin/env python3
"""rounds.py < output of bin/rounds : names each round that Lean's references have for the circuit file.

Kinds and degrees are those of the schedules in code/short-proofs/tower-inner-protocols/rounds.py, matched in order.
The grinding bits, the words sent and the levels come from the circuit file. A round whose bits differ from the schedule's stops the script.
"""
import contextlib
import io
import itertools
import os
import runpy
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
with contextlib.redirect_stdout(io.StringIO()):
    page = runpy.run_path(os.path.join(HERE, "../../short-proofs/tower-inner-protocols/rounds.py"))

lines = [l.split() for l in sys.stdin]
names = list(dict.fromkeys(l[1] for l in lines if l[0] == "round"))
rounds = {n: [tuple(map(int, l[2:])) for l in lines if l[:2] == ["round", n]] for n in names}
levels = {n: [l[2:] for l in lines if l[:2] == ["level", n]] for n in names}
schedule = next(l for l in lines if l[0] == "schedule")
lengths = list(map(int, schedule[schedule.index("lengths") + 1:schedule.index("calls")]))


def opening(lv):
    """The rounds after the folds of level 0: samples, folds and points of each level, then the closing sum rounds."""
    out = []
    for j, (x, nxt) in enumerate(itertools.zip_longest(lv, lv[1:])):
        if nxt:
            out.append((f"samples {j + 1}", None, int(nxt[6])))
        out.append((f"points {j}", None, int(x[5])))
        if nxt:
            out += [(f"fold {j + 1}", None, int(nxt[6]))] * int(nxt[0])
    return out + [("closing sum", 2, None)] * (int(lv[-1][1]) - int(lv[-1][0]))


def expected(n, margin):
    if n in "VS":
        f = next(l for l in lines if l[:2] == ["leaf", n])
        v = dict(zip(f[2::2], map(int, f[3::2])))
        # the schedule's first round, the seeds, is squeezed from the roots and has no message
        s, fixed = page["wallet"](v["k"], v["rho"] - 1)[1:], {"first coins": 8 + margin, "one factor": 6 + margin, "zeta": 13 + margin, "points": v["gq"]}
    elif n == "batch":
        s, fixed = page["batch"](lengths), {"one factor": 5 + margin, "fold": int(levels[n][0][6])}
    else:
        s, fixed = page["block"](int(n[3:])), {"samples": int(levels[n][0][6]), "fold": int(levels[n][0][6])}
    s = [(k, d, fixed.get(k)) for k, _, _, d in s] + (opening(levels[n]) if levels[n] else [])
    return [(k, d, g if g is not None else page["clog2"](d) + 4 + margin) for k, d, g in s]


def history():
    layer = [("eq", 2)] * 16 + [("radix (2,3)", 3)] * 7 + [("radix (3,3)", 6), ("gamma", 5)]
    s = [("statement", None), ("zeta", 3 << 20)] + [("eq", 2)] * 26 + [("gamma", 2)] + layer * 12 + [("sum", 2)] * 15 + [("ring", 1 << 31)] + [("fold 0", 2)] * 7
    for j in 0, 1:
        s += [(f"roots {j + 1}", None), (f"points {j}", None)] + [(f"fold {j + 1}", 2)] * 4
    return s + [("points 2", None)] + [("closing sum", 2)] * 7


margin = int(sys.argv[1]) - 4 if len(sys.argv) > 1 else 0
for n in names:
    got = rounds[n]
    if n == "history":
        want = [(k, d, g) for (k, d), (_, _, g) in zip(history(), got)]
        assert len(history()) == len(got)
    else:
        want = expected(n, margin)
        assert [w[2] for w in want] == [g[2] for g in got], (n, [(i, w, g) for i, (w, g) in enumerate(zip(want, got)) if w[2] != g[2]][:3], len(want), len(got))
        assert all(d is None or d <= 2 ** (g - 4 - margin) for _, d, g in want)
    print(f"{n}: {len(got)} rounds, {sum(d is not None and k != 'closing sum' for k, d, _ in want)} with a degree, closing sums apart")
    for (k, d, g, w), run in itertools.groupby((k, d, g, r[0]) for (k, d, g), r in zip(want, got)):
        print(f"  {k:14} degree {'-' if d is None else d:>10}  grinding {g:2}  words before {w:5}  x {len(list(run))}")
    for j, x in enumerate(levels[n]):
        if n == "history":
            print(f"  level {j}: l {x[1]} n {x[2]} k {x[3]} t {x[4]} grinding at the points {x[5]}")
        else:
            print(f"  level {j}: R {x[0]} l {x[1]} n {x[2]} k {x[3]} t {x[4]} grinding at the points {x[5]}, at samples and folds {x[6]},"
                  f" samples {x[7]}, coded {int(n != 'batch' and j == 0)}, certificate {x[8]}")
    for l in lines:
        if l[:2] in (["leaf", n], ["steps", n]) or l[0] == "schedule" and n == "batch":
            print("  " + " ".join(l))

table = [l.split() for l in open(os.path.join(HERE, "../../short-proofs/folded-tower-openings/levels.tsv")) if l[0] != "#"]
same = 0
for row in table:
    if row[0] == "level":
        same += levels[row[1]][int(row[2])][:8] == row[3:11]
    elif row[0] == "leaf":
        f = next(l for l in lines if l[:2] == row[:2])
        v = dict(zip(f[2::2], f[3::2]))
        same += [v[k] for k in ("k", "n", "polynomials", "rho", "t", "gq")] == row[2:6] + row[7:9]
    else:
        x = levels["history"][int(row[1])]
        same += [x[3], x[4], x[2], x[5]] == [row[2], row[3], str(int(row[3]) << int(row[4])), row[5]]
print(f"rows of folded-tower-openings/levels.tsv that the circuit file matches: {same} of {len(table)}")
