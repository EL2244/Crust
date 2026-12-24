"""The format pass that the prices of proofs/glaze-joined.md read (_glaze_joined_passes.py, through the fit of _glaze_joined.py), beside runs of the crate's
own rule, and the gain in width of wider steering (ideas/test-hidden/glaze-joined.md).

Run: python3 glaze_joined_passes.py
The tables take an ideal hash and scores in full words, on keys 4 to 6. The runs on rows in code/glaze/joined/runs take SteerJ with its hash and its score,
on keys 11, 13 and 15 and on keys 4 to 6. Those in code/glaze/centred/runs/grid.txt take SteerC, on keys 1 to 3. All compute the pass of a pick from normal noise.
"""
import sys

import _centred as CE
import _glaze_joined as J
from _glaze_joined import *
from glaze_joined_prices import BUILT, both, mean_block, price, show

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name)
RUN, SAME = ({int(x[0]): list(map(float, x[6:])) for x in measured.report(name)} for name in ("rows.txt", "rows-same-keys.txt"))
ALL = ROWS + NARROWER


def best(r, quarters):
    """The hint pass of the passing attempt of least score in a block, from the pass in each quarter of the attempts."""
    each = 1 / mean_block(r.level)
    over = lambda x: ((1 - each * x) ** r.k - (1 - each) ** r.k) / (1 - (1 - each) ** r.k)
    return sum((over(j / 4) - over((j + 1) / 4)) * quarters[j] for j in range(4))


def under(table, work):
    """The value of work with another table of quarters in the fit."""
    kept, measured.QUARTERS = measured.QUARTERS, table
    J._quarters.cache_clear()
    out = work()
    measured.QUARTERS = kept
    J._quarters.cache_clear()
    return out


print("1. row | hint pass: crate, error; crate on the keys of the tables; fit | box on column 0: crate; model | format pass of the best passing attempt: crate; the joined form; with quarters by the score of SteerC")
called = lambda r: hints(r.fmt, RULE, r.dev2, r.dev0, r.k, 1 / mean_block(r.level)) * math.prod(boxes(r.fmt, r.dev1))
scored, gaps = under(measured.SCORED, lambda: {r.no: (called(r), price(r, k=r.k)) for r in ALL}), []
for r in ALL:
    x, (first, others) = RUN[r.no], boxes(r.fmt, r.dev1)
    gaps.append((x[0] - hints(r.fmt, RULE, r.dev2, r.dev0), x[0] - hints(r.fmt, OLD_RULE, r.dev2, r.dev0), best(r, x[2:6]) * x[7] / x[0] * others - called(r), x[1]))
    print("%d %s | %.4f, %.4f; %.4f; %.4f | %.4f; %.4f | %.4f; %.4f; %.4f" % (r.no, r.name, *x[:2], SAME[r.no][0], x[0] - gaps[-1][0], x[6], first, called(r) + gaps[-1][2], called(r), scored[r.no][0]))
print("the crate less the model, in points: hints %+.2f to %+.2f; format pass of the best passing attempt %+.2f to %+.2f" %
      tuple(100 * f(g[j] for g in gaps) for j in (0, 2) for f in (min, max)))
same = [SAME[r.no][0] - hints(r.fmt, RULE, r.dev2, r.dev0) for r in ALL]
print("on the keys of the tables: hints %+.2f to %+.2f" % (100 * min(same), 100 * max(same)))
check("on all 15 rows the fit meets the crate's hint pass within 0.005, and within 0.001 on the keys of the tables",
      len(gaps) == 15 and max(abs(g[0]) for g in gaps) < 0.005 and max(map(abs, same)) < 0.001)
check("control: the fit of the rule with 8 centrings and 6 moves lies over ten errors under it on each", all(g[1] > 10 * g[3] for g in gaps))
print("2. row | kB sent; received: the joined form; with quarters by the score of SteerC | change of both together")
for r in ALL:
    print("%d | %s; %s | %+.2f%%" % (r.no, show(price(r, k=r.k)), show(scored[r.no][1]), 100 * both(scored[r.no][1]) / both(price(r, k=r.k)) - 100))

print("3. Wider steering at an equal pass of the hints: row | dev2; dev0 of the baseline | its pass | gain in width of the other rows alone; of all rows")
gains = []
for r in ROWS:
    d2, d0 = BUILT[r.no][1:3]
    goal = hints(r.fmt, OLD_RULE, d2, d0)
    gains.append([100 * optimize.brentq(lambda g: hints(r.fmt, RULE, d2 * (1 + g), d0 * (1 + g * s)) - goal, 0, 0.3) for s in (0, 1)])
    print("%d %s | %d; %d | %.3f | %.1f%%; %.1f%%" % (r.no, r.name, d2, d0, goal, *gains[-1]))
print("gains: %.1f to %.1f%%; %.1f to %.1f%%" % tuple(f(g[j] for g in gains) for j in (0, 1) for f in (min, max)))

print("4. The table for 8 centrings and 6 moves less the runs of SteerC, in points, at all widths that both hold")
for fmt in (65, 87):
    real = {}
    for x in CE.report("grid.txt"):
        if x[:3] == [str(fmt), "centred", "4096"]:
            real.setdefault((int(x[4]), int(x[5])), {})[x[3]] = float(x[6])
    h, d = getattr(measured, "SECOND_%d" % fmt), getattr(measured, "CENTRED_%d" % fmt)
    mixed = lambda i, j: 1 - (15 * measured.FAILS[fmt, 8, 6][i][j] + measured.FAILS[fmt, 8, 0][i][j]) / 16e5
    off = [100 * (mixed(i, j) - sum(real[a, b].values()) / 3) for i, a in enumerate(h) for j, b in enumerate(d) if (a, b) in real]
    print("%d: %+.2f to %+.2f, mean %+.2f, on %d points" % (fmt, min(off), max(off), sum(off) / len(off), len(off)))
print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
