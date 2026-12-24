"""The chance that an honest rest on small groups is too short for the floor of specs/glaze-groups.md, section 3, in ML-DSA-87's format.

Run: python3 rime_earned_floor.py   (under a minute)
Part 1 serves proofs/rime-earned.md, section 5: what the floor adds to eps_good on each class, over all pairs of a holder and a set. Part 2 serves proofs/glaze-groups.md, Table 2.
The floor is that of specs/glaze-joined.md, section 3: (256 j (w D)^2 v // 10^9) // 2 on a part of j polynomials, in units of 1 / D^2, with v the variance of a rest in thousandths, rounded down.
A coefficient is a weighted sum of exact discrete Gaussians on the grid 2^-5 (_group_keys.py). Each figure is a Chernoff bound on the squared length, read four ways: on the sum with no
rounding, as the proof has it, on the sum rounded to 2^-10 / D, as specs/rime-earned.md holds it, and to 1 / D, as Glaze does, both with each rounding at its worst,
and on a normal value rounded to 1 / D. The first three are bounds and the last is an estimate.
E exp(-t X^2) is the mean over a normal g of the characteristic function of X at sqrt(2 t) g. Within a quarter of its period that of a copy is the normal one, up to the term that the first check prints.
Part 1 takes the factor 1.01 and the power 1 - 2^-14 that eps_good has for the programs that draw.
"""
import re
import sys
from math import ceil, comb, lcm, log, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize_scalar
from scipy.special import ndtr
from scipy.stats import chi2

from _glaze_groups import ROWS, key_of
from _group_keys import GRID

HERE, LN2, POLYS, checks, slack, over = Path(__file__).resolve().parent, log(2), (7, 8), [], [], []
CLASSES = [(t, n, h, (700, 450)) for t, n, hs in ((7, 10, (2, 3)), (13, 19, (2, 3)), (17, 25, (3, 4, 5))) for h in hs]
CLASSES += [(t, n, h, (1000, 663)) for t, n, h, _ in CLASSES if t > 7]
scale = lambda key: lcm(*range(1, key.m + 1))
thousandths = lambda key, size: int(1000 * key.variance(size))
best = lambda f: minimize_scalar(f, bounds=(1e-6, 2), method="bounded", options={"xatol": 1e-9}).fun / LN2
both = lambda a, b: log2(2.0 ** a + 2.0 ** b)


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


def copies(key, size, width):
    """Weight, variance in squared steps of the grid and number of the copies in one rest."""
    w = key.weights(size)
    return [(float(w[p]), key.steps(p[0], width / 1000), count) for p, count, _ in key.terms(size)[1]]


def floor(key, size, width, values, tenths=5):
    """The floor in units of 1 / D^2."""
    return values * (width * scale(key)) ** 2 * thousandths(key, size) // 10 ** 9 * tenths // 10


def reach(key, size, width, values, step, tenths=5):
    """The squared length under which a sum must lie if its rounding to step / D lies under the floor."""
    return (sqrt(floor(key, size, width, values, tenths)) + step * sqrt(values) / 2) ** 2 / scale(key) ** 2


def moment(s, u):
    """E exp(-u (k / s)^2) for a normal value of deviation s, rounded to the integer k."""
    k = np.arange(-ceil(14 * s), ceil(14 * s) + 1)
    return float((ndtr((k + 0.5) / s) - ndtr((k - 0.5) / s)) @ np.exp(-u * (k / s) ** 2))


def short(key, size, width, values, tenths=5):
    """log2 of the chance that this part is under the floor, in the four readings."""
    terms = copies(key, size, width)
    var = sum(c * w * w * s for w, s, c in terms) / 4 ** GRID
    # ln of the two terms by which a moment may pass the normal one, at t = u / var with u <= 2: other periods of each copy, and values of g past a quarter of a period
    edge = pi / 2 * 2 ** GRID / (max(abs(w) for w, *_ in terms) * sqrt(4 / var))
    slack.append(max(log(3 * sum(c for *_, c in terms)) - pi * pi * min(s for _, s, _ in terms), log(2 * sqrt(5)) - edge * edge / 2) + log(2 * values))
    out = []
    for step in (0, 2.0 ** -10, 1):
        x = reach(key, size, width, values, step, tenths) / var
        out.append(best(lambda u: u * x - values / 2 * log(1 + 2 * u)))
        over.append(out[-1] - chi2.logcdf(x, values) / LN2)
    s = scale(key) * sqrt(var)
    return *out, best(lambda u: u * floor(key, size, width, values, tenths) / s ** 2 + values * log(moment(s, u)))


def drawn(key, size, width, shape, rng):
    """Sampled coefficients of rests, not rounded."""
    x = np.zeros(shape)
    for w, s, c in copies(key, size, width):
        k = np.arange(-ceil(12 * sqrt(s)), ceil(12 * sqrt(s)) + 1)
        below = np.cumsum(np.exp(-k * k / (2 * s)))
        for _ in range(c):
            x += w * k[np.searchsorted(below, rng.random(shape) * below[-1])] / 2 ** GRID
    return x


print("1. T of N; h; widths | D; v; l_c | log2 for one rest, first part, second part: not rounded; to 2^-10 / D at worst; to 1 / D at worst; normal, to 1 / D | log2 of the term in eps_good, the same four ways")
terms, sums, pairs = {}, {}, {}
for t, n, h, widths in CLASSES:
    key, at = key_of(t, n, h), (t, n, h, widths)
    pairs[t, n, h] = ceil(log2((n - t + 1) * comb(n - 1, t - 1)))
    x = list(zip(*(short(key, t, w, 256 * j) for w, j in zip(widths, POLYS))))
    sums[at] = [both(*y) for y in x]
    terms[at] = [log2(1.01) + pairs[t, n, h] + (1 - 2.0 ** -14) * y for y in sums[at]]
    print("  %d of %d; %d; (%.1f, %.3g) | %d; %d; %d | %s | %s" % (t, n, h, widths[0] / 1000, widths[1] / 1000, scale(key), thousandths(key, t), pairs[t, n, h],
          "; ".join("%.1f, %.1f" % y for y in x), "; ".join("%.1f" % y for y in terms[at])))
most = lambda j, least=0: max(x[j] for k, x in terms.items() if k[0] > least)
print("  largest term: %.1f; %.1f; %.1f, or %.1f past 7 of 10; %.1f" % (most(0), most(1), most(2), most(2, 7), most(3)))
print("2. row | log2 for one rest, first part, second part: to 1 / D at worst; normal, to 1 / D")
rows = {r.no: list(zip(*(short(r.key, r.signers, w, 256 * j) for w, j in zip(r.rho, POLYS))))[2:] for r in ROWS}
for r in ROWS:
    print("  %d %s | %s" % (r.no, r.name, "; ".join("%.1f, %.1f" % y for y in rows[r.no])))
print("  largest on a part: %.1f, or %.1f past 7 of 10; %.1f" % (max(max(x[0]) for x in rows.values()), max(max(rows[r.no][0]) for r in ROWS if r.t > 7), max(max(x[1]) for x in rows.values())))

check("the grid moves no bound by more than a factor 1 + 2^%.0f" % (max(slack) / LN2), max(slack) / LN2 < -200)
check("each bound lies %.1f to %.1f bits over the exact tail of a chi-square variable at its size and reach" % (min(over), max(over)), 0 < min(over) and max(over) < 6)
stored = {tuple(map(int, x[:3])): int(x[3]) for x in re.findall(r"^(\d+) of (\d+); (\d) \|.*\| (\d+); \d+ \|", (HERE / "rime_earned_groups.out").read_text(), re.M)}
check("each term is 2^l_c times the chance for one rest, within 0.04 bit, with l_c from rime_earned_groups.out", len(stored) == 7 and all(0 < a - b - stored[k[:3]] < 0.04 for k in terms for a, b in zip(terms[k], sums[k])))
stored = {int(x[0]): (int(x[1]), int(x[2])) for x in re.findall(r"^ok +(\d+) .*; (\d+) \| (\d+); \d \|", (HERE / "glaze_groups_rows.out").read_text(), re.M)}
check("v and D are those of glaze_groups_rows.out on its %d rows" % len(stored), len(stored) == 10 and all(stored[r.no] == (thousandths(r.key, r.signers), scale(r.key)) for r in ROWS))
x = max(short(key_of(17, 25, 5), 17, 700, 1792, 9))
check("control seen to fail: a floor at 0.9 of the mean is met with a bound of only 2^%.1f" % x, x > -20)
samples, values, at = 100000, 32, (key_of(7, 10, 2), 7, 450, 32)
x = drawn(*at[:3], (samples, values), np.random.default_rng(1))
var, d, bounds = sum(c * w * w * s for w, s, c in copies(*at[:3])) / 4 ** GRID, scale(at[0]), short(*at)
plain, k = (x * x).sum(1), np.floor(d * x + 0.5)
error = lambda rate: sqrt(rate * (1 - rate) / samples)
under, exact = plain < reach(*at, 0), chi2.cdf(reach(*at, 0) / var, values)
check("on 32 values at 7 of 10 and h = 2, %d of %d sampled rests lie under the floor: %.5f +- %.5f, beside %.5f for normal values and the bound %.4f" % (under.sum(), samples, under.mean(), error(under.mean()), exact, 2.0 ** bounds[0]),
      abs(under.mean() - exact) < 4 * error(exact) and under.mean() < 2.0 ** bounds[0])
rate = (0.97 ** 2 * plain < reach(*at, 0)).mean()
check("control seen to fail: rests shorter by 3%% lie under it at the rate %.5f" % rate, rate - exact > 4 * error(exact))
low = (k * k).sum(1) < floor(*at)
check("rounded to 1 / D, %d lie under it, below the last two figures (%.4f and %.4f), and the sum of each lies within the reach" % (low.sum(), 2.0 ** bounds[2], 2.0 ** bounds[3]),
      low.mean() < 2.0 ** min(bounds[2:]) and (plain[low] < reach(*at, 1)).all())
check("control seen to fail: with no room for the rounding %d of them lie past the reach" % (plain[low] >= reach(*at, 0)).sum(), (plain[low] >= reach(*at, 0)).any())
s = d * sqrt(var)
y = np.exp(-0.5 * (k / s) ** 2)
near = lambda z: abs(y.mean() - z) < 4 * y.std() / sqrt(y.size)
check("the moment of the rounded values at u = 1/2 is %.5f +- %.5f, beside %.5f for a rounded normal value; control seen to fail: a deviation larger by 1%%" % (y.mean(), y.std() / sqrt(y.size), moment(s, 0.5)),
      near(moment(s, 0.5)) and not near(moment(1.01 * s, 0.5 * 1.01 ** 2)))
print("%d of %d checks hold" % (sum(checks), len(checks)))
sys.exit(0 if all(checks) else 1)
