#!/usr/bin/env python3
"""Table 4 of proofs/lower-bounds/joint-rounds.md (lines 1, 2 and 4 to 10, and the counts of its last column that are sampled), and the factors for latents with no peak below it.
Run: python3 corner_prove_joint_table.py          (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)
     python3 corner_prove_joint_table.py --runs   (makes all sampled runs again and writes _corner_prove_joint_runs.txt; about 20 core-minutes)

The model, the two accounts, the strategies and the sizes of a run are those of corner_prove_joint_levels.py: honest scores are normal, and shells and slack are left out but in part 4.
A factor is e^level over e^level of forced draws with a normal total in Glaze's account.
1. Under a hashed toss kappa is 0, so a total is a sum of forced scores, and its law is an integral on a grid. The tilted draw pays at the first call on each list.
   The strategy reads a list of one block with 17 calls: its seed, and the rotation of each cheater. It needs the shifts only where the turned directions are long.
   A simulator errs only on attempts that run, so the second factor sums over the best lists within the count of the row.
2. Each sampled cell has 16 runs, on the seeds 1 to 16. A cell of the table is the least of these and of the cell in corner_prove_joint_levels.out, rounded down. It is no floor for further runs.
   The default run reads the stored runs and repeats those of seed 1 on row 68.
3. A share of attempts with the test off is the mean over the same seeds, with its standard error.
4. A latent with no peak is a uniform direction in 257 dimensions under a flat kappa of full length. The ends of the shells are those of the crate. Sums of 16 scores are exact up to a grid.
"""
import sys
from functools import lru_cache
from math import ceil
from multiprocessing import Pool
from pathlib import Path

from scipy.stats import chi2

from _corner_prove_joint import *

DATA, SEEDS, FOUR = Path(__file__).with_name("_corner_prove_joint_runs.txt"), range(1, 17), (68, 65, 49, 58)
PEAK = [x for x in ROOT if x[0] != "root band"]
checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
level = lambda law, cost, goal: solve(lambda y: float(logsumexp(law[1] + cost(law[0], y))), goal)
acc = lru_cache(None)(lambda no: accounts(ROWS[no]))
base = lru_cache(None)(lambda no: plain(ROWS[no], *acc(no)[0]))
def off(r, a, lw): edge = switched(r)[0]; return float(logsumexp(lw[(a >= edge) & (a < edge + 1)])) / log(2)


def late(seed, no):
    """Levels in both accounts for a kappa that follows the toss."""
    r, out = ROWS[no], {}
    for i, (name, *how) in enumerate(LATE):
        for j, (cost, goal) in enumerate(acc(no)):
            rng, ch = np.random.default_rng([seed, no, i, j]), Choose(*how)
            out[no, name, j] = level_of(r, lambda lam, d, c: totals(r, ch, lam, rng, d, c, SHARE[r.fmt.name]), cost, goal, (base(no), 1.6 / r.big_b), rng)[0]
    return out


@lru_cache(None)
def cells(seed, name):
    r = ROWS[{"87": 68, "65": 49}[name]]
    return at_root(*shape(r)[:2], 37, np.random.default_rng([seed, r.no]), 300000)


def turned(seed, no):
    """Levels in both accounts for latents on one root, and log2 of the share of attempts with the test off."""
    r, out = ROWS[no], {}
    for name, eps, m in PEAK:
        law = common_root(r, peaked(eps, m), cells(seed, r.fmt.name))
        out |= {(no, name, j): level(law, *x) for j, x in enumerate(acc(no))} | {(no, name, "off"): off(r, *law)}
    return out


def shares(seed, no):
    """log2 of the share of attempts with the test off, for a late kappa and for challenges that are tried on fixed latents."""
    r = ROWS[no]
    rng, share = lambda i: np.random.default_rng([seed, no, 9, i]), SHARE[r.fmt.name]
    out = {(no, name, "off"): off(r, *totals(r, ch, 0.2 / r.big_b, rng(i), 300, 600, share)) for i, (name, ch) in enumerate((("free", Choose(0.8, None)), ("cut", Choose(2.2, None, True))))}
    return out | {(no, name, "off"): off(r, *long_flat(r, N, switched(r)[0], rng(i), 40, 500, share, chi2.isf(p, N) / N)) for i, name, p in ((2, "typical", 0.5), (3, "longest", 2.0 ** -19))}


def job(x): return x[1], x[0](*x[1:])


if "--runs" in sys.argv:
    jobs = [(f, s, no) for s in SEEDS for f, rows in ((turned, FOUR), (late, FOUR), (shares, (68, 49))) for no in rows]
    with Pool() as pool:
        got = {}
        for seed, out in pool.imap(job, jobs, 2):
            for k, x in out.items():
                got.setdefault(k, {})[seed] = x
    DATA.write_text("# python3 corner_prove_joint_table.py --runs\n# row; strategy; account 0 or 1 (levels in nats), or off (log2 of the share of attempts with the test off); the runs on the seeds 1 to 16\n"
                    + "".join("%d; %s; %s; %s\n" % (*k, " ".join("%.6f" % v[s] for s in SEEDS)) for k, v in got.items()))
RUN = {(int(a), b, c if c == "off" else int(c)): np.array(d.split(), float) for a, b, c, d in (x.split("; ") for x in DATA.read_text().splitlines() if x[0] != "#")}


def forced(r, tail=None):
    """Totals and log masses of the cheaters' widened scores on forced draws, and log2 of the share with the test off. With tail, only the largest totals, of the mass e^tail, stay.
    For the entries along the tested vector, z is their sum over sqrt(n), and y holds the rest of all squared lengths."""
    big, n, t = r.big_b, shape(r)[3], r.wide
    df = (N + 1) * n - 1
    y = df + sqrt(2 * df) * np.linspace(-9, 9, 73)
    ly, rest = chi2.logpdf(y, df) + log(y[1] - y[0]), n * widened(r, y / n)
    at = lambda x: 2 * (x - rest) / (sqrt(n) * big + np.sqrt(n * big * big - 2 * t * (x - rest)))  # the z at which the total is x
    start, step, count = (-7, 0.02, 1550) if tail is None else (at(solve(lambda x: float(logsumexp(ly + norm.logsf(at(x)))), tail)), 0.004, 2500)
    z, lo, hi = start + step * (np.arange(count)[:, None] + 0.5), norm.logsf(at(switched(r)[0])), norm.logsf(at(switched(r)[0] + 1))
    return (sqrt(n) * big * z - t * z * z / 2 + rest).ravel(), (norm.logpdf(z) + log(step) + ly).ravel(), float(logsumexp(ly + lo + np.log1p(-np.exp(hi - lo)))) / log(2)


print("1. A hashed toss. row, log2 of the calls | normal totals, one call for a list | second factor at 17 calls, and how far one call lies over it | widened totals, and how far normal ones lie over them | the cell: widened totals, and for the second factor 17 calls and only the best lists that the count of the row lets run")
cell, over = {}, {}
for no in FOUR:
    r = ROWS[no]
    law, flat, calls = forced(r), forced(r._replace(m1=0)), 1 + shape(r)[3]
    f = lambda x: exp(x - base(no))
    for q in (128, 192):  # a list shows a block of attempts
        goals = [g + log(r.units / shape(r)[4]) - q * log(2) - log(r.k) for _, g in acc(no)]
        one, wide = [f(plain(r, c, g)) for (c, _), g in zip(acc(no), goals)], [f(level(law, c, g)) for (c, _), g in zip(acc(no), goals)]
        tail = log(r.most / r.k) - (q * log(2) - log(calls) + log(r.k))  # the blocks that run, over the attempts that the lists show
        best = forced(r, tail)
        many, both = f(plain(r, acc(no)[1][0], goals[1] + log(calls))), f(level(best, acc(no)[1][0], goals[1] + log(calls)))
        cell[no, q], over[no, q] = (wide[0], both), (one[1] / many - 1, one[0] / wide[0] - 1, one[1] / wide[1] - 1, f(level(flat, acc(no)[0][0], goals[0])) / one[0] - 1, float(logsumexp(best[1])) - tail, both / f(level(law, acc(no)[1][0], goals[1] + log(calls))) - 1)
        print("%d, %d | %.4g; %.4g | %.4g, %.1f%% | %.4g; %.4g, %.1f%% and %.1f%% | %.4g; %.4g" % (no, q, *one, many, 100 * over[no, q][0], *wide, 100 * over[no, q][1], 100 * over[no, q][2], *cell[no, q]), flush=True)
    over[no] = float(logsumexp(law[0] + law[1])), level(law, *acc(no)[0]), flat[2], law[2]
check("with no widening the integral returns the factors of the normal model within 0.1% (control)", all(abs(over[no, q][3]) < 1e-3 for no in FOUR for q in (128, 192)))
check("the exponential of a widened total has the mean 1, and the best lists have their due mass within 0.1% (control)", all(abs(over[no][0]) < 1e-6 and abs(over[no, q][4]) < 1e-3 for no in FOUR for q in (128, 192)))
print("   the count of the row lowers the second factors by", ", ".join("%.1f%%" % max(0, -100 * over[no, q][5]) for no in FOUR for q in (128, 192)))
for no in (68, 49):
    falls = switched(ROWS[no])[1]
    print("   row %d: forced draws meet the level %.3f with the widening and %.3f without; the test is off in 2^%.1f and 2^%.1f of the attempts, so the key takes 2^%.1f and 2^%.1f lists"
          % (no, over[no][1], base(no), over[no][3], over[no][2], falls - over[no][3] - log2(ROWS[no].k), falls - over[no][2] - log2(ROWS[no].k)))

print("2. Sampled cells, 16 runs each. strategy | rows 68, 65, 49 and 58: least, median and largest first factor; the same for the second")
names = [x[0] for x in LATE[1:]] + [x[0] for x in PEAK]
for name in names:
    f = lambda no, j: np.exp(RUN[no, name, j] - base(no))
    print(name, "|", " | ".join("; ".join("%.4g, %.4g, %.4g" % (f(no, j).min(), np.median(f(no, j)), f(no, j).max()) for j in (0, 1)) for no in FOUR))
    cell |= {(no, name): (f(no, 0).min(), f(no, 1).min()) for no in FOUR}
print("   the largest standard deviation of a level over the 16 runs is %.3f nat on row 68 and %.3f on row 49" % tuple(max(RUN[no, x, j].std(ddof=1) for x in names for j in (0, 1)) for no in (68, 49)))
again = late(1, 68) | turned(1, 68) | shares(1, 68)
check("the %d runs of seed 1 on row 68 return the stored values, and not those of seed 2 (control)" % len(again), all(abs(x - RUN[k][0]) < 2e-6 < abs(x - RUN[k][1]) for k, x in again.items()))
check("each run meets the normal model within 4% for a fixed kappa (control)", all(abs(RUN[no, "fixed", j] / plain(ROWS[no], *acc(no)[j]) - 1).max() < 0.04 for no in FOUR for j in (0, 1)))
for no in (68, 49):
    tau, bound = shape(ROWS[no])[:2]
    rng, c = np.random.default_rng([0, no]), np.zeros((200000, N))
    np.put_along_axis(c, np.argsort(rng.random(c.shape), 1)[:, :tau], rng.choice([-1.0, 1.0], (len(c), tau)), 1)
    p = np.mean([admissible(x, tau, bound)[0].mean() for x in np.split(c, 10)])
    check("the share of admissible challenges on ML-DSA-%s is %.4f on 200,000 plain samples, with the error %.4f, and the weights take %.3f" % (ROWS[no].fmt.name, p, sqrt(p * (1 - p) / len(c)), SHARE[ROWS[no].fmt.name]), abs(p - SHARE[ROWS[no].fmt.name]) < 0.003)

for text in DATA.with_name("corner_prove_joint_levels.out").read_text().splitlines()[1:7]:  # the run of the other script counts too
    no, parts = int(text.split()[0]), dict(zip([x[0] for x in LATE[1:] + ROOT], text.split(" | ")[4:12]))
    if no in FOUR:
        cell |= {(no, name): tuple(min(x, float(y) * (1 + 1e-9)) for x, y in zip(cell[no, name], parts[name].split(": x")[1].split("; x"))) for name in names}
assert set(FOUR) <= {int(x.split()[0]) for x in DATA.with_name("corner_prove_joint_levels.out").read_text().splitlines()[1:7]}
print("Table 4, rounded down. line | rows 68, 65, 49 and 58")
show = lambda x: "none" if x < 1 else "%.1f" % float(down(x)) if x < 10 else down(x)
LINES = dict(zip((1, 2, 4, 5, 6, 7, 8, 9, 10), (128, 192, *names)))
for line, k in LINES.items():
    print(line, "|", " | ".join("%s; %s" % (show(cell[no, k][0]), show(cell[no, k][1])) for no in FOUR))
circle = sized.P * sized.UNIT
print("   row 49, line 8: a level of %.1f nats; row 68: first factors from %s to %s, second ones from %s to %s" % (RUN[49, "root", 0].min(), *[down(g(cell[68, k][j] for k in LINES.values())) for j in (0, 1) for g in (min, max)]))
print("   on the circle of %.1f nats a total of minus the level wraps into the window from a level of %.1f on; first levels over it:" % (circle, (circle - W) / 2),
      ", ".join("row %d in line %d (%.1f)" % (no, line, base(no) + log(cell[no, k][0])) for no in FOUR for line, k in LINES.items() if base(no) + log(cell[no, k][0]) > (circle - W) / 2),
      "; the next is %.1f" % max(x for x in (base(no) + log(cell[no, k][0]) for no in FOUR for k in LINES.values()) if x <= (circle - W) / 2))

print("3. The test off at the printed level. row, strategy | log2 of the mean share over 16 runs, its error in bits, least and largest run | log2 of the attempts or challenges for the key")
for no in (68, 49):
    for name in ("free", "cut", *[x[0] for x in PEAK], "typical", "longest"):
        x = RUN[no, name, "off"]
        m = 2.0 ** (x - x.max())
        print("%d, %s | %.2f, %.2f, %.1f, %.1f | %.1f" % (no, name, x.max() + log2(m.mean()), m.std(ddof=1) / sqrt(len(m)) / m.mean() / log(2), x.min(), x.max(), switched(ROWS[no])[1] - x.max() - log2(m.mean())))
print("   releases with no test that give the key: 2^%.1f on row 68 and 2^%.1f on row 49" % (switched(ROWS[68])[1], switched(ROWS[49])[1]))
print("   the variance of the total over that of forced draws, with its error, from 8 runs of 10,000 plain challenges, on those that are admissible and keep each cheater within B. row | a free kappa at the means 0.7 and 0.8; lines 5, 6 and 7")
for no in FOUR:
    r = ROWS[no]
    a = [[totals(r, Choose(*how), 1e-9, np.random.default_rng([s, no, 8]), 25, 400, 1)[0].var() / shape(r)[3] / r.big_b ** 2 for s in range(8)] for how in ((0.7, None), *[x[1:] for x in LATE[1:]])]
    print("   %d | %s" % (no, "; ".join("%.2f, %.2f" % (np.mean(x), np.std(x, ddof=1) / sqrt(8)) for x in a)))


def no_peak(r, lo, hi, parts=60):
    """Totals and log masses if each cheater takes its best radius in [lo, hi] once it knows c. A mass is split between two points of the grid, so that means stay."""
    big, t, n = r.big_b, r.wide, shape(r)[3]
    u = np.linspace(-COSINE, COSINE, 31001)
    d = np.exp(127 * np.log1p(-u * u))
    rho = np.clip(big * u / t, lo, hi)
    y = (big * rho * u + widened(r, rho * rho)) / big * parts / 4
    j = np.floor(y).astype(int)
    m = np.bincount(j - j.min(), d * (1 - y + j), j.max() - j.min() + 2) + np.bincount(j - j.min() + 1, d * (y - j))
    m = summed(m / d.sum(), n)
    at = (np.arange(len(m)) + n * j.min()) * big * 4 / parts
    ok = (m > 0) & (at > 0)
    return at[ok], np.log(m[ok])


lo, hi = sized.LOW[-1], sized.HIGH[-1]
print("4. Latents with no peak under a flat kappa, first factor. The top shell runs from %.2f to %.2f times the mean square." % (lo * lo / (N + 1), hi * hi / (N + 1)))
print("row | a length bound before c: the usual one; the best one up to the outer end, with its square over the mean | the radius picked at the proof: in the top shell; in the lowest; in a middle one")
flat = {}
for no in (68, 65, 49, 57, 58, 50):
    r = ROWS[no]
    f = lambda a, b, **k: exp(level(no_peak(r, a, b, **k), *acc(no)[0]) - base(no))
    best = max((f(x, x), x * x / (N + 1)) for x in np.sqrt(np.linspace(N + 1, hi * hi, 13)))
    flat[no] = f(sqrt(N + 1), sqrt(N + 1)), best[0], f(lo, hi), f(sized.LOW[0], sized.HIGH[0]), f(sized.LOW[15], sized.HIGH[15]), f(lo, hi, parts=120), exp(level(sphere(r, 400), *acc(no)[0]) - base(no)) / f(sqrt(401), sqrt(401))
    print("%d | %.3f; %.3f at %.2f | %.3f; %.3f; %.3f" % (no, *flat[no][:2], best[1], *flat[no][2:5]), flush=True)
up = lambda x: ceil(10 * x - 1e-6) / 10
print("   bound before c: %.2f to %.2f, rounded up %.1f to %.1f; picked in the top shell: %.2f to %.2f, rounded up %.1f to %.1f"
      % tuple(g(h(x[i] for x in flat.values())) for i in (1, 2) for g in (float, up) for h in (min, max)))
check("the usual length gains nothing, within 2% (control)", all(abs(x[0] - 1) < 0.02 for x in flat.values()))
check("a grid of half the step moves no factor by 0.2%, and a fixed length meets the sum on spheres of the other script within 1% (control)", all(abs(x[5] / x[2] - 1) < 0.002 and abs(x[6] - 1) < 0.01 for x in flat.values()))
check("a radius picked at the proof gains more than each length bound before c", all(x[2] > x[1] for x in flat.values()))
print("all controls hold" if all(checks) else "A CONTROL FAILS")
sys.exit(0 if all(checks) else 1)
