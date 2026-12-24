#!/usr/bin/env python3
"""A search for key-free local tests on Shamir shares over small fields (proofs/lower-bounds/share-tests.md, section 6, last item).

Run: python3 share_search.py            checks every test of _share_search.txt from the definitions, and repeats four searches
     python3 share_search.py --search   writes _share_search.txt (about 90 core-minutes)

The model is (S2) to (S4) for one response z and one corrupt tester. The key takes k values alike. Under key a the score is a, the
mass of z before the tests is in proportion to r^-a, and the score is shared at degree d among T testers at the points 1 to T. The
error is the largest eps of (S4), the squared form, over the views of single testers, each as it follows its test and as it always
accepts. It is printed as a share of the error with no test. Ratio 1.16 makes three values span 1.34, the A / B of Table 2's first
column, and the other ratios are free choices. With noise the shared value is a + e modulo the prime, for a secret e of mass in
proportion to r^-e.
The search is local (Adam, then L-BFGS, from random starts). A stored test shows that its error can be reached, and no figure here
is a lower bound. Roots at a free ratio are sought among tests that refuse no share outright, from the ends at 1.16 and 1.5.
Medians and counts of starts are those of the stored run. Where the ends fall in two clusters, rounding can move a median from one to the other.
"""
import itertools
import math
import sys
from collections import Counter
from fractions import Fraction
from multiprocessing import Pool
from pathlib import Path

import mpmath
import numpy as np
from scipy.optimize import least_squares, minimize
from scipy.sparse import csr_matrix

DATA = Path(__file__).with_name("_share_search.txt")
SIZES = [(p, t, d) for p in (7, 11) for d in (2, 3) for t in range(d + 2, min(p, 9))]
COLUMNS, RATES = [(2, 1.16), (2, 1.5), (3, 1.16), (3, 1.5)], (1e-1, 1e-3, 1e-5)
SCAN, RATIOS, FLOORS = [(7, 6, 2), (11, 8, 2), (11, 8, 3)], (1.05, 1.1, 1.16, 1.3, 1.5, 1.8, 2.2, 2.7, 3.3, 4.0), (1e-1, 1e-2, 1e-3, 1e-5)
STARTS, POLISHED, ROOTED, NOISY = 96, 8, 24, 24  # starts of a cell; the best of them go further, and on to roots; starts with noise


def shares(p, t, d, values):
    """All sharings of each value: values x p^d x t."""
    base = np.array(list(itertools.product(range(p), repeat=d))) @ [[x ** e for x in range(1, t + 1)] for e in range(1, d + 1)]
    return (base + np.arange(values)[:, None, None]) % p


def weights(p, k, r, noise):
    """Mass of z and of each shared value under each key, with mean 1 over the keys. noise is 0 or the ratio of the noise."""
    mass = r ** -np.arange(k) / np.mean(r ** -np.arange(k))
    return np.array([m * np.roll(noise ** -np.arange(p), a) / np.sum(noise ** -np.arange(p)) for a, m in enumerate(mass)]) if noise else np.diag(mass)


def judge(w, d, k, r, noise=0, squared=True):
    """Error over the untested error, in the squared form or in total variation, and pass rate, from the definitions."""
    (t, p), mix, errors = w.shape, weights(w.shape[1], k, r, noise), []
    spread = lambda view: np.sqrt(view).var(0).sum() if squared else abs(view - np.median(view, 0)).mean(0).sum()
    u = shares(p, t, d, mix.shape[1])
    accept = w[np.arange(t), u]
    for j, follows in itertools.product(range(t), (False, True)):
        chance = np.delete(accept, [] if follows else [j], 2).prod(2)
        view = mix @ np.array([np.bincount(x[:, j], c, p) for x, c in zip(u, chance)]) / p ** d
        errors.append(spread(view) / view.mean(0).sum())
    return max(errors) / spread(mix.sum(1)), view.mean(0).sum()


class Search:
    def __init__(self, p, t, d, k, r, rate, noise=0):
        self.shape, self.d, self.k, self.r, self.rate, self.noise, self.mix = (t, p), d, k, r, rate, noise, weights(p, k, r, noise)
        u = shares(p, t, d, self.mix.shape[1])
        place = u + p * np.arange(t) + p * t * np.arange(len(u))[:, None, None]
        self.hot = csr_matrix((np.ones(u.size), place.ravel(), np.arange(0, u.size + 1, t)))  # a row for each sharing
        self.back, self.values = self.hot.T.tocsr() / p ** d, len(u)

    def loss(self, x, power=4):
        """log of a norm of the errors, plus a penalty under 1.05 times the rate, with its gradient in the log-odds x of the tests."""
        w = 1 / (1 + np.exp(-x.reshape(self.shape)))
        chance = np.exp(self.hot @ np.tile(np.log(w).ravel(), self.values))
        view = np.tensordot(self.mix, (self.back @ chance).reshape(-1, *self.shape), 1)
        root, scale = np.sqrt(view), np.array([np.ones_like(w), 1 / w])
        spread, mean = root.var(0), view.mean(0)
        mass = (mean * scale).sum(2, keepdims=True)
        error = (spread * scale).sum(2, keepdims=True) / mass
        total, short = (error ** power).sum() + 1e-300, max(0.0, math.log(1.05 * self.rate / mass[0, 0, 0]))
        pull = error ** (power - 1) / total * scale / mass
        by_mean = -(pull * error).sum(0)
        by_mean[0] -= 60 * short / mass[0, 0, 0]
        by_view = (pull.sum(0) * (1 - root.mean(0) / root) + by_mean) / self.k
        by_log = (self.back @ (chance * (self.hot @ np.tensordot(self.mix.T, by_view, 1).ravel()))).reshape(-1, *self.shape).sum(0)
        return math.log(total) / power + 30 * short ** 2, ((by_log - pull[1] * (spread - error[1] * mean)) * (1 - w)).ravel()

    def descend(self, x, steps, power):
        return minimize(self.loss, x, (power,), "L-BFGS-B", True, bounds=[(-40, 40)] * x.size,
                        options=dict(maxiter=steps, maxfun=2 * steps, maxcor=50, ftol=1e-15, gtol=1e-11)).x

    def start(self, seed):
        x = np.random.default_rng(seed).normal(-1, (1.5, 3)[seed % 2], math.prod(self.shape))
        first = second = 0
        for step in range(1, 401):
            g = self.loss(x)[1]
            first, second = 0.9 * first + 0.1 * g, 0.999 * second + 0.001 * g * g
            x = x - 0.15 * first / (1 - 0.9 ** step) / (np.sqrt(second / (1 - 0.999 ** step)) + 1e-8)
        return self.descend(x, 600, 4)

    def score(self, x):
        w = np.array([float(f"{v:.6g}") for v in 1 / (1 + np.exp(-x))]).reshape(self.shape)
        error, rate = judge(w, self.d, self.k, self.r, self.noise)
        return (error if rate >= self.rate else math.inf), w

    def balance(self, y, exact=False):
        """Two values: log of the ratio of the two views less log r at each tester and share, for y = (log of the tests, log r)."""
        size = len(y) - 1
        if exact:
            view, w = [mpmath.mpf(0)] * (2 * size), [mpmath.exp(v) for v in y[:-1]]
            for row in self.hot.indices.reshape(-1, self.shape[0]).tolist():
                chance = mpmath.fprod(w[i % size] for i in row)
                for i in row:
                    view[i] += chance
            return [mpmath.log(view[size + i] / view[i]) - y[-1] for i in range(size)]
        both = (self.back.multiply(np.exp(self.hot @ np.tile(y[:-1], 2))) @ self.hot).toarray()
        both = both[:size, :size], both[size:, size:]
        slope = both[1] / both[1].diagonal()[:, None] - both[0] / both[0].diagonal()[:, None]
        return np.log(both[1].diagonal() / both[0].diagonal()) - y[-1], np.hstack([slope, -np.ones((size, 1))])

    def root(self, x):
        """An exact test near x at a free ratio: its pass rate and y, if Gauss-Newton steps find a simple root with a ratio over 1.05."""
        try:
            with np.errstate(all="raise"):
                y = least_squares(lambda y: self.balance(y)[0], np.append(-np.log1p(np.exp(-x)), math.log(self.r)), lambda y: self.balance(y)[1],
                                  xtol=1e-15, ftol=1e-15, gtol=1e-15, max_nfev=200).x
                y[:-1] -= np.repeat(y[:-1].reshape(self.shape).max(1), self.shape[1])
                gap, slope = self.balance(y)
        except (FloatingPointError, ValueError):
            return 0, None
        simple = np.linalg.svd(slope, compute_uv=False)[-self.shape[0]] > 1e-4
        found = abs(gap).max() < 1e-12 and simple and y[-1] > math.log(1.05)
        return (judge(np.exp(y[:-1]).reshape(self.shape), self.d, 2, math.exp(y[-1]))[1], y) if found else (0, None)


def plain(cell):
    """Least and median error of the starts, the starts within 1% of the least, the best test, and for two values the roots found."""
    s = Search(*cell)
    ends = sorted((s.start(seed) for seed in range(STARTS)), key=lambda x: s.score(x)[0])
    ends[:POLISHED] = [min(x, s.descend(x, 4000, 8), key=lambda x: s.score(x)[0]) for x in ends[:POLISHED]]
    scores = sorted(map(s.score, ends), key=lambda z: z[0])
    roots = [z for z in map(s.root, ends[:ROOTED] if s.k == 2 else []) if z[0] >= RATES[-1]]
    return scores[0][0], scores[STARTS // 2][0], sum(e <= 1.01 * scores[0][0] for e, _ in scores), scores[0][1], roots


def shut(sets, d, k):
    """Whether no T - 1 tests accept together on a shared value under k - 1, where the keys differ."""
    inside = sets[np.arange(len(sets)), shares(sets.shape[1], len(sets), d, k - 1)]
    return (inside.sum(2) < len(sets) - 1).all()


def noisy(size):
    """Three values at ratio 1.5 with noise: the starts at each floor on the rate that end at an exact test, and the best sets of accepted shares."""
    found = []
    for rate, seed in itertools.product(FLOORS, range(NOISY)):
        s = Search(*size, 3, 1.5, rate, 1.5)
        w = 1 / (1 + np.exp(-s.start(seed).reshape(s.shape)))
        exact = [sets for cut in (1e-8, 1e-6, 1e-4) if shut(sets := w > cut * w.max(1, keepdims=True), s.d, 3)]
        if exact and (soft := judge(w, s.d, 3, 1.5, 1.5))[0] < 1e-12 and soft[1] >= rate:
            found.append((judge(1.0 * exact[0], s.d, 3, 1.5, 1.5)[1], rate, exact[0]))
    return [sum(z[1] == rate for z in found) for rate in FLOORS], max(found, key=lambda z: z[0])[2]


def refine(s, y):
    """The largest gap after four steps from y in 60 digits, and the gap at which steps stall if log r is moved by 0.001 and held."""
    inverse, exact = mpmath.matrix(np.linalg.pinv(s.balance(y)[1], 1e-7).tolist()), mpmath.matrix(y.tolist())
    for _ in range(4):
        exact -= inverse * mpmath.matrix(s.balance(list(exact), True))
    moved = y + np.eye(len(y))[-1] * 1e-3
    for _ in range(20):
        gap, slope = s.balance(moved)
        moved[:-1] -= np.linalg.pinv(slope[:, :-1], 1e-7) @ gap
    return max(map(abs, s.balance(list(exact), True))), mpmath.exp(exact[len(y) - 1]), abs(s.balance(moved)[0]).max()


def closed(powers, keys):
    """Whether tests W = 2^(-e / 14) over 7 elements at T = 6, d = 2 give one view under keys of mass 2^(keys[a] / 14), in exact
    sums of powers of 2^(1/14). A tester that follows its test only multiplies its view by W."""
    views = [Counter() for _ in keys]
    for view, lift, sharings in zip(views, keys, shares(7, 6, 2, len(keys)).tolist()):
        for u, j in itertools.product(sharings, range(6)):
            others = [powers[i].get(u[i]) for i in range(6) if i != j]
            if None not in others:
                view[j, u[j], (lift - sum(others)) % 14] += Fraction(2) ** ((lift - sum(others)) // 14)
    return all(view == views[0] for view in views)


CELLS = [(*size, k, r, rate) for size in SIZES + [(7, 6, 1), (11, 8, 1)] for k, r in COLUMNS for rate in RATES]
CELLS += [(*size, 3, r, RATES[-1]) for size in SCAN for r in RATIOS if (3, r) not in COLUMNS]
REPEAT = [(7, 4, 2, 2, 1.5, 1e-3), (7, 5, 3, 2, 1.5, 1e-5), (11, 4, 2, 3, 1.5, 1e-3)]
if "--search" in sys.argv:
    with Pool() as pool, DATA.open("w") as out:
        print("# python3 share_search.py --search", file=out)
        roots = {}
        for cell, (_, median, near, w, found) in zip(CELLS, pool.imap(plain, CELLS)):
            print("plain", *cell, f"{median:.3g}", near, *(f"{v:.6g}" for v in w.ravel()), file=out, flush=True)
            roots.setdefault(cell[:3], []).extend(found)
        for size, found in roots.items():
            if found:
                print("root", *size, len(found), len({round(z[1][-1], 6) for z in found}), *map(repr, max(found, key=lambda z: z[0])[1].tolist()), file=out)
        for size, (count, sets) in zip(SIZES, pool.imap(noisy, SIZES)):
            print("noise", *size, *count, *("".join("01"[int(v)] for v in row) for row in sets), file=out, flush=True)
    sys.exit()

mpmath.mp.dps = 60
up = lambda x: f"{math.ceil(x / (unit := 10 ** (math.floor(math.log10(x)) - 1)) - 1e-9) * unit:.2g}"
rows = [line.split() for line in DATA.read_text().splitlines()[1:]]
least, checks = {}, []
for row in (r for r in rows if r[0] == "plain"):
    (p, t, d, k), (r, rate) = map(int, row[1:5]), map(float, row[5:7])
    w = np.array(row[9:], float).reshape(t, p)
    error, passes = judge(w, d, k, r)
    checks.append(passes >= rate)
    least[p, t, d, k, r, rate] = error, passes, float(row[7]), int(row[8]), judge(w, d, k, r, squared=False)[0]
checks.append(list(least) == CELLS)
best = lambda size, column, rate: min((least[(*size, *column, x)] for x in RATES if x >= rate), key=lambda z: z[0])
print(f"least error found over the untested error, rounded up, at pass rates from 0.1, 0.001 and 0.00001 on; {STARTS} starts at each; 1 needs no test")
print("prime, T, d | " + " | ".join(f"{k} values, r = {r}".ljust(23) for k, r in COLUMNS).rstrip())
for size in SIZES + [(7, 6, 1), (11, 8, 1)]:
    print("{:5},{:2},{:2} | ".format(*size) + " | ".join(" ".join(up(min(1, best(size, c, x)[0])).ljust(7) for x in RATES) for c in COLUMNS).rstrip()
          + (" (control, d = f)" if size[2] == 1 else ""))
for column in COLUMNS:
    size = min(SIZES, key=lambda size: best(size, column, RATES[-1])[0])
    error, passes, median, near, variation = best(size, column, RATES[-1])
    print(f"{column[0]} values, r = {column[1]}: least {up(error)} at {size} ({up(variation)} in total variation), pass rate {passes:.1e};",
          f"median of the starts {median}, {near} within 1% of the least")
checks.append(min(v[0] for cell, v in least.items() if cell[2] == 1) > 0.9)

print("three values at pass rates from 0.00001 on, at r =", *RATIOS)
for size in SCAN:
    print("  {}, {}, {}:".format(*size), *(up(min(1, best(size, (3, r), RATES[-1])[0] if (3, r) in COLUMNS else least[(*size, 3, r, RATES[-1])][0])) for r in RATIOS))

sets = ((0, 3, 4, 5), (0, 1, 2, 4), (0, 2, 5, 6), (1, 4, 5, 6), (1, 4, 5, 6), (0, 2, 5, 6))
two = [dict(zip(s, e)) for s, e in zip(sets, ((0, 2, 0, 0), (3, 1, 0, 0), (0, 0, 2, 1), (0, 3, 0, 0), (0, 2, 0, 0), (0, 0, 3, 1)))]
three = [dict(zip(s, e)) for s, e in zip(sets, ((0, 2, 2, 2), (4, 2, 2, 0), (0, 0, 4, 2), (0, 2, 0, 2), (0, 2, 0, 0), (0, 0, 4, 0)))]
table = lambda powers: np.array([[2 ** (-e[u] / 14) if u in e else 0 for u in range(7)] for e in powers])
verdicts = closed(two, (12, 0)), closed(three, (12, 0, 0)), closed(two, (11, 0)), closed(two, (12, 0, 0))
print(f"a closed form at 7, 6, 2 on four shares a tester: exact for two values at r = 2^(6/7) = {2 ** (6 / 7):.3f}: {verdicts[0]}, pass rate {judge(table(two), 2, 2, 2 ** (6 / 7))[1]:.3f};",
      f"control, r = 2^(11/14): {verdicts[2]}")
print(f"  other weights on these shares, exact for three values of masses 2^(6/7), 1, 1: {verdicts[1]}; control, the first weights: {verdicts[3]};",
      "at r = 1.5 their error is {:.2f} and their pass rate {:.3f}".format(*judge(table(three), 2, 3, 1.5)))
checks.append(verdicts == (True, True, False, False))

print(f"two values at a free ratio: roots and ratios in {6 * ROOTED} tries, none at other sizes; the root of best pass rate; its gap in 60 digits; control, log r moved by 0.001")
for row in (r for r in rows if r[0] == "root"):
    (p, t, d), y = map(int, row[1:4]), np.array(row[6:], float)
    gap, ratio, stalled = refine(Search(p, t, d, 2, 1.5, 1), y)
    error, passes = judge(np.exp(y[:-1]).reshape(t, p), d, 2, float(ratio))
    print(f"  {p}, {t}, {d}: {row[4]}, {row[5]}; r = {mpmath.nstr(ratio, 12)}, pass rate {passes:.1e}; {'under' if gap < 1e-40 else 'over'} 1e-40; stalls {'over' if stalled > 1e-7 else 'under'} 1e-7")
    checks.append(gap < 1e-40 and error < 1e-20 and stalled > 1e-7)

print(f"three values, r = 1.5, with noise: exact ends of {NOISY} starts at floors 0.1, 0.01, 0.001, 0.00001 on the rate; pass rate of the best sets and of one share each;",
      "control, noise of ratio 1.3")
counts = {}
for row in (r for r in rows if r[0] == "noise"):
    (p, t, d, *count), sets = map(int, row[1:8]), np.array([[c == "1" for c in x] for x in row[8:]])
    (error, passes), other = judge(1.0 * sets, d, 3, 1.5, 1.5), judge(1.0 * sets, d, 3, 1.5, 1.3)[0]
    print(f"  {p}, {t}, {d}: {', '.join(map(str, count))}; {passes:.1e}, {weights(p, 3, 1.5, 1.5).mean(0)[2] / p ** d:.1e}; error {other:.2f}")
    checks.append(shut(sets, d, 3) and error < 1e-25 and other > 0.1)
    counts[p, t, d] = count
print(f"  all sizes, of {NOISY * len(SIZES)} starts at each floor:", ", ".join(map(str, np.sum(list(counts.values()), 0))))

with Pool() as pool:
    again, noise = pool.map_async(plain, REPEAT), pool.apply(noisy, ((7, 5, 3),))
    for cell, found in zip(REPEAT, again.get()):
        checks.append(abs(found[0] / least[cell][0] - 1) < 0.02)
        print(f"repeated at {cell}: least error within 2% of the stored one: {checks[-1]}")
    checks.append(sum(abs(found[1] / least[cell][2] - 1) < 0.05 for cell, found in zip(REPEAT, again.get())) >= 2)
    print(f"medians within 5% of the stored ones in two of these cells or all: {checks[-1]}")
checks.append(noise[0] == counts[7, 5, 3])
print(f"repeated with noise at (7, 5, 3): the stored counts: {checks[-1]}")
print("checks:", "all hold" if all(checks) else f"FAILED {[i for i, c in enumerate(checks) if not c]}")
sys.exit(0 if all(checks) else 1)
