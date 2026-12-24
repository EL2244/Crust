"""Hash calls of the search for colliding binding factors (security/randomness.md, Limit B), with a fixed root for each set or any root that is still open.

Run: python3 randomness-binding-open-roots.py   (about two minutes)
A set of K parts is used twice, and gives the key at one root of X^256 + 1 modulo 7681 if its K - 1 factors agree there.
A call gives one value among M = 7681^(K-1) at each root. With r open roots two calls meet with chance r/M, so a search
takes sqrt(pi M / 2r) calls in the mean. Calls serve one set only, since the hash reads the commitments of the set.
The count takes the values as uniform and independent. Part 2 tests this at K = 3 on factors of weight 49 from a seeded
generator. It runs the searches alone: randomness-binding-birthday.py has the signer, on a fixed root.
Control: the same searches on a fixed root must take about eight times as many calls.
"""
import sys
from math import log2, pi, sqrt
from multiprocessing import Pool

import numpy as np

N, TAU, P, PLAYS = 256, 49, 7681, 8
g = next(x for x in range(2, P) if pow(x, 256, P) == P - 1)
POWER = np.array([pow(g, e, P) for e in range(512)])
AT = POWER[np.outer(np.arange(N), 2 * np.arange(N) + 1) % 512].astype(np.float64)  # column t holds the powers of root t


def values(rng, count, roots):
    """The pair of factors of each call, at each of the roots, as one number."""
    out = np.zeros((count, len(roots)), dtype=np.int64)
    for _ in range(2):
        places = np.argpartition(rng.random((count, N), dtype=np.float32), TAU, axis=1)[:, :TAU]
        factor = np.zeros((count, N))
        np.put_along_axis(factor, places, rng.integers(0, 2, (count, TAU)) * 2.0 - 1, axis=1)
        out = out * P + (factor @ AT[:, roots]).astype(np.int64) % P
    return out


def search(rng, roots):
    """The calls up to the first two that agree at one of the roots, and that root."""
    step, seen = int(P / sqrt(len(roots))), np.zeros((0, len(roots)), dtype=np.int64)
    while True:
        seen = np.vstack([seen, values(rng, step, roots)])
        order = np.argsort(seen, axis=0, kind="stable")
        ranked = np.take_along_axis(seen, order, axis=0)
        rows, columns = np.nonzero(ranked[1:] == ranked[:-1])
        if len(rows):
            later = order[rows + 1, columns]
            return int(later.min()) + 1, roots[columns[later.argmin()]]


def play(job):
    seed, free = job
    rng, left, calls = np.random.default_rng([seed, free]), list(range(N)), 0
    while left:
        spent, root = search(rng, left if free else left[:1])
        calls += spent
        left.remove(root)
    return calls / P


birthday = sqrt(pi / 2)
fixed, opened = N * birthday, birthday * sum(r**-0.5 for r in range(1, N + 1))
print(f"1. Calls for 256 sets, in units of 7681^((K-1)/2): fixed root {fixed:.1f}, any open root {opened:.1f};"
      f" without the constant sqrt(pi/2) of a birthday search {N} and {opened / birthday:.1f}")
print("   K | log2 of the calls at weight 49: 256 units; fixed root; any open root | one set with monomials, 512^((K-1)/2); with the constant")
for K in (3, 19, 20, 21, 29, 30):
    unit = (K - 1) / 2 * log2(P)
    print(f"   {K} | {8 + unit:.1f}; {log2(fixed) + unit:.1f}; {log2(opened) + unit:.1f} | {(K - 1) / 2 * 9:.1f}; {(K - 1) / 2 * 9 + log2(birthday):.1f}")
least = lambda factor, base: next(K for K in range(2, 99) if log2(factor) + (K - 1) / 2 * log2(base) >= 128)
print(f"   least K at 2^128 calls: {least(fixed, P)} on a fixed root, {least(opened, P)} on any open root, {least(birthday, 512)} with monomials")

with Pool(4) as pool:
    runs = pool.map(play, [(seed, free) for free in (1, 0) for seed in range(PLAYS)])
mean = lambda x: (float(np.mean(x)), float(np.std(x, ddof=1)) / sqrt(len(x)))
(free, free_error), (one, one_error) = mean(runs[:PLAYS]), mean(runs[PLAYS:])
held = abs(free - opened) < 3 * free_error and abs(one - fixed) < 3 * one_error
print(f"2. K = 3, {PLAYS} plays of 256 searches, calls over 7681: any open root {free:.1f} +- {free_error:.1f} (each play:", ", ".join(f"{x:.1f}" for x in runs[:PLAYS]) + ")")
print(f"   control, a fixed root: {one:.0f} +- {one_error:.0f}, which is {one / free:.1f} times as many")
print("ok  " if held and one > 5 * free else "FAIL", "both means lie within three errors of the counts in part 1")
sys.exit(0 if held and one > 5 * free else 1)
