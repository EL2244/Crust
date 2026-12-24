"""Sums of open views against the salt of Freshet, bound to the block or not.

Run: python3 freshet_open_views.py

A forger adds the responses of k views and hashes target messages at the summed commitment. A call wins if its
challenge is the sum of the views' challenges. A salt that is bound to the block gives each nonce one challenge, so a
call wins with chance 1/B. An unbound salt lets the leader pick among J = f + 1. The last view of a sum to open shows
J fresh challenges, so with m views open at once a call wins with chance at most J^m / B. By counting, a sum of k
views holds J^k Z(k + 1) solutions per call, where Z(r) is the chance that r challenges sum to zero.
"""
import random
from itertools import product
from math import comb, lgamma, log, log2, pi

import numpy as np


def ball(n, tau):
    return log2(comb(n, tau)) + tau


def zero_sum(r, n, tau):
    """log2 Z(r), by a saddle point over the r fixed weights."""
    j = np.arange(r // 2 + 1)
    base = np.array([lgamma(r + 1) - lgamma(r - 2 * k + 1) - 2 * lgamma(k + 1) for k in j])

    def moments(lx):
        t = base + 2 * j * lx
        w = np.exp(t - t.max())
        return t.max() + log(w.sum()), (2 * j * w).sum() / w.sum() / r, (2 * j * (2 * j - 1) * w).sum() / w.sum() / (r * (r - 1))

    low, high = -12.0, 4.0
    for _ in range(60):
        mid = (low + high) / 2
        low, high = (mid, high) if moments(mid)[1] * n < tau else (low, mid)
    z, p, pp = moments(low)
    var, cov = p * (1 - p), pp - p * p
    det = (r - 1) * log(n * (var - cov)) + log(n * (var + (r - 1) * cov))
    return (n * z - r * tau * low - r / 2 * log(2 * pi) - det / 2 + log(2)) / log(2) - r * ball(n, tau)


def four_exact(n, tau, all_four=6):
    """log2 Z(4), exactly. A coordinate is empty, holds two entries that cancel, or holds all four."""
    total = 0
    for d in range(tau + 1):
        for a in range(tau - d + 1):
            for b in range(tau - d - a + 1):
                parts, rest, ways = (d, a, a, b, b, tau - d - a - b, tau - d - a - b), n, 1
                for x in parts:
                    ways, rest = ways * comb(rest, x), rest - x
                    if rest < 0:
                        break
                else:
                    total += ways * all_four ** d * 2 ** (sum(parts) - d)
    return log2(total) - 4 * ball(n, tau)


LEVEL, B = 192, ball(256, 49)
exact, saddle = four_exact(256, 49), zero_sum(4, 256, 49)
print("challenges: %.2f bits; log2 Z(4): %.2f exactly, %.2f by the saddle point" % (B, exact, saddle))
assert abs(exact - saddle) < 0.1
print("bound salt: %.1f bits per call, whatever the number of open views" % B)
print("unbound salt: N, J, bits with one view open, most views open at once with J^m / B under 2^-192,")
print("and the fewest views in a sum that holds a solution within 2^192 calls (odd k, fixed target)")
got = {}
for parties in (4, 10, 25, 37, 100, 128):
    j = (parties - 1) // 3 + 1
    first = next((k for k in range(3, 1025, 2) if k * log2(j) + zero_sum(k + 1, 256, 49) > -LEVEL), None)
    got[parties] = (round(B - log2(j), 1), int((B - LEVEL) / log2(j)), first)
    print("  %3d %2d  %.1f  %2d  %s" % ((parties, j) + got[parties]))
assert got[25][:2] == (222.2, 10) and got[100][:2] == (220.3, 6) and got[25][2] == 279 and got[100][2] == 153


def centred(j, n=256, tau=49):
    """The fewest views whose lists hold a solution within 2^192 calls when the target is shifted by t times the mean of
    the lists. The gain over a fixed target is the ratio of two normal densities."""
    rng, cov = np.random.default_rng(3), tau / n * np.eye(n)
    for k in range(1, 1025):
        lists = np.zeros((j, n))
        for row in lists:
            row[rng.choice(n, tau, replace=False)] = rng.choice([-1, 1], tau)
        lists -= lists.mean(0)
        cov += lists.T @ lists / j
        if k > 100:
            gain = n / 2 * log2((k + 1) * tau / n) - np.linalg.slogdet(cov)[1] / log(2) / 2
            if k * log2(j) + zero_sum(k + 1, n, tau) + gain > -LEVEL:
                return k


print("the same with the target shifted by t times the mean of the lists: N, fewest views")
near = {parties: centred((parties - 1) // 3 + 1) for parties in (25, 100)}
print("  " + "; ".join("%d, %d" % x for x in near.items()))
assert 255 < near[25] < 272 and 143 < near[100] < 153

print("bits per call of the terms on salts and locks, over 2^30 views of short-lived keys or 2^60 of a lasting key")
for name, bits in [("a hidden element of a lock, named by its digest", 9 * log2(8380417)),
                   ("48-byte salts, union over views", 383 - 30),
                   ("32-byte salts of the lasting key, union over views", 256 - 60),
                   ("32-byte salts of the lasting key, calls named by view", 256)]:
    print("  %-56s %.1f" % (name, bits))


def challenge(rng, n, tau):
    c = [0] * n
    for i in rng.sample(range(n), tau):
        c[i] = rng.choice((-1, 1))
    return c


n, tau, j, runs, rng, found = 10, 3, 8, 300, random.Random(1), 0
for _ in range(runs):
    lists = [[challenge(rng, n, tau) for _ in range(j)] for _ in range(3)]
    for triple in product(*lists):
        x = list(map(sum, zip(*triple)))
        found += max(map(abs, x)) <= 1 and sum(map(abs, x)) == tau
counted = [j ** 3 * 2 ** (ball(n, tau) + four_exact(n, tau, w)) for w in (6, 2)]
print("toy of degree 10: three lists of 8 hold %.2f sums that are challenges; the count gives %.2f, and %.2f with a"
      " false weight (control)" % (found / runs, *counted))
assert abs(found / runs / counted[0] - 1) < 0.05 < abs(found / runs / counted[1] - 1)
