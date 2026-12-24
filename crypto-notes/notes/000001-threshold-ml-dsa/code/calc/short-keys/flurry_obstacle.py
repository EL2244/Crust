"""Figures for the obstacle to straight-line proofs on Flurry's open commitments, at 17 of 25.

Families of sets, the bounds of the tests, the size of the solution and the chance that a real run passes.
Run: python3 flurry_obstacle.py      (about a minute)
"""
import itertools
import math
import random
from math import comb, log2

import numpy as np

from _ring import challenges, charge
from _rows import Q, width

N, T, B, BW = 25, 17, 164900, 12
K = N - T + 1
SY, SS = (width([1, 7, 49, 346, 1682]), width([1, 7, 49, 186])), (width([1, 7]), width([1, 3]))
ROUND = Q / 2 ** (BW + 1) + 0.5
STOCK, FORKED = 724481, 1448962
PLANT = (49 * 4089, 49 * 8191)


def most(n, k, t):
    """The largest family of k-sets of n points in which any two share t or more points (Ahlswede and Khachatrian)."""
    return max(sum(comb(t + 2 * r, i) * comb(n - t - 2 * r, k - i) for i in range(t + r, min(k, t + 2 * r) + 1))
               for r in range((n - t) // 2 + 1))


def clique(n, k, t):
    """The same number by search."""
    sets = [frozenset(s) for s in itertools.combinations(range(n), k)]
    near = [{j for j, b in enumerate(sets) if j != i and len(a & b) >= t} for i, a in enumerate(sets)]
    best = 0

    def grow(size, left):
        nonlocal best
        best = max(best, size)
        for v in sorted(left):
            if size + len(left) <= best:
                return
            left = left - {v}
            grow(size + 1, left & near[v])

    grow(1, near[0])  # all sets are alike, so the family may hold the first
    return best


def cover(n, k, a, seed, tries):
    """Greedy list of k-sets (complements of signer sets) that cover every a-set, as in security/adaptive-flurry-figures.py."""
    rnd = random.Random(seed)
    left, blocks = set(itertools.combinations(range(n), a)), []
    while left:
        best, top = None, -1
        pool = rnd.sample(sorted(left), min(tries, len(left))) if len(left) < 4000 else None
        for i in range(tries):
            b = set(pool[i % len(pool)] if pool else rnd.sample(range(n), a))
            while len(b) < k:
                cand = [x for x in range(n) if x not in b]
                rnd.shuffle(cand)
                b.add(max(cand[:6], key=lambda x: sum(tuple(sorted(c + (x,))) in left for c in itertools.combinations(sorted(b), a - 1))))
            new = sum(c in left for c in itertools.combinations(sorted(b), a))
            if new > top:
                best, top = b, new
        blocks.append(best)
        left -= set(itertools.combinations(sorted(best), a))
    return blocks


def solution(sessions, m, fail):
    """Bounds on the two parts of the solution, for tests on up to m parties that a real run fails with chance at most fail.
    A sum of Gaussians passes kappa deviations with chance at most 2 exp(-kappa^2 / 2)."""
    rest = math.sqrt(2 * math.log(2 * 2816 * sessions / (fail / 2)))
    part = math.sqrt(2 * math.log(2 * 2816 * sessions * sum(comb(T - 1, i) for i in range(1, m + 1)) / (fail / 2)))
    out = [rest * math.sqrt(m * y * y + 49 * N * s * s) + part * math.sqrt(m) * y for y, s in zip(SY, SS)]
    return rest, part, math.ceil(out[0]), math.ceil(out[1] + 2 * m * ROUND)


def answered(blocks, runs):
    """The share of runs in which each ledger covers each reserve, with up to four tries for each set."""
    rng, good = np.random.default_rng(7), 0
    signs = np.array([[x not in b for b in blocks] for x in range(N)])
    for row in signs:
        row[np.flatnonzero(row)[-1]] = False  # the test at a party's last Reveal reads all its earlier charges
    for _ in range(runs):
        e = charge(challenges(rng, len(blocks)))
        for _ in range(3):
            high = e.max(1) > 640
            if high.any():
                e[high] = charge(challenges(rng, int(high.sum())))
        good += bool(e.max() <= 640 and (signs @ e).max() <= B / K - 640)
    return good / runs


if __name__ == "__main__":
    small = ((6, 3, 2), (7, 3, 1), (7, 3, 2), (7, 4, 2), (7, 4, 3), (8, 4, 3))
    print("formula against search:", *(f"{most(*p)}={clique(*p)}" for p in small))
    print("control, the family of one fixed t-set is smaller at (7, 4, 2):", comb(5, 2), "<", most(7, 4, 2))
    for a in (2, 3, 4, N - T):
        m = most(N, K, a + 1)
        print(f"a {a}: family at most {m}, bits {log2(comb(N, T - 1) / m):.2f}")
    blocks = cover(N, N - T, 4, 1, 6)
    whole = all(any(set(c) <= b for b in blocks) for c in itertools.combinations(range(N), 4))
    print("sessions", len(blocks), "cover all 4-sets:", whole)
    for name, q, m, bound in (("one key", len(blocks), K, FORKED), ("all sets", comb(N, T), 1, STOCK)):
        rest, part, x1, x2 = solution(q, m, 0.01)
        print(f"{name}: deviations {rest:.2f} {part:.2f}; solution {x1} {x2}; with the plant {x1 + PLANT[0]} {x2 + PLANT[1]};",
              f"within {bound}:", max(x1 + PLANT[0], x2 + PLANT[1]) <= bound, "; room for a plant", (bound - x1) // 49, (bound - x2) // 49)
    print("control, 17 single nonces in place of two sums pass the larger bound:", T * solution(len(blocks), 1, 0.01)[1] * SY[0] > FORKED)
    p, miss = answered(blocks, 1000), comb(N, T) * 0.0098**4
    print(f"one key: ledgers serve all sets in {p:.3f} of runs; all sets: four peaks in a row {miss:.3f}")
    for name, m, real, e in (("one key", most(N, K, 5), p - 0.01, 16), ("all sets", 1, 1 - 0.01 - miss, 28)):
        reruns = comb(N, T - 1) * math.log(2 ** (e + 1)) * 2**e  # lambda = ln(2 / epsilon) for epsilon = 2^-e
        print(f"{name}: a real run passes {real:.2f}; epsilon 2^-{e}, reruns 2^{log2(reruns):.1f},",
              f"bits {log2(real / (m / comb(N, T - 1) + 3 * 2.0**-e)):.2f}")
