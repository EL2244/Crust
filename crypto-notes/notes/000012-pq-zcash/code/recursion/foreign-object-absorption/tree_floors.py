"""Lower bounds for complete trees with data in the leaves (Lemma 3(c, d)).

A profile (r_0, ..., r_h) limits the calls at each depth.  A cover is a triple
(i, j, L): L random nodes of depth i, and m_j random descendants of depth j.
We find the profile of least sum that escapes every cover of a family, by
branch and bound.  For a fixed limit per depth the level is 128 - 0.003.  For
any verifier the attacker mixes the covers of a coarser family with the empty
set, and the level falls by the logarithm of their number.

Usage: python3 tree_floors.py [a b height]
"""

import sys
from math import lgamma, log, log2

from floors import MARGIN, budget

R_MAX = 140  # the largest r_i that is tabulated


def log_binom(n, r):
    return (lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1)) / log(2)


def log_hit(m, n, r):
    """log2 of the probability that a uniform m-subset of n contains r fixed points."""
    return log_binom(m, r) - log_binom(n, r) if r <= m else float("-inf")


def sizes(a, i, lowest, ratio):
    """A geometric grid of values L with lowest < L < a^i."""
    out, x = set(), 1.0
    while x < a**i:
        out.add(int(x))
        x = max(x * ratio, x + 1) if ratio < 1.3 else x * ratio
    return [L for L in out if L > lowest]


def family(a, h, K, ratio):
    """m_j for each depth, and the values of L for each depth i < h.  L > m_i
    gives m_j <= L a^(j-i), as Lemma 3(c) requires."""
    m = [K // a ** (h - j) for j in range(h + 1)]
    return m, [sizes(a, i, m[i], ratio) for i in range(h)]


def count_covers(a, h, K, ratio):
    """The triples (0, j, 1), the triples of the grid, and the empty set."""
    _, grid = family(a, h, K, ratio)
    return h + sum(len(grid[i]) * (h - i) for i in range(h)) + 1


def least_profile(a, h, K, level, ratio):
    m, grid = family(a, h, K, ratio)

    def least_escape(start, spent, j, n):
        r = start
        while spent + log_hit(m[j], n, min(r, n)) > -level:
            r += 1
        return r

    # Depth j alone: the triple (0, j, 1), or the empty set for j = 0.
    base = [least_escape(0, 0, j, a**j) for j in range(h + 1)]
    # need[i, j, r]: the least r_j that escapes all triples (i, j, L) when r_i = r.
    need = {}
    for i in range(h):
        for r in range(min(a**i, R_MAX) + 1):
            for j in range(i + 1, h + 1):
                least = 0
                for L in grid[i]:
                    spent = log_hit(L, a**i, r)
                    if spent > -level:
                        least = least_escape(least, spent, j, L * a ** (j - i))
                need[i, j, r] = least

    best = [float("inf"), None]

    def search(j, lower, profile):
        if sum(profile) + sum(lower[j:]) >= best[0]:
            return
        if j > h:
            best[:] = sum(profile), profile
            return
        options = []
        for r in range(lower[j], a**j + 1):
            assert r <= R_MAX
            new = lower[: j + 1] + [max(lower[x], need[j, x, r]) for x in range(j + 1, h + 1)]
            options.append((r + sum(new[j + 1 :]), r, new))
            if new == lower:  # a larger r_j lowers nothing further
                break
        for _, r, new in sorted(options, key=lambda o: o[0]):
            search(j + 1, new, profile + [r])

    search(0, base, [])
    return best


SHAPES = [(2, 512, 16), (3, 768, 10), (4, 1024, 8), (4, 512, 8), (5, 768, 7), (6, 768, 6)]

if __name__ == "__main__":
    shapes = [tuple(map(int, sys.argv[1:4]))] if len(sys.argv) > 3 else SHAPES
    for a, b, h in shapes:
        K = budget(b)
        covers = count_covers(a, h, K, 1.5)
        any_calls, any_profile = least_profile(a, h, K, 128 - MARGIN - log2(covers), 1.5)
        cap_calls, cap_profile = least_profile(a, h, K, 128 - MARGIN, 1.08)
        print(f"a = {a}, b = {b}, height {h}, K = {K}")
        print(f"  any verifier, {covers} covers: {any_calls} {any_profile}")
        print(f"  fixed limit per depth: {cap_calls} {cap_profile}", flush=True)
