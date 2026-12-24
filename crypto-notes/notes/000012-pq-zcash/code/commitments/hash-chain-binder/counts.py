"""Counts for notes/commitments/hash-chain-binder.md."""

import random
from itertools import count
from math import comb, log2, sqrt
from statistics import median

import numpy as np

from binder import SETS


def compositions(total, parts, bound):
    """Ways to write total as an ordered sum of parts integers in [0, bound)."""
    return sum(
        (-1) ** j * comb(parts, j) * comb(total - j * bound + parts - 1, parts - 1) for j in range(total // bound + 1)
    )


def valid_digests(k, v, w, N):
    if k == 0:
        return compositions(N - v, v, w)
    zeros = 256 - (v - 1) * (k + 1)  # the v - 1 Rice codewords fill 256 bits
    left = N - v - (zeros << k)  # shared by the remainders and the first digit
    return compositions(zeros, v - 1, w >> k) * sum(compositions(left - a, v - 1, 1 << k) for a in range(w))


def random_composition(total, parts, bound):
    while True:
        ones = sorted(random.sample(range(total + parts - 1), parts - 1))
        runs = np.diff([-1] + ones + [total + parts - 1]) - 1
        if runs.max() < bound:
            return runs


def random_digits(k, v, w, N):
    """The digits of a uniform valid digest."""
    if k == 0:
        return random_composition(N - v, v, w)
    high = random_composition(256 - (v - 1) * (k + 1), v - 1, w >> k) << k
    while True:
        rest = high + np.frombuffer(random.randbytes(v - 1), np.uint8) % (1 << k)
        first = N - v - rest.sum()
        if 0 <= first < w:
            return np.append(first, rest)


def reuse_bits(n, k, v, w, N):
    """-log2 p_n for n random valid digests."""
    ways = np.ones(1)
    for top in np.max([random_digits(k, v, w, N) for _ in range(n)], axis=0):
        ways = np.convolve(ways, np.ones(top + 1))[: N - v + 1]
    return 256 - log2(ways[N - v] - n)


def collision_bits(factor):
    """log2 T at which factor * Col reaches 1/2, for Col = T^2 2^-257 and for Col = (8/3) T^3 2^-256."""
    return (256 - log2(factor)) / 2, (255 - log2(factor * 8 / 3)) / 3


def least(size, bits, start=1):
    return next(N for N in count(start) if size(N) >= 2.0**bits)


def tree_calls(v, levels, bits):
    """Least N, and the number of chains, when the accumulator takes the roots of
    binary trees over the chains and an opening may give any tree node directly."""

    def times(p, q):  # entry [i, u] counts shapes with i values, u of them on chains
        out = np.zeros_like(p)
        for i, u in zip(*np.nonzero(q)):
            out[i:, u:] += q[i, u] * p[: v + 1 - i, : v + 1 - u]
        return out

    tree = np.zeros((v + 1, v + 1))
    tree[1, 1] = 1
    for _ in range(levels):
        tree = times(tree, tree)
        tree[1, 0] += 1
    # Trees and closes take v calls together. The other s are steps on u chains.
    steps = np.array([[float(comb(s + u - 1, s)) if u else float(s == 0) for u in range(v + 1)] for s in range(200)])
    forest, found = tree, []
    for trees in range(1, (8 * v >> levels) + 1):
        enough = np.nonzero(steps @ forest[v] >= 2.0**bits)[0]
        if len(enough):
            found.append((v + int(enough[0]), trees << levels))
        forest = times(forest, tree)
    return min(found)


print(f"Col: quantum bound 2^{log2(8 / 3) + 3 * 64 - 256:.2f} at T = 2^64;", end=" ")
print("%.1f bits classical, %.1f quantum" % collision_bits(1))

random.seed(1)
for s in SETS:
    k, v, w, N = s
    g = 256 - log2(valid_digests(*s))
    print(f"set {k}: v = {v}, w = {w}, N = {N}")
    print(f"  search: mean {2 ** g:.0f} calls (g = {g:.2f})," f" fails with 2^{2 ** 17 * log2(1 - 2 ** -g):.1f}")
    delta = 2**64 / N * (N * w) ** 2 / 2**256  # U <= Q / N
    hide = delta + 2 * 2**64 * (2 + sqrt(v * w) + sqrt((N - v) * w)) / 2**128
    one = 4 * (2**64 + v) ** 2 * (1 + sqrt(v * w)) ** 2 / 2**256
    print(f"  quantum bounds at Q = 2^64: Lemma 3 2^{log2(hide):.2f}," f" second term of Lemma 4 2^{log2(one):.2f}")
    rho = 2**30  # keys under one label
    shared = rho * delta + sqrt(rho) * (hide - delta), rho * one + 2**64 / N * rho / 2**256
    print("  the same with 2^30 keys under one label: 2^%.2f, 2^%.2f" % tuple(map(log2, shared)))
    for keys in (1, 2**30):
        print(
            f"  bits left by (1 + Uvw) Col, U = 2^{log2(keys):.0f}:",
            "%.1f classical, %.1f quantum" % collision_bits(1 + keys * v * w),
        )
    frontiers = lambda n: comb(n + v - 1, v)
    print(
        "  Proposition 5: N >=",
        least(lambda n: 2**g * 1.2 * sqrt(frontiers(n)), 128),
        "for an attack cost of 2^128,",
        least(frontiers, 256 - g),
        "for 2^(256-g) frontiers",
    )
    print(
        "  median -log2 p_n, n = 2, 3, 4, 8:",
        *(f"{median(reuse_bits(n, *s) for _ in range(500)):.1f}" for n in (2, 3, 4, 8)),
    )

print("trees, with as many frontiers as set 0 has valid digests")
for levels in (0, 1, 2, 4, 6):
    print(
        "  v = 110, trees of height %d: N = %d on %d chains"
        % (levels, *tree_calls(110, levels, log2(valid_digests(*SETS[0]))))
    )
