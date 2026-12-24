"""Coverings found by search: n blocks of k among v points that cover each set of t points, beside Schoenheim's lower bound.

The values are upper bounds. Run: python3 two_halves_groups_cover.py
"""
from itertools import combinations
from math import ceil

import numpy as np
from numba import njit


@njit(cache=False)
def anneal(sets, v, k, n, steps, seed):
    np.random.seed(seed)
    blocks = np.zeros(n, np.int64)
    for b in range(n):
        for p in np.random.permutation(v)[:k]:
            blocks[b] |= 1 << p
    count = np.zeros(len(sets), np.int32)
    for b in range(n):
        for i in range(len(sets)):
            count[i] += (sets[i] & blocks[b]) == sets[i]
    open_ = (count == 0).sum()
    for step in range(steps):
        if open_ == 0:
            break
        i = np.random.randint(len(sets))
        while count[i] > 0:
            i = (i + 1) % len(sets)
        b = np.random.randint(n)
        miss = sets[i] & ~blocks[b]
        add = np.random.randint(v)
        while not miss >> add & 1:
            add = (add + 1) % v
        drop = np.random.randint(v)
        while not (blocks[b] & ~sets[i]) >> drop & 1:
            drop = (drop + 1) % v
        new = blocks[b] ^ (1 << add) ^ (1 << drop)
        delta = 0
        for j in range(len(sets)):
            was, now = (sets[j] & blocks[b]) == sets[j], (sets[j] & new) == sets[j]
            if was and not now and count[j] == 1:
                delta += 1
            if now and not was and count[j] == 0:
                delta -= 1
        if delta <= 0 or np.random.random() < np.exp(-delta / (0.2 + 0.8 * (1 - step / steps))):
            for j in range(len(sets)):
                count[j] += int((sets[j] & new) == sets[j]) - int((sets[j] & blocks[b]) == sets[j])
            blocks[b] = new
            open_ += delta
    return open_, blocks


def schoenheim(v, k, t): return 1 if t == 0 else ceil(v * schoenheim(v - 1, k - 1, t - 1) / k)


def found(v, k, t, steps=60000, tries=3):
    sets = np.array([sum(1 << p for p in c) for c in combinations(range(v), t)], np.int64)
    lo, hi, best = schoenheim(v, k, t) - 1, None, None
    n = lo + 1
    while hi is None or hi - lo > 1:
        ok = next((bl for left, bl in (anneal(sets, v, k, n, steps, s) for s in range(tries)) if left == 0), None)
        if ok is not None:
            assert all(any(s & b == s for b in ok) for s in sets) and all(bin(b).count("1") == k for b in ok)
            hi, best = n, ok
        else:
            lo = n
        n = ceil(n * 1.4) if hi is None else (lo + hi) // 2
    return hi, best


def blown(v0, k0, t, parties):
    """Spread the parties over the points of a small covering as evenly as possible: blocks and the largest block."""
    n, blocks = found(v0, k0, t)
    base, extra = divmod(parties, v0)
    size = min(max(base * k0 + sum(b >> p & 1 for p in more) for b in blocks) for more in combinations(range(v0), extra))
    return n, size


if __name__ == "__main__":
    print("control: C(7,3,2), C(8,4,3), C(8,5,3), C(10,6,4) =", [found(*x)[0] for x in ((7, 3, 2), (8, 4, 3), (8, 5, 3), (10, 6, 4))], "(7, 14, 8, 20)")
    print("control: six blocks do not cover the pairs of seven points:", anneal(np.array([sum(1 << p for p in c) for c in combinations(range(7), 2)]), 7, 3, 6, 20000, 1)[0] > 0)
    print("T of N, f', largest block T - f' - 1, lower bound, small covering (v, k), blocks, its largest block")
    for t, parties, f, bases in ((17, 25, 1, [(2, 1)]), (17, 25, 2, [(9, 5)]), (17, 25, 3, [(8, 4)]), (17, 25, 4, [(13, 6)]),
                                 (67, 100, 1, [(2, 1)]), (67, 100, 2, [(5, 3)]), (67, 100, 3, [(8, 5), (10, 6)]), (67, 100, 4, [(10, 6), (13, 8)]),
                                 (67, 100, 5, [(10, 6)])):
        for v0, k0 in bases:
            n, size = blown(v0, k0, f, parties)
            print(t, parties, f, t - f - 1, schoenheim(parties, t - f - 1, f), (v0, k0), n, size, "fits" if size <= t - f - 1 else "too large")
