#!/usr/bin/env python3
"""The quorum lock: the chance of a relation across messages, by Lemma 1 of proofs/quorum-lock.md.

It finds chi_m exactly, and prints Table 1, the sum over sets of hashed messages at five multipliers for all groups up
to 200, the bound of Theorem 1, and the calls from which the sum is void at three multipliers. All figures are values
of the printed bounds, with ideal multipliers and no running time.

Run: python3 code/calc/chain/quorum-lock-relations.py
"""
from itertools import product
from math import floor, lgamma, log, log2
from multiprocessing import Pool

import numpy as np

FIELD = 9 * log2(8380417)


def groups_needed(k, s, room, ms):
    """For each m, the greatest sum over j of ceil(m (h_j + e_j + 1) / s) over degrees e_j with a total up to room."""
    h, e = np.arange(room + 1)[:, None], np.arange(room + 1)[None, :]
    need = -(-ms[:, None, None] * (h + e + 1)[None] // s)
    need = np.where((e <= h)[None], need, -10**6).astype(np.int32)
    before = np.maximum(h - e, 0)
    best = np.full((len(ms), room + 1), -10**6, dtype=np.int32)
    best[:, 0] = 0
    for _ in range(k):
        best = (best[:, before] + need).max(axis=2)
    return best.max(axis=1)


def chi(k, n):
    """chi_m for each m that has a shape. For each count s of points the most corrupt parties leave the most room."""
    f = (n - 1) // 3
    out = {}
    for s in range(n - 2 * f + 1, n + 2):
        g = min(f, n + 1 - s)
        room = s - (n - f - g) - 1
        # From n + 1 - f points on the room stays f, so only the fewest points that hold m groups count.
        ms = np.arange(2, s + 1) if s <= n + 1 - f else np.array([s])
        for m, needed in zip(ms.tolist(), groups_needed(k, s, room, ms).tolist()):
            out[m] = min(out.get(m, k * m), k * m - needed)
    return out


def chi_by_listing(k, n, m, slack=0):
    """The definition, over all g, s and e. With slack the degrees may pass their bound."""
    f = (n - 1) // 3
    best = None
    for g in range(f + 1):
        for s in range(m, n - g + 2):
            room = s - (n - f - g) - 1 + slack
            for e in product(range(max(room, -1) + 1), repeat=k):
                if sum(e) <= room:
                    value = sum(m + (-m * (sum(e[:j + 1]) + e[j] + 1)) // s for j in range(k))
                    best = value if best is None else min(best, value)
    return best


def terms(k, n):
    """log2 of eps_m / m! for each m, so that the term for Q calls is at most Q^m times this."""
    f = (n - 1) // 3
    out = {}
    for m, c in chi(k, n).items():
        first = log2(m) + n * log2(m + 2) + (k + 1) * log2(f + 1) - c * FIELD
        second = 1 - (m // 2) * (k + 1 + m // 2 - m) * FIELD
        out[m] = min(first, second) - lgamma(m + 1) / log(2)
    return out


def level(t):
    """log2 of Q_0, and the m that sets it."""
    return min((-x / m, m) for m, x in t.items())


def total(t, calls):
    """log2 of the sum at 2^calls hash calls."""
    top = max(x + m * calls for m, x in t.items())
    return top + log2(sum(2 ** (x + m * calls - top) for m, x in t.items()))


def void_from(t):
    low, high = 1.0, 400.0
    while high - low > 1e-6:
        mid = (low + high) / 2
        low, high = (mid, high) if total(t, mid) < 0 else (low, mid)
    return low


def at_five(n):
    c, t = chi(5, n), terms(5, n)
    return n, level(t)[0], total(t, 192), min(x - (2 * m - 4) for m, x in c.items())


if __name__ == "__main__":
    cases = [(k, n, m) for k in (2, 3, 5) for n in range(4, 14) for m in range(2, n + 2)]
    same = sum(chi(k, n).get(m) == chi_by_listing(k, n, m) for k, n, m in cases)
    assert same == len(cases)
    print(f"chi_m by the recursion and by a list of all shapes, K = 2, 3, 5 and N = 4 to 13: equal in {same} of {len(cases)}")
    moved = sum(chi(k, n).get(m) != chi_by_listing(k, n, m, 1) for k, n, m in cases)
    assert moved
    print(f"control, one more degree in the list: another value in {moved} of {len(cases)}")

    print("Table 1: log2 Q_0, rounded down (to two places, and the m that sets it)")
    for k in (3, 4, 5):
        row = [(n, *level(terms(k, n))) for n in (10, 50, 100, 200)]
        print(f"K = {k}:", "; ".join(f"N = {n}: {floor(x)} ({x:.2f}, m = {m})" for n, x, m in row))

    with Pool(4) as pool:
        rows = pool.map(at_five, range(200, 3, -1), chunksize=1)
    n, least, _, _ = min(rows, key=lambda r: r[1])
    print(f"K = 5, N = 4 to 200: least log2 Q_0 {least:.2f} at N = {n}; least chi_m - (2m - 4) is {min(r[3] for r in rows)}")
    # Each term over Q^2 grows with Q, so the value at 2^192 calls bounds the sum over (Q / 2^192)^2 below it.
    n, _, worst, _ = max(rows, key=lambda r: r[2])
    rough = 2 * (192 - least) - log2(1 - 2 ** (192 - least))
    assert worst <= rough <= -112
    print(f"  the sum at 2^192 calls: at most 2^{worst:.1f} (N = {n}), and 2^{rough:.1f} from Q_0 alone")
    bound = log2(2 ** -FIELD + 2.0 ** -256 + 2 ** (worst - 192))
    assert bound < -206
    print(f"  Theorem 1 up to 2^192 calls: at most Q_h 2^{bound:.2f}")
    print("K = 3: the sum reaches 1 at", ", ".join(f"2^{void_from(terms(3, n)):.1f} calls at N = {n}" for n in (100, 200)))
    print("three messages on a line appear among",
          ", ".join(f"2^{(log2(6) + (k - 1) * FIELD) / 3:.1f} at K = {k}" for k in (2, 3, 4, 5)))
