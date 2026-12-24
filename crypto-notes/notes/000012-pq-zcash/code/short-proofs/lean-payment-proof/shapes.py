#!/usr/bin/env python3
"""Shapes of the opening: round errors by Theorem 1G and Lemma 6 of the projected-quotient test, and bytes.

A shape is (k1, k2, q, l): rows of k1*k2/8 field elements, q opened columns out of 2^16, l short samples.
"""

import os
import sys
from functools import lru_cache
from math import ceil, comb, gcd, log2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "projected-quotient-testing"))
from bounds import Law, Sh, eps1, prep

N = 2**16  # columns, which are all of F
L_FULL = 2**128 - 2**64  # elements of L of degree 8 over F
GRIND_PROJECTION, GRIND_POINTS = 12, 20
NONCES = 2 + 2 + 3 + 4  # bytes: samples, fold, projection, points
MASK_ROWS = 5


def points_error(A, q):
    """log2 of the probability that q uniform points are distinct and lie in a set of A - 1."""
    return sum(log2((A - 1 - i) / N) for i in range(q))


@lru_cache(None)
def threshold(q, bits):
    """The largest A at which the points have error 2^-bits after grinding."""
    A = q + 1
    while points_error(A + 1, q) - GRIND_POINTS <= -bits:
        A += 1
    return A


@lru_cache(None)
def test_setup(k, q, bits):
    A = threshold(q, bits)
    if A < k + 20:
        return None
    sh = Sh(N, k, 16, 2, A)
    options = prep(sh, bits - GRIND_PROJECTION, 7, 8)
    return (sh, options) if options else None


@lru_cache(None)
def sample_error(k, q, l, exponents, bits):
    """(log2 error of the samples, cutoff r), for packed samples from one set."""
    sh, options = test_setup(k, q, bits)
    best = eps1(sh, Law("iid", 16, 8, l, log2(L_FULL), exponents, True), options, False)
    return best[0], best[1] - 1


@lru_cache(None)
def least_samples(k, q, exponents, bits):
    if test_setup(k, q, bits) is None:
        return None
    lo, hi = 1, 200
    if sample_error(k, q, hi, exponents, bits)[0] > -bits:
        return None
    while lo < hi:
        mid = (lo + hi) // 2
        if sample_error(k, q, mid, exponents, bits)[0] <= -bits:
            hi = mid
        else:
            lo = mid + 1
    return lo


def fold_error(k1, k2, q):
    return log2((2 * k1 - 2 + q // k2 + 1 + 7) / L_FULL)


def cover_bound(k0, l):
    """log2 of the bound in Lemma 1(a) of unmerged-ledger-hiding, or None if (G0) never fails."""
    d = 8 * l - k0 - 1
    return 16 * (2 * d - 1) + 1 + l * (log2(d) - 128) if d > 0 else None


def full_rank(k1, k2, q):
    """Lemma 2(c), or (c) with (d), of unmerged-ledger-hiding."""
    return k2 >= 4 and gcd(k2, 2**16 - 1) == 1 and (k1 + k2 - 13 >= q - 1 or (k2 <= q + 1 and k1 + k2 - 12 >= q - 1))


@lru_cache(None)
def mean_siblings(q):
    unopened = lambda leaves: comb(N - leaves, q) / comb(N, q)
    return sum((N >> h) * (unopened(2**h) - unopened(2 ** (h + 1))) for h in range(N.bit_length() - 1))


def set_columns(n):
    """Use a code of length n in place of 2^16."""
    global N
    N = n
    for f in (threshold, test_setup, sample_error, least_samples, mean_siblings):
        f.cache_clear()


def opening_bytes(k1, k2, q, l, rows, hash_first):
    d = k1 * k2 + q
    return {
        "paths": 32 * mean_siblings(q),
        "columns": q * (2 * rows + 2),
        "pin": 16 * l,
        "fold": 2 * (2 * k1 - 1 + q // k2 + 1 - (0 if hash_first else 8)),
        "residue": 16 * (k2 - 1),
        "response": 4 * (d - (0 if hash_first else q)),
        "nonces": NONCES,
    }


def best_shape(elements, messages, hash_first, bits=127, least_rows=0):
    """The shortest shape for an array of 'elements' entries and a front of 'messages' elements."""
    best = None
    for q in range(12, 21 if N == 2**16 else 30):
        for k1 in range(16, 73, 8):
            for k2 in range(4, 40):
                if not full_rank(k1, k2, q):
                    continue
                rows = max(least_rows, ceil(elements / (k1 * k2 // 8))) + MASK_ROWS
                size = sum(opening_bytes(k1, k2, q, 0, rows, hash_first).values()) + 16 * messages
                if best and size + 16 * 10 >= best[0]:
                    continue
                l = least_samples(k1 * k2 + q + 1, q, ceil(rows / 8), bits)
                if l is None or l > 126:
                    continue
                cover = cover_bound(k1 * k2, l)
                if cover is not None and cover > -251:
                    continue
                if not best or size + 16 * l < best[0]:
                    best = (size + 16 * l, k1, k2, q, l, rows)
    return best


def describe(k1, k2, q, l, rows, bits=127):
    k = k1 * k2 + q + 1
    samples, r = sample_error(k, q, l, ceil(rows / 8), bits)
    fold = fold_error(k1, k2, q)
    cover = cover_bound(k1 * k2, l)
    return (
        f"k1={k1} k2={k2} q={q} l={l} rows={rows} k={k} A={threshold(q, bits)} r={r}: samples 2^{samples:.1f},"
        f" fold 2^{fold:.1f} (grind {max(0, ceil(bits + fold))}), projection 2^-{bits - GRIND_PROJECTION}"
        f" (grind {GRIND_PROJECTION}), points 2^{points_error(threshold(q, bits), q):.2f} (grind {GRIND_POINTS}),"
        f" (G0) " + (f"2^{cover:.0f}" if cover is not None else "never fails")
    )


if __name__ == "__main__":
    elements, messages, hash_first = (int(a) for a in sys.argv[1:4])
    size, *shape = best_shape(elements, messages, hash_first)
    print(round(size), describe(*shape))
