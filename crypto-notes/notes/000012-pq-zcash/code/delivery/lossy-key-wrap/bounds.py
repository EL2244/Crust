"""Evaluate the bounds of Lemmas R, S and D of the lossy key wrap."""

from fractions import Fraction
from functools import lru_cache
from math import comb, log, log2

import numpy as np

q = 8380417


@lru_cache(None)
def box_side(n, s):
    """The largest B + 1 with n B^2 < q^(2s/n), settled in integers."""
    B = int(q ** (s / n) / n**0.5) + 1
    while (n * B * B) ** n >= q ** (2 * s):
        B -= 1
    return B + 1


@lru_cache(None)
def log_P(n, s, W):
    """log2 of the best of the three bounds on P_n(s), for a box of side W."""
    if s == 0:
        return 0.0
    best = min(-s * log2(W), n * log2(-(-W // box_side(n, s)) / W))
    if n > 1:
        h = n // 2
        best = min(best, max(log_P(h, t, W) + log_P(h, s - t, W) for t in range(max(0, s - h), s // 2 + 1)))
    return best


def log_rho(s, W):
    """log2 of the box bound on rho_Z, for |Z| = s and cells of width W."""
    return s * log2(q) + 256 * log2(1 + (W - q % W) / q) + log_P(256, s, W)


@lru_cache(None)
def log_fourier(W):
    """log2(rho_Z - 1) for |Z| = 1. The product depends only on the coset of b
    modulo the 512th roots of unity; 10 generates the units modulo q."""
    cosets = (q - 1) // 512
    zeta = pow(10, cosets, q)
    b = np.array([pow(10, i, q) for i in range(cosets)], dtype=np.int64)
    total = np.zeros(cosets)
    for _ in range(256):

        def cell(w):
            return (np.sin(np.pi * (b * w % q) / q) / np.sin(np.pi * b / q)) ** 2 / w

        total += np.log2((q // W * cell(W) + cell(q % W)) / q)
        b = b * zeta % q
    return 9 + np.logaddexp2.reduce(total)


def lemma_R(columns, Wr, Wu, Wv):
    terms = {
        s: log2(comb(256, s)) + 8 * log_P(256, s, Wr) + 7 * log_rho(s, Wu) + columns * log_rho(s, Wv)
        for s in range(1, 257)
    }
    by_boxes = terms[1]
    f = max(log_fourier(Wu), log_fourier(Wv))
    # (1 + x)^j - 1 <= 2jx when jx <= 1.
    terms[1] = 8 + 8 * log_P(256, 1, Wr) + log2(2 * (7 + columns)) + f
    X = np.logaddexp2.reduce(list(terms.values()))
    print(
        f"  Lemma R: log2 X = {X:.2f}; largest term at s = {max(terms, key=terms.get)};"
        f" s = 256 gives {terms[256]:.1f}"
    )
    print(f"    s = 1: log2(rho - 1) <= {f:.0f}; boxes alone would give {by_boxes:.1f}")
    return X


def miss(cap, weight, Wu):
    """log2 of Chernoff's bound on the probability of exceeding the cap."""
    t = np.linspace(1e-6, 5e-3, 5000)
    squares = np.arange(1, 17) ** 2

    def log_mgf(c):
        return np.log(np.exp(np.outer(c * t, squares)).mean(axis=1))

    exponent = 2048 * log_mgf(weight) + 1792 * (log_mgf(1) + log(1 + 1 / (q // Wu))) - t * cap
    return exponent.min() / log(2)


def lemma_S(columns, x2):
    eps = np.linspace(1e-4, 0.5, 5000)
    lam = 1 - 15 / (x2 * (1 - eps))
    exponent = -15 * np.log(1 - lam) - lam * x2 * (1 - eps) - (columns - 1) * np.log(eps)
    return 7 + exponent.min() / log(2)


def lemma_D(columns, distance, m, norm2, x2):
    allowed = distance * m * m / (512 * norm2)
    assert Fraction(x2) < allowed
    print(
        f"  Lemma D allows x^2 < {float(allowed):.3f};"
        f" Lemma S at {x2}: log2 delta = {lemma_S(columns, float(x2)):.2f}"
    )


# name, columns of T, bits of r, bits dropped from u, bits of v, distance, cap, x^2
for name, columns, rb, drop, vb, distance, cap, x2 in [
    ("Main", 2, 12, 11, 5, 61, 9 << 17, "95"),
    ("Long-code", 4, 12, 12, 4, 213, 430848, "198"),
]:
    Wr, Wu, Wv = 1 << rb, 1 << drop, 1 << (23 - vb)
    print(
        f"{name} set: wrap {32 * (7 * (23 - drop) + columns * vb)} bytes,"
        f" string {9 * (7 + columns) * 32 * 23} bytes"
    )
    X = lemma_R(columns, Wr, Wu, Wv)
    norm2 = 2048 * (Wr // 2) ** 2 + 1792 * (Wu // 2) ** 2
    print(f"  ranges alone: |(r, e)|^2 <= {norm2 / 2 ** 29} * 2^29")
    norm2 = cap * (Wu // 32) ** 2
    M = miss(cap, (Wr // Wu) ** 2, Wu)
    print(f"  log2 Pr[cap exceeded] <= {M:.2f}")
    mean = np.logaddexp2((63 + X) / 2, 64 + M)
    # Markov twice: a quarter of 2^-40 for chi^2, three quarters for the cap.
    most = np.logaddexp2((63 + 42 + X) / 2, 64 + 40 + log2(4 / 3) + M)
    print(f"  2^64 wraps: log2 distance {mean:.2f} on average," f" {most:.2f} for all but 2^-40 of strings")
    lemma_D(columns, distance, Fraction(q - 2, 4) - Wv // 2, norm2, x2)
