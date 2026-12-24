"""The constants of Lemmas 3 to 6 and Theorem 2, in double precision.

Probabilities are held as base-2 logarithms.
"""

from functools import lru_cache
from math import comb, e, exp, factorial, lgamma, log, log2, pi, sqrt

import numpy as np

q, GAMMA1, GAMMA2 = 8380417, 2**19, 261888
LQ = log2(q)
# k, l, tau, beta, omega; low bits of z dropped; edge coordinates allowed
SETS = {"ML-DSA-65": (6, 5, 49, 196, 55, 6, 31), "ML-DSA-87": (8, 7, 60, 120, 75, 5, 23)}
# Lemma 4(b): window length and log2 Gamma, checked by windows.c
WINDOW = {1: (4, 17.20), 2: (8, 16.03), 3: (10, 14.83), 4: (16, 16.01)}


def total(terms):
    top = max(terms)
    return top + log2(sum(2 ** (t - top) for t in terms))


def E(s, varpi):
    L, gamma = WINDOW[s]
    return s * LQ + (256 // L) * min(0, log2(varpi * sqrt(L)) - gamma)


@lru_cache(None)
def kernel(L, modulus):
    x = pi * np.arange(1, modulus // 2 + 1) / modulus
    return np.sort(np.abs(np.sin(x * L) / (L * np.sin(x))))


@lru_cache(None)
def Theta(L, g):
    # For even g, Theta/q is a collision probability of sums of g/2 values
    # below L, and is the same for every modulus that the sums do not reach.
    modulus = 32769 if g % 2 == 0 and g * L <= 65536 else q
    D, cut = kernel(L, modulus), 2 ** (-70 / g)
    small = np.searchsorted(D, cut)  # each of these terms is below 2^-70
    return log2((1 + 2 * np.sum(D[small:] ** g) + small * 2**-69) * q / modulus)


@lru_cache(None)
def box(L, s):  # Lemma 5
    if s == 0:
        return 0
    bounds = [box(L, s - 1), -s * log2(L), s * (Theta(L, 256 // s) - LQ)]
    if s <= 4:
        bounds.append(-s * LQ + total([0, E(s, q / (2 * L))]))
    return min(bounds)


def vartheta(x, d):  # every y >= 0.4 gives a valid bound
    y = np.append(np.linspace(0.4, 1.4, 2001), max(0.4, x / sqrt(d)))
    C = y * sqrt(2 * pi * e) * np.exp(-pi * y * y)
    return float(np.min(d * np.log2(np.maximum(1, y * sqrt(d) / x)) - np.log2(1 - C**d)))


def varsigma(B):
    return sqrt(max(pi * x * x / -log(1 - x / B) for x in range(1, B)))


@lru_cache(None)
def G(B, d, s):
    return d * log2(varsigma(B) / B) + vartheta(varsigma(B) * q ** (-s / d), d)


def subring(B, s, d, sd):  # the max-min of Lemma 6, from dimension d down to 16
    here = G(B, d, sd) * min(s - sd + 1, 256 // d)
    if d == 16 or s > 8:
        return here
    return min(here, max(subring(B, s, d // 2, t) for t in range((sd + 1) // 2, sd + 1)))


@lru_cache(None)
def tri(B, s):  # Lemma 6
    if s == 0:
        return 0
    if q ** (s / 256) >= 16 * B:
        return -256 * log2(B)
    return -s * LQ + subring(B, s, 256, s)


def decreasing(f):
    P = [0]
    for s in range(1, 257):
        P.append(min(P[-1], log2(comb(256, s)) + f(s)))
    return P


def bracket(k, l, beta, recount, b):
    """The terms of the bracket in the proof of Theorem 2; b = None hides z."""
    Lz, Lr = 2 * (GAMMA1 - beta) - 1, 2 * (GAMMA2 - beta) - 1
    if b is None:
        P1 = decreasing(lambda s: s * LQ + l * box(Lz, s))
    else:
        line = np.minimum.accumulate([i * LQ + l * box(2 ** (20 - b), i) for i in range(257)])
        P1 = decreasing(lambda s: total([log2(comb(s, j)) + l * tri(2**b, j) + line[s - j] for j in range(s + 1)]))
    P2 = decreasing(lambda s: 2 * s * LQ + l * box(Lz, s)) if recount else P1
    factor = 1.01 * k * (2 + log(256 * k + 1) if recount else 1)
    kappa0 = [k * (s * LQ + box(Lr, s)) for s in range(257)]
    assert max(kappa0[:5]) <= log2(1.05)
    return (
        [1 + P2[s] + log2(factor) + E(s, q / Lr) for s in range(1, 5)]
        + [log2(4.1) + P2[5]]
        + [2 + P1[s] + kappa0[s] for s in range(5, 257)]
    )


for name, (k, l, tau, beta, omega, b, J) in SETS.items():
    n, Lz, Lr = 256 * k, 2 * (GAMMA1 - beta) - 1, 2 * (GAMMA2 - beta) - 1
    p0 = (16 * Lr / q) ** n
    print(name)
    print(f"  p0 = {p0:.4f}; test (1) passes with probability {(Lz / 2**20) ** (256 * l):.4f}")
    print(f"  challenges: 2^{log2(comb(256, tau)) + tau:.2f}")

    Lam = n * sum(comb(tau, i) / 2**tau * -log(1 - 4096 * abs(tau - 2 * i) / Lr) for i in range(tau + 1))
    pmf = [exp(-Lam + i * log(Lam) - lgamma(i + 1)) for i in range(omega + 1)]
    F = sum(pmf)
    rate = np.floor(100 * log2(F - 2**-30)) / 100  # log2(a_min / p0)
    print(
        f"  Lemma 3: Lambda* = {Lam:.2f}, tangent at 0 = {F + Lam * pmf[-1]:.2f}, "
        f"F = 2^{log2(F):.3f}, a_min/p0 = 2^{rate:.2f}, sigma <= 2^{-rate / 2:.3f}"
    )
    print("  Lemma 4: log2 E_s =", ", ".join(f"{E(s, q / Lr):.1f}" for s in range(1, 5)))
    print(f"  Lemma 6: varsigma/B = {varsigma(2**b) / 2**b:.4f}")

    cell = -(beta + 1) % 2**b  # the edge cells have cell and cell + 1 points
    edges = 256 * l * (2 * cell + 1) / Lz
    theta0 = (J + 1) * log2(edges) - log2(factorial(J + 1))
    ratio = 256 * l * log2(2**20 / Lz) + J * log2(2**b / cell)
    print(f"  edge cells {cell}, {cell + 1}; mean edges {edges:.4f}; theta_0 <= 2^{theta0:.2f}; ratio 2^{ratio:.2f}")

    for label, recount, drop in (
        ("standard with recount, z hidden", True, None),
        ("zeroed, z hidden", False, None),
        (f"trimmed zeroed, z less {b} bits", False, b),
    ):
        terms = bracket(k, l, beta, recount, drop)
        chi = log2(p0) + total(terms) + (ratio if drop else 0)
        eps = chi / 2 - log2(p0) - (rate if recount else 0)
        print(f"  Theorem 2, {label}: largest term 2^{max(terms):.1f}, epsilon 2^{eps:.3f}")
    trim = total([log2(1.02 / p0) + theta0, log2(1e4) + 2 * eps])
    print(f"  trimming 2^{trim:.2f}; epsilon + 2^-204 = 2^{total([eps, -204]):.2f}")
    if b == 6:
        ratio = 256 * l * log2(2**20 / Lz) + J * log2(32 / (-(beta + 1) % 32))
        eps = (total(bracket(k, l, beta, False, 5)) + ratio - log2(p0)) / 2
        print(f"  with z less 5 bits instead: epsilon 2^{eps:.2f}")
