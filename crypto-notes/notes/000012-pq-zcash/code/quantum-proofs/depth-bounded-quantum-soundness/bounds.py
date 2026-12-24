#!/usr/bin/env python3
"""Numerical checks of Lemmas 2 to 4 on small cases, and the figures that Theorems 1 and 2 give."""
import random
from math import exp, inf, log2, sin, sqrt

import numpy as np


def query(size, phase):
    """The operator U = S O S on one register with the given number of values, and the empty state last."""
    alpha = np.r_[np.ones(size) / sqrt(size), -1]
    S = np.eye(size + 1) - np.outer(alpha, alpha)
    return S @ np.diag([(-1) ** bin(y & phase).count("1") for y in range(size)] + [1]) @ S


def check_one_register():
    rng, enter, stay = random.Random(2), 0, 0
    for size in (16, 64, 256):
        for _ in range(200):
            U = query(size, rng.randrange(1, size))
            subset = rng.sample(range(size), rng.randrange(1, size // 8 + 1))
            J, q = np.zeros(size + 1), len(subset) / size
            J[subset] = 1
            enter = max(enter, np.linalg.norm(np.diag(J) @ U @ np.diag(1 - J), 2) ** 2 / q)
            inside = U[np.ix_(subset, subset)]
            stay = max(stay, np.linalg.norm(inside - np.diag(np.diag(inside)), 2) / q)
    print(f"one-cell ratios (<=6,<=6) {enter:.3f} {stay:.3f}")


def small_query(p, sign):
    """U on its invariant subspace: empty, the digest value (of this sign), the rest with phase +, the rest with phase -."""
    alpha = np.array([-1, sqrt(p), sqrt(0.5 - p * (sign > 0)), sqrt(0.5 - p * (sign < 0))])
    S = np.eye(4) - np.outer(alpha, alpha)
    return S @ np.diag([1, sign, 1, -1]) @ S


def apply(factors, x):
    x = x.reshape([4] * len(factors))
    for i, U in enumerate(factors):
        x = np.moveaxis(np.tensordot(U, x, axes=(1, i)), 0, i)
    return x.reshape(-1)


def squared_norm(f, adjoint, n):
    x = np.random.default_rng(1).normal(size=n)
    for _ in range(150):  # power iteration
        x = adjoint(f(x))
        x /= np.linalg.norm(x)
    return np.linalg.norm(f(x)) ** 2


def check_one_slot(log_p, k, signs):
    p = 2.0**-log_p
    Us = [small_query(p, 1 if signs == "+" or (signs == "mix" and i % 2) else -1) for i in range(k)]
    J = np.indices([4] * k).reshape(k, -1) == 1
    matches = J.sum(0)
    omega, cell = matches <= 1, np.where(matches == 0, 0, 1 + J.argmax(0))

    def off_cell(x):
        y = apply(Us, x * omega) * omega
        for c in range(k + 1):
            m = omega & (cell == c)
            y = y - apply(Us, x * m) * m
        return y

    into = lambda G: squared_norm(lambda x: apply(Us, x * ~G) * G, lambda y: apply(Us, y * G) * ~G, 4**k)
    a, leave = squared_norm(off_cell, off_cell, 4**k), into(~omega) if k > 1 else 0
    one, parity = into(matches == 1), into(matches % 2 == 1)
    limit = (sqrt(6 * k * p) + 6 * k * p) ** 2
    assert a <= limit and leave <= 21 * k * p and one <= limit + 21 * k * p
    print(f"log 1/p {log_p} k {k} {signs} A^2/kp {a / k / p:.3f} <= {limit / k / p:.3f} | exit/kp {leave / k / p:.2f} <= 21"
          f" | entry/kp {one / k / p:.2f} | parity over k positions/(k^2 p) {parity / k / k / p:.2f}", flush=True)


N, H = 2.0**25.5, 2.0**10                            # positions and classes
SALT_POSITIONS = 2.0**25.4                           # a century of blocks, rounded up
RECORDS, SALTS, LIFETIME, KAPPA = 2.0**48, 2.0**32, 2.0**62, 256
C = 6.03 * N + 27 * H
C_SALTED = C + 33.03 * SALT_POSITIONS


def bound(kind, D, T, error_bits, sigma, lifetime=LIFETIME):
    p, e, L = 2.0**-sigma, 2.0**-error_bits, min(lifetime, T)
    if kind == "seq":
        return 6 * T * T * e + 6.02 * T**3 * p + 2 * T * p
    if kind == "depth":
        return (sqrt(6 * D * T * e) + sqrt(C * D * T * T * p)) ** 2 + 2 * T * p
    return (sqrt(24 * D * T * e) + sqrt(4 * C_SALTED * D * T * T * p) + SALTS * sqrt(T * 2.0**-KAPPA)
            + sqrt(C_SALTED * RECORDS * L * T * p) + sqrt(12 * L * T * T * p)) ** 2 + 2 * T * p


def need(kind, D, **more):
    """The least digest bytes, and then the least bits of round error, for 2^128 queries."""
    T = 2.0**128
    size = next(x for x in range(20, 70) if bound(kind, D, T, 900, 8 * x, **more) < 1)
    bits = next(x for x in range(100, 400) if bound(kind, D, T, x, 8 * size, **more) <= 1)
    return bits, size, round(bound(kind, D, T, bits, 8 * size, **more), 3)


def reach(kind, D, error_bits, sigma, target=1, **more):
    """log2 of the T at which the bound reaches the target."""
    lo, hi = 10, 200
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if bound(kind, D, 2.0**mid, error_bits, sigma, **more) <= target else (lo, mid)
    return round(lo, 2)


check_one_register()
for log_p in (8, 11, 24):
    for k in (1, 2, 4, 7):
        for signs in ("+", "-", "mix"):
            check_one_slot(log_p, k, signs)
print(f"6(1+sqrt(6*2^-20))^2 = {6 * (1 + sqrt(6 * 2.0**-20)) ** 2:.4f}, constant of Proposition 4 {sin(1) ** 2:.4f}")

century = 100 * 365.25 * 86400
for name, seconds in (("century", century), ("eight days", 8 * 86400), ("two hours", 7200)):
    print(f"{name}: log2 of nanoseconds {log2(seconds * 1e9):.2f}")
for name, rounds, bits in (("BLAKE3", 7, 32), ("BLAKE2b", 12, 64)):
    gates = 8 * rounds * (log2(2 * bits) + 1)  # two layers of four dependent additions and xors in a round
    print(f"{name}: {8 * rounds} additions deep, {gates:.0f} gates, log2 of gates in 2^62 calls {62 + log2(gates):.1f}")
print(f"log2 of blocks a century {log2(century / 75):.2f}, of 50,000 proofs a second for a century {log2(5e4 * century):.2f}")
print(f"log2 c {log2(C):.2f}, with salts {log2(C_SALTED):.2f}")
for kind, d, more in (("seq", 0, {}), ("depth", 62, {}), ("depth", 40, {}), ("salted", 50, {}), ("salted", 43, {}),
                      ("salted", 50, {"lifetime": inf})):
    print(kind, d, "L = T" * bool(more), "need (error bits, digest bytes, bound)", need(kind, 2.0**d, **more),
          "T at P1", reach(kind, 2.0**d, 128, 256, **more), "T digest only", reach(kind, 2.0**d, 900, 256, **more))
most = lambda x: log2(((1 - sqrt(x)) ** 2 * 2.0**34 - 27 * H) / 6.03)
print(f"largest log2 N at 193 bits and 352-bit digests {most(0.75):.2f}, at 194 bits {most(0.375):.2f}")
print(f"P2 by Theorem 1(b) {reach('seq', 1, 256, 384)}; cTp <= 6 eps at P1 up to log2 T = {log2(6 * 2.0**128 / C):.2f}")
print(f"collision width {318 + log2(12):.2f} bits; nonce {128 + 62} bits")
print(f"mined salts at P1: log2 T = {(128 - log2(6)) / 2:.1f} + log2(w)/2")
low = 6 * (1 - exp(-0.7 * (5 / 6) / 6))  # the least ratio of Proposition 4 to DT eps, for 6DT eps <= 1
print(f"Proposition 4: at least {low:.3f} DT eps, tight within {6 / low:.1f}, one position lower {24 / low:.1f}")
print(f"under 2^-20 up to log2 T = {reach('seq', 1, 259, 392, 2.0**-20)} (any depth), "
      f"{reach('depth', 2.0**62, 193, 352, 2.0**-20)} (depth 2^62)")
honest = century / 75 * 2 * 2.0**32  # two rounds of grinding 32 bits in each block
deepest = 2.0**-20 / bound("depth", 1, honest, 128, 256)
print(f"honest block proofs at P1: log2 T = {log2(honest):.1f}, Theorem 1(b) {log2(bound('seq', 1, honest, 128, 256)):.1f},"
      f" Theorem 1(a) under 2^-20 up to log2 D = {log2(deepest):.1f}")
for t, sigma in ((128, 328), (63, 256)):
    print(f"extractor at log2 T = {t}: {t} against {sigma / 3:.1f} for a quantum collision,"
          f" {2 * t} against {0.4 * sigma:.1f} without quantum memory")
print("derived salts, log2 of 2 sqrt(L T 2^-256) at T = 2^128:", *(1 + (x + 128 - 256) // 2 for x in (62, 128)))
