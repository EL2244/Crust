"""How often the test on listed keys (specs/definitions.md, code/common/mldsa/src/listed.rs) refuses an honest ML-DSA key.

Run: python3 blank-keys.py   (under a minute)

The test refuses a key in which more than 96 coefficients of t1 are 0 or 1023. These two values take 8,193 of the q values of t.
For a uniform matrix A, t = A s1 + s2 is uniform unless all elements of s1 vanish at one root of X^256 + 1. The chance that one element
takes a given value at a root is at most the mean of the absolute values of its characters, which also bounds each sum with an independent part.
"""
from fractions import Fraction
from math import comb, log2

import numpy as np

Q, MOST = 8380417, 96
SETS = (("ML-DSA-44", 4, 4), ("ML-DSA-65", 6, 5), ("ML-DSA-87", 8, 7))


def tail(n, p):
    x = sum(comb(n, i) * p**i * (1 - p) ** (n - i) for i in range(MOST + 1, n + 1))
    return log2(x.numerator) - log2(x.denominator)


def at_a_root(law):
    """log2 of the bound on Pr[s(zeta) = x]. The factors a run over one member of each coset of the 512th roots of unity."""
    assert all(pow(10, (Q - 1) // r, Q) != 1 for r in (2, 3, 11, 31))
    a = np.array([pow(10, i, Q) for i in range((Q - 1) // 512)])
    total = np.zeros(len(a))
    for j in range(256):
        angle = 2 * np.pi * (a * pow(1753, j, Q) % Q) / Q
        total += np.log(np.abs(sum(w * np.exp(1j * angle * v) for v, w in law.items())) + 1e-300)
    return log2((1 + 512 * np.exp(total).sum()) / Q)


def uniform(lo, hi): return {v: 1 / (hi - lo + 1) for v in range(lo, hi + 1)}


def gauss(sigma):
    w = {v: np.exp(-v * v / (2 * sigma * sigma)) for v in range(-int(12 * sigma) - 1, int(12 * sigma) + 2)}
    return {v: x / sum(w.values()) for v, x in w.items()}


ends = sum((t + 4095) >> 13 in (0, 1023) for t in list(range(9000)) + list(range(Q - 9000, Q)))
print("values of t with t1 = 0 or 1023:", ends)
print("log2 of the chance of a refusal")
for name, k, l in SETS:
    print(f"  {name}: uniform t {tail(256 * k, Fraction(ends, Q)):.1f}, uniform bytes {tail(256 * k, Fraction(2, 1024)):.1f}")
print("log2 of the chance that s1 has a common root, at most")
laws = [("uniform on [-2, 2]", uniform(-2, 2)), ("uniform on [-4, 4]", uniform(-4, 4)), ("trits", uniform(-1, 1)), ("bits", uniform(0, 1))]
for name, law in laws + [(f"Gaussian, deviation {s}", gauss(s)) for s in (0.5, 1, 2, 4, 8)]:
    p = at_a_root(law)
    print(f"  {name}: one element at one root {p:.2f}; " + ", ".join(f"{n} {8 + l * p:.1f}" for n, k, l in SETS))
print("bytes whose fill gives four values of t1 within 8 of 0, 511.5 or 1023:",
      [b for b in range(256) if all(min(abs(v - c) for c in (0, 511.5, 1023)) <= 8 for v in (b * 0x0101010101 >> 10 * i & 1023 for i in range(4)))])
