#!/usr/bin/env python3
"""Values of the error terms in Lemma 1(b), Lemma 4 and Proposition 7. All figures are base-2 logarithms.
Lemma K5 of the quantum oracle kit gives the quantum term of Lemma 4(b) (many keys) and of Proposition 7 (one key)."""

from math import log2


def half(c, e):
    """log2 of the Q at which c * Q^e reaches 1/2."""
    return (-1 - log2(c)) / e


for nb in (192, 256):  # bits in a nonce
    c = 2.0 ** -(nb + 1) + 2.0**-257  # Lemma 4(c)
    d = c + 2.0**-256 + 2.0**-nb  # the terms in the proof of Lemma 4(d)
    print(
        f"nonce of {nb // 8} bytes, queries at which the term reaches 1/2: (c) {half(c, 2):.1f}, (d) {half(d, 2):.1f}"
    )
print(f"Lemma 4(d) as stated, Q^2/2^191 reaches 1/2 at {half(2.0**-191, 2):.1f}")
n, Q = 2**40, 2**128
print(f"Lemma 4(b), n^2/2^193 at n=2^40: {log2(n * n) - 193:.1f}")
print(f"Lemma 4(d) with fresh z, nQ/2^255+n^2/2^191 at n=2^40, Q=2^128: {log2(n * Q / 2**255 + n * n / 2**191):.1f}")
print(f"Lemma 1(b), Q^2/2^256 reaches 1/2 at {half(2.0**-256, 2):.1f}")
Q = 2**64
for U in (2**40, 1):
    k5 = 4 * Q * Q / (2**256 // U) + U * U / 2**257
    print(f"Lemma K5 at Q=2^64 with 2^{log2(U):.0f} keys: {log2(k5):.1f}")
print(f"Lemma 4(c), quantum, 3Q^3/2^192 reaches 1/2 at {half(3 * 2.0**-192, 3):.1f}")
