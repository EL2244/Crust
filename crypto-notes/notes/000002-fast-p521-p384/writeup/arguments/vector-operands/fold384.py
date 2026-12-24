#!/usr/bin/env python3
"""P-384 in eight limbs of 48 bits: the sizes in the one-step fold."""
import math

lg = lambda x: f"2^{math.log2(x):.2f}"


def sizes(a, b):
    """Schoolbook columns of factors with limbs up to a and b."""
    terms = lambda k: max(0, 8 - abs(k - 7))
    s = [terms(k) * (2**52 - 1) + 16 * terms(k - 1) * (a * b >> 52) for k in range(16)]
    u7 = ((s[7] + s[15] + s[13] >> 32) + max(s[13], s[15]) >> 16) + 1
    h = [s[8] + s[14] + 2**48 + u7, s[9] + s[15] + 2**48 + (s[14] >> 16), s[10] + (s[15] >> 16)] + s[11:]
    c = [s[j] + h[j] + (h[j - 2] if j > 1 else 0) for j in range(8)]
    d = [max(h[j], h[j - 2] if j > 1 else 0) for j in range(8)]
    return max(s), max(c), max(d), max((x >> 32) + y >> 16 for x, y in zip(c, d)) + 1, u7


for name, a, b in (("one unit each", 2**48 + 2**44, 2**48 + 2**44), ("four units each", 4 * (2**48 + 2**44), 4 * (2**48 + 2**44)), ("52 bits each", 2**52 - 1, 2**52 - 1)):
    print(f"factors of {name}: column {{}}, c {{}}, |d| {{}}, |carry| {{}}, |u| {{}}".format(*map(lg, sizes(a, b))))
