"""Responses without masks at 3 of 5, beside two corrupt parties: what they show of the hidden piece, and the level that is left.

Run: python3 unmasked.py

The corrupt parties take off the pieces that they hold. A signer among h honest ones then answers with 1/h of the hidden piece,
and the coordinator holds the cells of its image. A known residue enters the instance as a hint in the sense of Dachman-Soled,
Ducas, Gong and Rossi (ePrint 2020/292, section 4), and the price is core-SVP.
"""
import importlib
import os
import sys
from collections import Counter
from math import log2, sqrt

import numpy as np
from sympy import GF, Poly, symbols

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "margins"))
lwe = importlib.import_module("_coresvp").lwe
Q, TAU, V = 8380417, 49, 170700000  # V: the row 3 of 5 of _rows.txt
rng = np.random.default_rng(1)


def times(a, b):
    x = np.append(np.convolve(a, b), 0)
    return x[:256] - x[256:]


centred = lambda x: (x + Q // 2) % Q - Q // 2
scaled = lambda c, v: np.array([times(c, p) for p in v])
image = lambda A, x, e: (np.array([sum(times(a, p % Q) % Q for a, p in zip(row, x)) for row in A]) + e) % Q


def shown(h, masked):
    """Whether h z and h (A z - c t / h - the middle of the cells) equal c s1 and -c s2 modulo h, and whether c is a unit modulo h."""
    A, s1, s2 = rng.integers(0, Q, (6, 5, 256)), rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
    y, e = (np.rint(rng.normal(0, sqrt(v), (k, 256))).astype(np.int64) for v, k in ((32 * V, 5), (V, 6)))
    c = np.zeros(256, np.int64)
    c[rng.choice(256, TAU, replace=False)] = rng.choice((-1, 1), TAU)
    w, t = image(A, y, e), image(A, s1, s2)
    middle = (2 * ((w + (w >> 10)) >> 13) + 1) * Q >> 11
    z = (y + scaled(c, s1) % Q * pow(h, -1, Q) + (rng.integers(0, Q, (5, 256)) if masked else 0)) % Q
    first = centred(h * z) % h == scaled(c, s1) % h
    second = centred(h * (image(A, z, 0) - middle) - scaled(c, t)) % h == -scaled(c, s2) % h
    X = symbols("X")
    unit = Poly(list(map(int, c[::-1])), X, domain=GF(h)).gcd(Poly(X ** 256 + 1, X, domain=GF(h))).degree() == 0
    return first.all(), second.all(), unit


def left(count, m):
    """Widths, in steps of m, of count coefficients uniform in [-4, 4] whose residues modulo m are known; a class of one value drops out."""
    sizes = Counter(Counter(v % m for v in range(-4, 5)).values())
    return [(sqrt((k * k - 1) / 12), round(count * k * n / 9)) for k, n in sizes.items() if k > 1]


def level(m1, m2):
    widths = left(1280, m1) + left(1536, m2)
    n = sum(c for _, c in widths) - 1536
    r = lwe(n, log2(Q), widths, "classical")
    return "%d unknowns beyond the equations; " % n + ", ".join("%s at block size %d, %.1f bits" % (a, x["beta"], x["bits"]) for a, x in r.items())


for h in (2, 3):
    print("%d honest signers, 8 responses: first part, second part modulo %d, challenge a unit:" % (h, h), *np.sum([shown(h, False) for _ in range(8)], 0))
    print("   control, under masks:", *np.sum([shown(h, True) for _ in range(2)], 0)[:2])
print("control, nothing shown:", level(1, 1))
print("first part modulo 6:", level(6, 1))
print("both parts modulo 6:", level(6, 6))
