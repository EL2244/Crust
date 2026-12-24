#!/usr/bin/env python3
"""Writes ../Certificates.lean, the numbers that Fields.lean checks in the kernel.

For each g: the prime p0, an integer r and a polynomial h with g h = X^e - r modulo X^d + 1 (e = 1, or 2 when
N = p0^2). For q and the three p0: a chain of Lucas certificates (prime, generator, prime factors of prime - 1)."""
import os
from math import gcd, isqrt

from sympy import Poly, QQ, factorint, invert, primitive_root, rem, resultant, symbols

Q = 180990077
SETS = [('A', 128, {0: 1, 1: 1, 31: 1, 32: -1, 64: -1}), ('B', 64, {0: 4, 9: -1, 55: -1, 60: 1}),
        ('C', 64, {0: 4, 2: 1, 6: 1, 62: 1})]
x = symbols('x')


def field(d, g):
    m, gp = Poly(x ** d + 1, x, domain=QQ), Poly(sum(c * x ** k for k, c in g.items()), x, domain=QQ)
    n = abs(int(resultant(m, gp)))
    e = 2 if isqrt(n) ** 2 == n else 1
    p = isqrt(n) if e == 2 else n
    w = pow(primitive_root(p), (p - 1) * e // (2 * d), p)
    at = lambda r: sum(c * r ** (k // e) for k, c in g.items())
    r = next(r for r in (pow(w, j, p) for j in range(1, 2 * d // e, 2)) if at(r) % p == 0)
    while gcd(at(r), r ** (d // e) + 1) != p:
        r += p
    h = rem(invert(gp, m) * Poly(x ** e - r, x, domain=QQ), m)
    return p, r, [int(h.coeff_monomial(x ** i)) for i in range(d)]


def chain(p, out):
    if p > 2 and p not in out:
        f = factorint(p - 1)
        for r in f:
            chain(r, out)
        out[p] = (primitive_root(p), [r for r in sorted(f) for _ in range(f[r])])


def wrap(items, per):
    return ',\n    '.join(', '.join(items[i:i + per]) for i in range(0, len(items), per))


text, primes = ['/-! Written by tools/certificates.py; checked in Fields.lean. -/', 'namespace Certificates'], {}
chain(Q, primes)
for name, d, g in SETS:
    p, r, h = field(d, g)
    chain(p, primes)
    text += ['abbrev p%s : Nat := %d' % (name, p), 'def r%s : Int := %d' % (name, r),
             'def h%s : List Int :=\n   [%s]' % (name, wrap(list(map(str, h)), 2))]
rows = ['(%d, %d, %s)' % (p, a, f) for p, (a, f) in sorted(primes.items(), reverse=True)]
text += ['def lucas : List (Nat × Nat × List Nat) :=\n   [%s]' % wrap(rows, 1), 'end Certificates', '']
open(os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'Certificates.lean'), 'w').write('\n'.join(text))
