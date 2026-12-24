#!/usr/bin/env python3
"""Lucas certificates for the modulus and for the characteristic of each field R/gR."""
from math import isqrt, log2

from sympy import Poly, factorint, resultant, symbols

from sets import G64, G64SQ, G128, Q


def lucas(n):
    """n is prime if some a has order n - 1 modulo n, with every factor of n - 1 certified in turn."""
    if n == 2:
        return True
    f = factorint(n - 1)
    return all(map(lucas, f)) and any(pow(a, n - 1, n) == 1 and all(pow(a, (n - 1) // r, n) != 1 for r in f)
                                      for a in range(2, min(n, 1000)))


x = symbols('x')
print('q prime:', lucas(Q), ' q mod 8:', Q % 8)
for g, d in ((G128, 128), (G64, 64), (G64SQ, 64)):
    N = abs(int(resultant(Poly(x ** d + 1, x), Poly(sum(c * x ** k for k, c in g.items()), x))))
    p = isqrt(N) if isqrt(N) ** 2 == N else N
    print('d %d, lg N %.2f, N = p0^%d, p0 prime: %s, p0 mod 2d: %d, p0 > 2^64: %s, q divides N: %s'
          % (d, log2(N), 1 + (p != N), lucas(p), p % (2 * d), p > 2 ** 64, N % Q == 0))
