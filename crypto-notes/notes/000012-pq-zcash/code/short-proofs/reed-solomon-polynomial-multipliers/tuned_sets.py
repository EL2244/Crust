#!/usr/bin/env python3
"""tuned_sets.py: last-round bits of two last levels of folding with r, e, A chosen for eps_1 <= 2^-132 (exact check at the optimum)."""
from round_errors import le_pow2
from fractions import Fraction as Fr
from math import comb, log2
Q = 2**64
for n, k, w, mu, t, g in ((34816, 200, 24, 8, 17, 18), (131072, 448, 48, 16, 16, 14)):
    eta = Fr(w, Q); b = lambda A, N, v: Fr(comb(n, N + v), comb(A - v, N))
    eps = lambda e, r, A: b(A, k + e - 1, r + 1) * eta**(r + 1) + sum(b(A, k + o, 2 * o + 1) * eta**(e + o) for o in range(r - e + 1))
    for name, f, short in (('powers, product basis', 3, 0), ('Lagrange', 2, 0), ('two seeds a node, short', 2, 1)):
        best = (2 * k,)
        for r in range(k // 6, k // 4):
            for e in (range(r * 2 // 3, r * 3 // 4 + 1) if short else [r + 1]):
                lo, hi = max(k + e + r, k + 3 * r if f == 3 else 0), best[0]
                if lo >= hi or not le_pow2(eps(e, r, hi), 132): continue
                while lo < hi:
                    m = (lo + hi) // 2
                    if le_pow2(eps(e, r, m), 132): hi = m
                    else: lo = m + 1
                Th = max(lo, k + 3 * mu - 1 + r) - 1
                if Th + 1 < best[0]: best = (Th + 1, lo, r, e)
        print(n, k, name, 'A,r,e', best[1:], 'bits %.2f' % (g + t * log2(n / (best[0] - 1))), flush=True)
