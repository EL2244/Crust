#!/usr/bin/env python3
"""running_example.py: thresholds, errors and bytes at n = 230,685, k = 414, w = 211, Q = 2^64. Exact integers."""
from round_errors import lg, le_pow2
from fractions import Fraction as Fr
from math import comb, log2
n, k, w, Q, lam = 230685, 414, 211, 2**64, 128
b = lambda As, N, v: Fr(comb(n, N + v), comb(As - v, N))
def eps(e, r, As, p):
    return b(As, k + e - 1, r + 1) * p(r + 1, e) + sum(b(As, k + o, 2 * o + 1) * p(e + o, e) for o in range(r - e + 1))
eta = Fr(w - 1, Q) + (1 - Fr(w - 1, Q)) / Q
blk = lambda v, e: Fr(1, Q**v) + Fr(w - 1, Q**e)
laws = [('powers, monomials', lambda v, e: eta**v, 3, False), ('powers, Lagrange', lambda v, e: eta**v, 2, False),
        ('one field block', blk, 2, False), ('uniform', lambda v, e: Fr(1, Q**v), 2, False),
        ('field block of degree r+2, short, no offset', lambda v, e: Fr(Q + w, Q**(v + 1)), 2, True),
        ('Lagrange, two power seeds a node, short, no offset', lambda v, e: eta**v, 2, True)]
from math import lgamma, log
lb = lambda a, c: (lgamma(a + 1) - lgamma(c + 1) - lgamma(a - c + 1)) / log(2)
def feps(e, r, As, p):   # floating-point filter; the optimum is then checked exactly
    t = [lb(n, k + e + r) - lb(As - r - 1, k + e - 1) + lg(p(r + 1, e))] + [lb(n, k + 3 * o + 1) - lb(As - 2 * o - 1, k + o) + lg(p(e + o, e)) for o in range(min(3, r - e + 1))]
    return max(t)
for name, p, f, short in laws:
    best = None
    for r in range(75, 125):
        for e in (range(r - 42, r - 15) if short else [r + 1]):
            lo = max(k + e + r, k + 3 * r if f == 3 else 0)
            for As in range(lo, (best[0] if best else 760)):
                if feps(e, r, As, p) < 1 - lam and le_pow2(eps(e, r, As, p), lam): best = (As, e, r); break
    As, e, r = best
    for k2 in (k, k + 54, k + 71):
        Th = max(As, k2 + r) - 1
        print(f'{name}: e={e} r={r} A={As} eps1=2^-{-lg(eps(e,r,As,p)):.1f} |g|={(k+e-1)*8} B; k2={k2}: Theta={Th} bits/query={log2(n/Th):.2f} 13 queries={13*log2(n/Th):.1f}')
s = next(s for s in range(1, 99) if le_pow2(Fr(comb(n, k + 1), comb(728, k) * Q**s), lam))
print('r=0 at A=729: responses', s, 'bytes', s * k * 8, '; Singleton', round(log2(n/k), 2), 'Johnson', round(log2(n/k)/2, 2))
print('commitment with a field block: g, h, g2 bytes', (k + 96) * 8, 23 * 16, (k + 54) * 4, '; seed', 2 * 97 * 8, '; zeta bits', round(-lg(Fr(23 + 96 - 1, 2**128 - 2**64)), 1))
s0 = next(s for s in range(1, 99) if le_pow2(Fr(comb(n, k + 1), Q**s), lam)); print('r=0 at A=k+1: responses', s0, 'bytes', s0 * k * 8)
print('Johnson bound', round((k * n) ** .5), 'points; bits gained by the divisor at r=105, A=729:', round(lg(comb(729 - 106, k + 105))))
print('direct test on short sets: Theta = k+r-1 =', k + 96 - 1, 'bits/query', round(log2(n / (k + 95)), 2))
