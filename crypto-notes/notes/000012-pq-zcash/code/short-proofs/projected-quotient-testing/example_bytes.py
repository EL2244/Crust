#!/usr/bin/env python3
"""example_bytes.py: clear symbols and bytes of one commitment opening, quotient form against polynomial multipliers, at equal n, k, w, symbol size. Paths: ceil(lg(n/t))+1 hashes of 32 bytes."""

from bounds import *
from math import lgamma

lC = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


# polynomial multipliers, uniform, one group, K^s of s*L bits: least e with max(k+e+r, k2+r) <= A
def short(n, k, L, s, A, k2, lam):
    b = lambda N, v: lC(n, N + v) - lC(A - v, N)
    for e in range(1, A - k + 1):
        for r in range(0, min(2 * e - 2, A - k - e, A - k2) + 1):
            if b(k + e - 1, r + 1) - s * L * (r + 1) <= -lam - 1:
                if (
                    lse(
                        [b(k + e - 1, r + 1) - s * L * (r + 1)]
                        + [b(k + o, 2 * o + 1) - s * L * (e + o) for o in range(r - e + 1)]
                    )
                    <= -lam
                ):
                    return e, r
                break


def run(n, k, w, L, c, mu, lam, gq, gg, ts):
    H = k // mu
    for t in ts:
        A = int(n * 2 ** (-(lam - gq) / t)) + 1
        q = t * (w * L // 8 + 32 * (ceil(log2(n / t)) + 1))
        out = []
        for s in (1, 2, 3):
            x = short(n, k, L, s, A, k + (c - 1) * mu, lam)
            if x:
                out.append(('multipliers s=%d e,r=%s' % (s, x), s * (k + x[0] - 1) + c * H + k + (c - 1) * mu))
            sh = Sh(n, k, L, s, A)
            o = prep(sh, lam - gg, c - 1, c)
            if not o:
                continue
            rest = c * H + c * (mu - 1) + s * (k - 1)
            e = least(sh, lambda c_: Law('long', L, c_, uniform=True, refuse=False), o, lam, False, 2, 9 * k)
            out.append(('long s=%d rho=%d e=%d' % (s, o[0][0], e), e + rest))
            for nm, t2, mk in (
                ('strata general', False, lambda l: Law('strata', L, c, l, L * c - log2(l + 1), w)),
                ('strata stepwise', True, lambda l: Law('strata', L, c, l, L * c - log2(l + 1), w)),
                ('one set packed stepwise', True, lambda l: Law('iid', L, c, l, None, -(-w // c), True)),
            ):
                l = least(sh, mk, o, lam, t2, 2, 3 * k)
                out.append(('%s s=%d l=%d' % (nm, s, l), c * l + rest))
        print('t', t, 'A', A, 'A/k %.2f' % (A / k), 'query bytes', q)
        for nm, y in out:
            print('   %-40s symbols %5d  clear bytes %6d  total %6d' % (nm, y, y * L // 8, y * L // 8 + q), flush=True)


print('32-bit symbols')
run(230685, 414, 211, 32, 4, 18, 128, 20, 3, (12, 13, 14))
print(
    'multipliers with powers and monomials, s=2, e=106 (../reed-solomon-polynomial-multipliers/running_example.out): g',
    4 * 2 * (414 + 106 - 1),
    'h',
    4 * 4 * 23,
    'g2',
    4 * (414 + 3 * 18),
    'total',
    17628 + 4 * (2 * 519 + 92 + 468),
)
print('32-bit symbols, 21 bits ground at the queries')
run(230685, 414, 211, 32, 4, 18, 128, 21, 3, (13,))
print('24-bit symbols')
run(2**24, 420, 209, 24, 5, 14, 128, 29, 11, (7, 8))
