#!/usr/bin/env python3
"""The value map, widths, moduli, counting bounds and block sizes of both parameter sets (D.2, D.3 and D.5).

Each of q1 and q2 is the least prime 5 mod 8 at which the counting bound delta is at most 2^-149."""
from math import log2, sqrt
from scheme import Scheme, SETS, carries, d, lwe_block, prime, terms


def norm(p):
    """Norm of p in Z[X]/(X^n+1), by p(X)p(-X) down the tower of subrings."""
    while len(p) > 1:
        n, o = len(p), [0] * len(p)
        for i, x in enumerate(p):
            if x:
                for j in range(i % 2, n, 2):
                    y = -x * p[j] if j % 2 else x * p[j]
                    if i + j < n:
                        o[i + j] += y
                    else:
                        o[i + j - n] -= y
        p = o[::2]
    return abs(p[0])


def blocks(s, which):
    """BKZ block size, by the core-SVP estimate, at the rank in use and at one less."""
    n, m, q, width = s.instance(which)
    return 'width %.2f, block size %d, or %d at one rank less' % (width, s.block(which), lwe_block(n - d, m, q, width))


for name in SETS:
    s = Scheme(name, 2)
    x, _ = carries(s.g0, s.a)
    print('%s: norm of g %.1f bits, norm of a difference of challenges at most %.1f bits'
          % (name, log2(norm(s.g)), d * log2(2 * sqrt(s.tc))))
    print('  carrying ends at position %d, bound (F) %.2f'
          % (max(i for i in range(d) if x[i]), sqrt(sum(min(y, s.g0 // 2) ** 2 for y in x))))
    print('  sigma %.0f, M %.1f, ternary elements %.1f bits' % (s.sg, s.M, s.lg_ternary))
    print('  early: rank %d, rows %d, bits dropped %d, q1 %d (%.2f bits), %s' % (s.l1, s.m1, s.drop, s.q1, log2(s.q1), blocks(s, 0)))
    print('    log2 of the terms of Lemma D2(ii) %.1f %.0f, of the count for non-malleability %.3f; 16 Y1 %.2f bits'
          % (*terms(s.q1, s.B1, s.D1, 0), terms(s.q1, s.B1, s.D1, s.pairs)[0], log2(16 * s.B1[0])))
    for K in s.fresh:
        s = Scheme(name, K)
        print('  fresh, K %d: rank %d, rows %d, bits dropped %d, q2 %d (%.2f bits), %s'
              % (K, s.l2, s.m2, s.nu, s.q2, log2(s.q2), blocks(s, 1)))
        print('    w_x %.0f; log2 of the terms of Lemma D2(ii) %.3f %.0f; 16 Y1 %.2f bits'
              % (s.wx, *terms(s.q2, s.B2, s.D2, 0), log2(16 * s.B2[0])))
        limits = (1.2 * s.gf * s.sg, 1.05 * s.sg, 1.05 * s.se, 1.2 * s.gk * s.sg, 1.2 * s.gx * s.sg, 1.2 * s.wx,
                  1.11 * s.so, 1.10 * s.sp, 1.32 * sqrt(2) * s.tx, 1.11 * sqrt(2) * s.t1, 1.10 * s.sY)
        print('    bounds of (V1) to (V3), rounded down:', ', '.join('%.2f' % (int(100 * y) / 100) for y in limits))
    assert prime(s.q3) and s.q3 % 8 == 5
    print('  masked input: rank %d, rows %d, q3 %d (%.2f bits), %s' % (s.k3, s.l2 + 2, s.q3, log2(s.q3), blocks(s, 2)))
