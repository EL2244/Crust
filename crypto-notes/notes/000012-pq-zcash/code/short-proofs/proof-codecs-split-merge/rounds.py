#!/usr/bin/env python3
# rounds.py < shapes.txt : the bits of the weakest rounds at each level, for n = s 2^d positions, in exact arithmetic.
# Shapes marked 3: count bad folds by the cube-root bound, Lemma 4(i) of self-verifying-proof-coding.
# The others use the closed form of Theorem 5.12 of Dao, Kominers and Thaler (ePrint 2026/2056) at the upper levels, and
# at the last level the seed bound of the polynomial-multiplier test and the dual form of the test on short agreement
# sets.
import sys
from fractions import Fraction as Fr
from math import comb, isqrt, log2
from model import parse

q = 2**192
bits = lambda x: round(log2(x.denominator) - log2(x.numerator) - 5e-4, 3)
for ln in sys.stdin:
    name, s = ln.split()
    s = s.split('=')[-1]
    cube = s[:2] == '3:'
    s = s[2 * cube :]
    s = s.split('^')[0]
    solo = '~' in s and '!' not in s
    s = s.split('!')[0]
    s, *m = s.split('~')
    S = parse(s)
    lv = S['lv']
    ns = list(map(int, m[0].split(','))) if m else [v[2] for v in lv]
    o = []
    Ln = 1
    for l in reversed(range(len(lv))):
        ka, d, t, g = lv[l]
        n = ns[l] << d
        k = S['k'] << sum(x[0] for x in lv[l + 1 :])
        D = k - 1
        Q = lambda a: (Fr(a * (2**64 + n * solo), n * 2**64) ** t + Fr((t + 1) * Ln, q)) / 2**g
        if S['pin'] and l == len(lv) - 1:
            rho, A, mm = S['pin']
            r = rho - 1
            mu = 1 << mm
            k2 = k + 3 * mu - 1
            n1 = A - 1
            assert A >= k + 3 * r + 1
            seed = Fr(3 << ka, 2**64) ** rho * Fr(comb(n, k + 2 * r + 1), comb(A - rho, k + r))
            best = None
            for T in range(max(k2 + r, k2 + 5 * mu - 1), A):
                for io in range(mu):
                    r1 = n1 - T
                    if 2 * T >= n1 + max(k + 4 * mu, k2 + 2 * mu - io) and r1 >= io:
                        mi = T * (r1 - io)
                        e = dict(
                            seed=seed,
                            query=Q(T - 1),
                            row=Fr(n1 + 2, q),
                            col=(n1 + 2 + Fr((mi + 4) * comb(mi + 2, 2) * comb(n1, io), comb(r1, io))) / q,
                            zeta=Fr(comb(3 * T * r1 + k // mu + 39, 3), q - 2**128),
                        )
                        if not best or max(e.values()) < max(best[0].values()):
                            best = (e, T - 1, io)
                        break
            o.append(('Theta', best[1], 'iota', best[2], {a: bits(b) for a, b in best[0].items()}))
            continue
        best = None
        if cube:
            c = [
                (a, (n + 1) / Fr(a**3 - D * n * n, n**3))
                for a in range(round((D * n * n) ** (1 / 3)) - 1, round((D * n * n) ** (1 / 3)) + 64)
                if a**3 > D * n * n
            ]
        else:
            c = [
                (-(-(isqrt(n * D * (2 * m + 1) ** 2) + 1) // (2 * m)), Fr(8, 3) * n * Fr(2 * m + 1, 2) ** 3 * Fr(n, D))
                for m in (1 << e for e in range(2, 11))
            ]
        for a, E in c:
            L = 1 if 2 * a > n + D else n * (a - D) // (a * a - n * D)
            e = dict(
                query=Q(a - 1),
                fold=(E + 2 * L) / q,
                other=Fr(L * 2**32 if l == 0 else max(1, comb(L, 2) * (k << ka)), q),
            )
            if not best or max(e.values()) < max(best[0].values()):
                best = (e, a, L)
        Ln = best[2]
        o.append(('a', best[1], 'list', Ln, {a: bits(b) for a, b in best[0].items()}))
    print(name, *o[::-1])
