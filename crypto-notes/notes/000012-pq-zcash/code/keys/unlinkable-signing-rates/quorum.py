# quorums, plain game: least v forced at level lam (steps of t/2 above 4t), against the closed form
from math import log2, log, comb, e
from fractions import Fraction as Fr


def B(a, j):
    return sum(comb(a, i) for i in range(min(a, j) + 1))


def T2(Q, z, v, r, d):
    BQ = B(Q, r - 1)
    K = -(-2 * BQ * d.denominator // d.numerator)
    lnB = log(BQ) + log(1 / d)
    return z + int(Q * z / d * (1 + log(1 / d))) + 3 + B(v, r - 1) * (K * z + int(2 * Q * z * (1 + lnB)) + 3)


worst = 1e9
for lam in (256, 512, 1024):
    for t in (1, 2, 7, 64):
        for Q0 in (1, 2**6):
            for q in (0, 1, 2**5, 2**9):
                z = 2**14
                d = Fr(1, 8 * t)
                N = Q0 * 8 * t
                Q = Q0 + q * N
                if Q < 2 or log2(Q * z) > lam / 8:
                    continue
                succ = (1 - d) / t - 5 * d
                assert succ >= Fr(1, 4 * t)
                v = 1
                while v <= z and (N * z + T2(Q, z, v, v // t + 1, d)) < succ * 2**lam:
                    v += 1 if v < 4 * t else max(1, t // 2)
                if v > z:
                    print(lam, t, Q0, q, 'no v<=z')
                    continue
                rhs = lam - log2(Q * z * t * t * log2(2 * t))
                if v <= t * Q:
                    gap = (v / t) * log2(e * e * Q * t * t / v) - rhs
                    worst = min(worst, gap)
                else:
                    print(
                        'v>tQ', lam, t, Q0, q, v, 'ratio to t lam/log(2 Q0 z t)', v * log2(2 * Q0 * z * t) / (t * lam)
                    )
print('min slack of closed form (bits):', round(worst, 2))
