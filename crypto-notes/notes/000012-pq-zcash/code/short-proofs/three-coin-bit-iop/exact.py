# The four sets at level 100 and 512 MB in exact arithmetic, and the bits of the two-challenge variant.
# The parameters are copied from bounds.out and variants.out. Bits are what a reduction guarantees.
from fractions import Fraction as Fr
from math import gcd, log2 as lg, ceil, floor, sqrt, e as EE, isqrt

cd = lambda a, b: -(-a // b)


def Cor(n, D, A):
    return 1 if 2 * A > n + D else n * (A - D) // (A * A - n * D)


def M(n, D, A, l):
    mu = 3
    while (2 * mu * A) ** 2 < (2 * mu + 1) ** 2 * n * (D - 1):
        mu += 1
    return Fr(8 * l * n * n * (2 * mu + 1) ** 3, 24 * (D - 1))


def Wk(s, k):
    return s / 2 - 1 if k == 2 else lg(k / EE) + s * (1 - 1 / k) - 1 - 1 / k


def bits(fn):
    x = 0
    while fn(x + 0.05) <= 0.5:
        x += 0.05
    return round(x, 1)


def mean(x):
    h = floor(lg(x))
    return h + 2 * (x - 2**h) / x


R = {
    140: (1, 140, 535, 17, 24, 2, 15, 34, 104, 1156, 204, 262108, 20079, 23, 1132472, 43393, 17, 9),
    500: (2, 250, 525, 33, 46, 1, 30, 67, 177, 2211, 335, 262132, 27583, 26, 469260, 29329, 20, 9),
    1000: (2, 250, 1039, 33, 46, 1, 60, 125, 186, 4156, 625, 262140, 37135, 30, 460698, 32858, 21, 10),
    2016: (3, 336, 1035, 49, 68, 1, 60, 127, 244, 6223, 889, 262086, 44894, 33, 246816, 24488, 24, 10),
}
s, c, f, eta, d = 18, 6, 108, 2, 3
F = 2**f


def rew(l, b, eps, dg, sw, r=3):
    return max(
        (
            bits(
                lambda x: 4 * K * 2**x * eps
                + (
                    (4 * K * l[0] + 17) * 2.0 ** -b[0]
                    + 64 * (r - 1) * K * sum(a * 2.0**-y for a, y in zip(l[1:], b[1:]))
                )
                * 4**x
                * (2 ** -(sw / 2 - 1) + 2 ** -min(Wk(8 * dg, K + 1), sw / 2 - 1))
            ),
            K,
        )
        for K in (1, 2, 3, 4, 5, 6, 8, 16, 32, 64, 128)
    )


for N, (a, m, k2, m1, mp, a0, ps, e, nQ, ks, P, n1, A1, t1, n2, A2, t2, b1) in R.items():
    tail = cd(t1, a)
    k0 = k2 - tail
    D = ks + P
    kp = k2 + 1024 + (tail if k0 == 512 else 0)
    nc = 20 * t1
    cpl = (m1 - 1) * k0 // 8192
    cub = cd(cd(240 * k0 // 512, s), a0)
    need = m * (ps + cub) + cub * (3 * c - 2) + (ps - cub) * (2 * c - 1)
    ok = [
        k0 in (512, 1024),
        m * cpl >= N,
        m1 <= s * a,
        gcd(e, 2**s - 1) == 1,
        ks >= max(eta * a * k2, e * a0 * m1, e * (t1 + 1)),
        mp == s * a + 2 * cd(D, k2),
        nQ * (e - 1) >= need,
        ps * a0 >= k0 // 256 * 15,
        P >= e * a0 * (cpl * 1024 // k0 + 1),
        n1 % (2 * t1) == 0,
        n1 <= 2**s - 2,
        n2 % t2 == 0,
        A1 >= D + P + e,
        A1 * A1 > n1 * (D + 2 * e),
        A2 >= kp + nc,
        A2 * A2 > n2 * kp,
    ]
    L1, L2, L3 = Cor(n1, D + 2 * e, A1), Cor(n2, k2, A2), Cor(n2, kp, A2)
    e1 = L1 * (
        Fr(d * (m + c), F - 2**55) + (Fr(D, e) + e + 2) / (F - 2**s) + Fr(ps + 1, F - 1) + Fr(60 * N, F * F - 1)
    ) + M(n1, D + e, A1, m + f + nQ + 2) / (F * F - 1)
    D2 = L2 * (4 * mp + nc) + M(n2, k2, A2, mp - 1) * M(n2, kp, A2, mp) / F + L3 * mp
    e2 = L2 * Fr(A1 - 1, n1) ** t1 + D2 / F
    e3 = Fr(A2 - 1, n2) ** t2
    fl = (
        t1 * (cd(s * (m + f), 8) + cd(s * nQ + 3 * f, 8) + 128)
        + t2 * cd(f * mp, 8)
        + cd(f * (4 * mp - 3 + e), 8)
        + cd(f * (k2 + kp), 8)
        + 41
    )
    pm = t1 * mean(n1 / t1) + t2 * mean(n2 / t2)
    px = t1 * ceil(lg(n1 / t1)) + t2 * ceil(lg(n2 / t2))
    eps = float(e1) * 2.0**-b1 + float(e2 + e3) * 2.0**-20
    l = (n1 * 1.5 + 1, n2 + 1, 1)
    As = isqrt(2 * n1 * (D + 2 * e)) + 1
    es = float(L2 * Fr(As, n1) ** t1)
    print(
        N,
        all(ok),
        (L1, L2, L3),
        'level ok',
        e1 <= Fr(1, 2 ** (100 - b1)),
        e2 <= Fr(1, 2**80),
        e3 <= Fr(1, 2**80),
        'lgD1,D2 %.2f %.2f' % (lg(e1 * F), lg(D2)),
        'KB mean %.2f max %.2f' % ((fl + 32 * pm) / 1e3, (fl + 32 * px) / 1e3),
        'MB %.0f salts %.0f nodes %.0f'
        % (
            ((n1 / 2 * (m + f) + n1 * nQ) * s + 3 * f * n1 + n2 * mp * f) / 8e6,
            n1 * 1.5 * 64 / 1e6,
            (n1 * 2.5 + 2 * n2) * 32 / 1e6,
        ),
        'nobracket level %.1f' % (128 - lg(M(n2, k2, A2, mp - 1))),
        'lg epsM without, with bracket %.1f %.1f'
        % (lg(M(n2, k2, A2, mp - 1) / F), lg(M(n2, k2, A2, mp - 1) * M(n2, kp, A2, mp) / F**2 + Fr(L3 * mp, F))),
    )
    print(
        '  bits',
        [rew(l, (b1, 20, 20), eps, g, 256) for g in (21, 24, 32)],
        '384/21',
        rew(l, (20, 20, 20), eps, 21, 384),
        'multiplicity one: eps2 %.1f' % lg(es),
        'bits',
        [rew(l, (b1, 20, 20), eps + es * 2.0**-20, g, 256) for g in (21, 32)],
        'lg m n^2 %.1f' % lg(m * n1 * n1),
        'application-hash bits at t_dec 2^55, 2^70',
        [bits(lambda x: (4 * l[0] + 1) * 2.0**-b1 * 2**x * (2**x + 2.0**y) / 2.0**127) for y in (55, 70)],
    )
print('two coins')
for lam, n1, eta, b1 in [
    (100, 441756, 1, 20),
    (100, 292120, 2, 18),
    (100, 131040, 2, 19),
    (100, 99268, 2, 19),
    (128, 262125, 1, 19),
    (128, 262136, 2, 20),
    (128, 178560, 2, 20),
    (128, 172800, 4, 20),
]:
    l = (n1 + (n1 / eta if eta > 1 else 0) + 1, 1)
    print(lam, n1, [rew(l, (b1, 20), 2 * 2.0**-lam, g, 256, 2) for g in (21, 32)])
