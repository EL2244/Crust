# levels.py : decides every commitment round of every format in exact arithmetic (sampled levels: samples, folds,
# points; last level: seeds, points);
# counts rounds, pads, words, bytes
from formats import *
from fractions import Fraction as Q
from math import comb, log2, isqrt

lg = lambda n: (n - 1).bit_length()
q = 2**128


def L2(x):
    x = Q(x)
    return (
        log2(x.numerator >> max(0, x.numerator.bit_length() - 60))
        + max(0, x.numerator.bit_length() - 60)
        - log2(x.denominator >> max(0, x.denominator.bit_length() - 60))
        - max(0, x.denominator.bit_length() - 60)
    )


def up(x, i):  # rational upper bound of x^(1/i), denominator 2^200
    s = 2**200
    lo, hi = 0, s
    while hi - lo > 1:
        m = lo + hi >> 1
        if Q(m, s) ** i >= x:
            hi = m
        else:
            lo = m
    return Q(hi, s)


E = [0] + STAGES
z = Z
mn = {}
tot = 0


def rec(k, v, w):
    if k not in mn or v < mn[k][0]:
        mn[k] = (v, w)


for n, hb, lv in FORMATS:
    Lv = len(lv)
    LN = lg(n)
    J = max(0, 7 - LN)
    NU = -(-z >> 5 + hb)
    PB = lg(NU << 5 + hb)
    g = hb - 2 - J
    MU = (11 >> g) + 2
    kb = ((n + 127) // 128 * NU + MU) << g
    gl = 8
    while kb > 2 << gl:
        gl += 1
    lk = [gl + 5]
    for l in range(1, Lv):
        lk.append(lk[-1] - lv[l][0])
    sh = lk[0] - lk[-1]
    KQ = -(-(kb << 8) >> sh)
    pads = 16 + 2 * (LC + PB + 12) + 24 * (2 * (LN + LC) + 33) + sum(2 * (LN + lg(e + 1)) + 1 for e in E[1:])
    dr = (
        [5]
        + sum(([1] * (LN + lg(e + 1) + 1) for e in E[1:]), [])
        + [1] * (LC + 6)
        + ([1] * (LN + LC + 16) + [0]) * 24
        + [0]
        + [1] * (PB + 6)
        + [0, 0]
    )
    dr = [x + X for x in dr]
    words = pads + 32 + 2
    lo = hi = 0
    row = []
    for l, (fb, nco, t, gq, gf, np_, rho, a, d, D) in enumerate(lv):
        R = fb + 7 * (l == 0)
        nu = lk[l] + 4
        N = nco << lk[l]
        k = KQ << lk[l] - lk[-1]
        pt = Q(1, N) + Q(1, 2**64)
        tot += 1
        by = 528 if l == 0 else 16 << fb
        lo += 32 + by
        hh = 0
        M = N
        m = t
        while M > 1:
            hh += min(m, (M + 1) // 2)
            M = (M + 1) // 2
        hi += 32 + t * by + 32 * hh
        if rho:
            r = rho - 1
            assert a >= max(k + 2 * r + 1, k + 3 * r) and a <= N
            e1 = Q(2**R, q) ** rho * Q(comb(N, k + 2 * r + 1), comb(a - rho, k + r))
            ep = ((a - 1) * pt) ** t
            bs, bp = -L2(e1) + gf + X, -L2(ep) + gq
            assert e1 <= Q(2**gf, q) and ep * 2**X <= Q(2**gq, q)
            rec('seeds', bs, (n, l))
            rec('lastpts', bp, (n, l))
            rec('lastfolds', -L2(Q(2, q)) + 2 + X, (n, l))
            words += 2 * R + KQ + r + KQ
            dr += [gf + X] + [2 + X] * R + [gq]
            jb = -t * L2(Q(isqrt(N * k), N)) + gq
            rec('lastJohnson', jb, (n, l))
            rec('-lastJohnson', -jb, (n, l))
            row.append(
                f'L{l} R{R} N{N} k{k} t{t} g{gq},{gf+X} r{r} A{a} seeds {bs:.2f} pts {bp:.3f} A/sqrt(kN) {a/(k*N)**.5:.3f} J {jb:.1f}'
            )
        else:
            tau = np_ - 3 * (l == 0)
            assert tau == R + 3 and 2 <= k < N and k <= 2**nu and k + (R + 1) * d <= a <= N and a * a > N * (k - 1)
            Jn = N * (a - k + 1) // (a * a - N * (k - 1))
            e1 = Q(q * Jn, D) ** 3 * Q(R + nu - 1, q) ** tau
            eta = sum(up(e1, i) for i in range(1, R + 1))
            cc = 1 + (N - a) // (d + 1)
            ef = Q(D + cc + 2, q) + eta
            A = a + (R - 1) * d
            ep = ((A - 1) * pt) ** t + Q(1, q)
            assert ef <= Q(2**gf, q) and ep * 2**X <= Q(2**gq, q)
            bs, bf, bp = -L2(eta) + gf + X, -L2(ef) + gf + X, -L2(ep) + gq
            alt = -L2(Q(N, d * q) + Q(D + 2, q) + eta) + gf + X  # the coarser count N/d + D + 2
            rec('samples', bs, (n, l))
            rec('folds', bf, (n, l))
            rec('points', bp, (n, l))
            rec('folds N/d', alt, (n, l))
            rec('-A/sqrt', -A / (k * N) ** 0.5, (n, l))
            rec('-Rj', -R * d, (n, l))
            words += np_ * (R + 1) + 2 * R * (l > 0)
            dr += [gf + X] * (R + 1) + [gq]
            row.append(
                f'L{l} R{R} N{N} k{k} t{t} g{gq},{gf+X} a{a} j{d} D{D} J{Jn} smp {bs:.2f} fold {bf:.3f} ({alt:.3f}) pts {bp:.3f} A/sqrt(kN) {A/(k*N)**.5:.4f}'
            )
    nb = sum(x // 8 + 1 for x in dr)
    nl = sum(4 for x in dr if x < 24)
    print(
        f'n{n} hb{hb} g{g} NU{NU} PB{PB} MU{MU} kb{kb} lk{lk} KQ{KQ} pads{pads} draws{len(dr)} words{words} bytes>={16*words+nb+lo} <={16*words+nb+nl+hi} grind 2^{log2(sum(2**x for x in dr)):.2f} start {LN+NRB}'
    )
    [print('   ', x) for x in row]
print('levels', tot, 'z', z)
[print(k, round(v[0], 5), v[1]) for k, v in mn.items()]
