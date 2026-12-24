# Correctness tails, radii, volume terms and sizes of the clue scheme, on a GLWE row of 2024/463 (n = 2048, ternary
# secret).
from math import *
from functools import lru_cache

LN2 = log(2)


def gam(K, bits):  # least y with exp(-(y-K-K ln(y/K))) <= 2^-bits: Chernoff for an mgf <= (1-tau)^-K
    lo, hi = K, K + 50 * (bits + K)
    for _ in range(100):
        m = (lo + hi) / 2
        if m - K - K * log(m / K) >= bits * LN2:
            hi = m
        else:
            lo = m
    return hi


def op(k, K, V, bits):
    return sqrt(k * V * gam(K, bits + log2(k // 2)))  # tail of op: union over k/2 root pairs


def half(k, K):
    return 0.5 * sqrt(K) / sin(pi / (2 * k))  # op of the offset 1/2 in Lf(Rd(y))-y


def chi(n, V, bits):
    return sqrt(2 * V * gam(n / 2, bits))


@lru_cache(None)
def brq(n, bits):  # exact binomial(n,2/3) tail: least j with Pr[|r|^2 > j] <= 2^-bits
    t = 0
    N = 3**n
    c = 1
    for j in range(n, -1, -1):
        t += c << j
        c = c * j // (n - j + 1)
        if t << bits > N:
            return j


def lvol(k, W, r):  # Steiner formula, cube of side W + ball(r)
    m = [
        lgamma(k + 1)
        - lgamma(j + 1)
        - lgamma(k - j + 1)
        + (k - j) * log(W)
        + j / 2 * log(pi)
        - lgamma(j / 2 + 1)
        + j * log(r)
        for j in range(k + 1)
    ]
    x = max(m)
    return (x + log(sum(exp(a - x) for a in m))) / LN2


class Par:
    def __init__(s, nu, ka, lq, sig, k, p, bu, bb, bv, c=130, sb=128, eb=194):
        s.nu, s.ka, s.lq, s.sig, s.k, s.p, s.bu, s.bb, s.bv = nu, ka, lq, sig, k, p, bu, bb, bv
        n = s.n = nu * ka
        q = s.q = 2**lq
        s.t = nu // k
        K = n // k
        V = sig * sig
        s.Du, s.Db, s.Dv = 2 ** (lq - bu), 2 ** (lq - bb), 2 ** (lq - bv)
        s.th = 1 + k * (p - 1) // 4
        s.Bh = sqrt(k) * (p - 1) / 2
        s.inn = (q - 4 * p) // (2 * p)
        s.share = p * (2 * s.inn + 1) / q
        s.eta = 1 / (p - 1) + 3 * k * (1 - s.share)
        s.Br2 = brq(n, c)
        s.Br = sqrt(s.Br2)
        s.Be = ceil(sqrt(n) * s.Du / 2 + chi(n, V, c))
        s.Bv = s.Dv // 2 + ceil(sig * sqrt(2 * LN2 * (c + log2(2 * k))))
        up = lambda x: ceil(x * 10) / 10
        s.rs = up(op(k, K, 2 / 3, sb))
        s.re = up(op(k, K, V, eb))
        s.r1 = up(op(k, 2, V, eb))
        s.r0 = up(chi(k, V, eb))
        s.rb = up(op(k, K, s.Db**2 / 12, eb) + half(k, K))
        s.Rt = s.r0 + s.r1 * s.Bh + s.re * s.Br + s.rs * s.Be
        s.R1 = ceil(s.Rt + s.rb * s.Br)
        s.hx = q / (2 * p) + s.Bv + s.th
        s.M = n * lq + 512
        s.bbe = ceil(log2(2 * s.inn + 1))
        s.bh = ceil(log2(p))
        s.clue = (n * bu + k * bv) / 8
        s.addr = 32 + (n * bb + 2 * k * s.bbe + k * s.bh) / 8

    def RM(s, M):
        return s.Rt + s.sig * sqrt(2 * s.k * (M + 1) * (1 + s.Bh**2 + s.Br2))

    # N <= vol(side + 1)
    def lp(s, w, M=0):
        return lvol(s.k, w + 2 * s.th + 1, s.R1 + s.RM(M)) - s.k * log2(s.q - 5 * s.p) + log2((s.p - 1) / (s.p - 2))

    def w(s):
        return 2 * s.hx  # least side of an admitted cube


ROW = {'q27': dict(lq=27, sig=3.19)}


def mk(row, ka=1, k=32, p=101, bu=18, bb=20, bv=8, **kw):
    return Par(2048 // ka, ka, k=k, p=p, bu=bu, bb=bb, bv=bv, **ROW[row], **kw)


if __name__ == '__main__':
    L = lambda x, P: '%d (%.2f)' % (ceil(x), log2(x / P.q))
    for k in (32, 64):
        P = mk('q27', k=k)
        print(
            'k',
            k,
            'p',
            P.p,
            'bits u b beta h v',
            P.bu,
            P.bb,
            P.bbe,
            P.bh,
            P.bv,
            'Br2',
            P.Br2,
            'Be',
            P.Be,
            'Bv',
            P.Bv,
            'Bh %.1f' % P.Bh,
            'th',
            P.th,
            'inn',
            P.inn,
            'rho s e 1 0 b',
            P.rs,
            P.re,
            P.r1,
            P.r0,
            P.rb,
            'of which the half adds %.1f' % half(k, P.n // k),
        )
        print(
            '   R~',
            L(P.Rt, P),
            'R1',
            L(P.R1, P),
            'R1/q %.5f' % (P.R1 / P.q),
            'R_0',
            L(P.RM(0), P),
            'M',
            P.M,
            'R_M',
            L(P.RM(P.M), P),
            'omega0',
            L(P.w(), P),
            'clue',
            P.clue,
            'addr',
            P.addr,
            'eta %.5f' % P.eta,
        )
        print('   lg p_M at the least cube: form a %.1f, form b %.1f' % (P.lp(P.w()), P.lp(P.w(), P.M)))
    # Theorem 1 at 2^30 wallets, 2^40 Issues and Chals, 2^64 Tests and 2^128 oracle points, at nu = 2048
    P = mk('q27')
    lW, lD, lC, lQ, lH, rows = 30, 40, 40, 64, 128, P.ka + 2
    t = dict(keys=lW - 128, addresses=lD - 192, clues=lC - 128, seeds=lH + lD - 255)
    vol = [1 + lQ + ceil(P.lp(P.w(), M)) for M in (0, P.M)]
    pool = 1 + lW + log2(rows) + lH - 258
    tot = lambda *x: log2(sum(2.0**a for a in (*t.values(), *x)))
    print('Theorem 1, lg of terms:', ' '.join('%s %d' % a for a in t.items()), 'volume a %d b %d' % tuple(vol))
    print('   pools of form b %.1f; sum: form a %.1f, form b %.1f' % (pool, tot(vol[0]), tot(vol[1], pool)))
    print('   form a: %d ring samples, form b: 2^%.1f additions, per oracle point' % (rows, log2(rows * P.M * P.n)))
    # Theorem 3 with 256-bit labels
    lab = 256
    n0 = ceil(lab / P.t)
    Rt = P.re * P.Br + P.rs * P.Be
    R1 = ceil(Rt + P.rb * P.Br)
    print(
        "Theorem 3, %d-bit labels: n_0 %d, ring samples %d, address %d B, parameters %d B, lg p'' %.1f"
        % (
            lab,
            n0,
            P.ka + n0,
            P.n * P.bb // 8,
            P.n * ((P.ka + n0) * P.lq + P.lq - P.bb) // 8,
            lvol(P.k, 2 * P.Bv + 1, R1 + Rt + P.sig * sqrt(2 * P.k * lab)) - P.k * P.lq,
        )
    )
