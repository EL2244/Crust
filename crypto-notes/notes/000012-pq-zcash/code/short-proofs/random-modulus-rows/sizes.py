# Least sample degree s, bytes, calls and places of the payment proof for be blocks of rows; six = early coin, two = two
# sum-check variables.
from math import *

lC = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2) if 0 <= j <= n else -1e18


def ladd(xs):
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


def Amax(n, t, e7):
    return int(n * 2 ** (-e7 / t)) + 1


def NN(
    be, k0, t, six=0, mu=8, true3=1, nb=64, E1=119.4, E6=113.1, e7=110.9, strata=64, wcap=None, ct=17088, two=0, n=65536
):
    k = k0 * mu
    dl = 128 * mu
    d = k + dl
    A = Amax(n, t, e7)
    Ab = A - d
    if Ab <= 20 or t > strata:
        return None
    wide = ceil(2176 / (16 * (mu - 1)))
    M = ceil(512 * be / mu) + wide + 1
    wp = wcap or ceil(M / 8)
    bp = lambda v: lC(n, d + v) - lC(A - v, d)
    r0 = 15
    je = 34
    lst = None
    if six:
        a = A - je + 1
        kk = k + 2 * r0 + 1
        if a * a <= n * (kk - 1):
            return None
        lst = n * (a - kk + 1) // (a * a - n * (kk - 1))
        if log2(lst) + 3 - 128 > -E1 - 0.3:
            return None
    lo, hi = 1, Ab - 16
    if hi < 1 or bp(hi) - 16 * hi > -E6:
        return None
    while hi - lo > 1:
        md = (lo + hi) // 2
        if bp(md) - 16 * md <= -E6:
            hi = md
        else:
            lo = md
    best = None
    for rho in range(hi, min(hi + 12, Ab - 15)):
        r = rho - 1
        i0 = Ab - r
        i8 = 8 * ceil(i0 / 8)
        th = (max(k0 + 16 * r0 + 128 * (r0 // i8) + 2, 128 * (1 + (r + dl) // i8)) + 1) / 2**128
        x = bp(rho) - 16 * rho
        left = 2**-E6 - th - 2**x
        if left <= 0:
            continue
        sb = ladd([bp(v) for v in range(max(1, rho - 60), rho + 1)]) + 1e-4
        E = E1 + (2.5 if six else 0.01)
        need = 2 * (sb - log2(left)) + E
        for s in range(int(need / 128), 9000):
            col = ladd([s * (log2(wp) - 128), lC(d + dl + 2 * r + s - 1, s) - 128 * s])
            if -col >= need:
                break
        if best is None or s < best['s']:
            best = dict(
                t=t,
                A=A,
                Ab=Ab,
                rho=rho,
                i0=i0,
                s=s,
                wp=wp,
                hi=round(-x, 1),
                ep=round(-log2(left), 1),
                th=round(-log2(th), 1),
                e1=round(-col - need + E, 1),
                L=lst,
            )
    if not best:
        return None
    lv = int(log2(n // strata))
    cb = 32 + 2 * (M + 8) + nb * lv
    M3 = 4 * be + 1 if true3 else (64 if be < 16 else 128)
    P = [5056, 2496, 16 * (5 * M3 - 4)]
    v0 = 16 * (93 + M3)
    if two:
        m = ceil(sqrt(2048 * 4 * be)) + 1
        P = [16 * (5 * m - 4)] * 2
        v0 = 32 * m
    ms = [32 + 1088 + ct + nb * strata - 64, 16 * best['s']] + P + [16 * k0 + v0, 2 * d]
    if six:
        ms = [ms[0], ms[1] + ms[2]] + ms[3:]
    best.update(col=cb, body=sum(ms) + 64 - nb * t + 4 * len(ms) + t * cb, rounds=len(ms))
    cc = 1 + ceil((2 * (M - wide - 1)) / 128)
    mc = sum((y + 64) // 136 + 1 for y in ms)
    best['calls'] = mc + t * (cc + lv) + 5
    best['places'] = 25 * (mc + t * cc + 5) + ceil(2 * nb / 8) * t * lv - 1084 * t // 62 + 2 * t
    return best
