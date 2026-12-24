# Exact certificates for commitment parameters, then bytes and hash calls of the flat argument.
import os, sys
from math import comb, log2, lgamma, log, ceil
from functools import lru_cache


def lg(x):
    s = max(0, x.bit_length() - 60)
    return log2(x >> s) + s


def eps_bits(n, k, w, Qb, rho, As):
    r = rho - 1
    A = k + 2 * r + 1
    return lg(comb(As - rho, k + r) << (Qb * rho)) - lg(w**rho * comb(n, A))


def range_bits(n, t, extra):
    # grinding from range checks: read extra bits beyond the least, keep values below a multiple of the stratum's size
    s = n // t
    top = 1 << ((s - 1).bit_length() + extra)
    return round(t * log2(top / (top // s * s)), 1)


def cert(name, L, Qb, c, k, mu, w, t, lam, gr, mask=True):
    wp = w + 2 * c if mask else w
    rho = 1
    while True:
        r = rho - 1
        As = max(k + 3 * r, k + 2 * r + 1)
        a = max(As, k + c * mu - 1 + r) - 1
        n = ceil(a * 2 ** ((lam - gr) / t) / t) * t
        while a**t << (lam - gr) > n**t:
            n += t
        A = k + 2 * r + 1
        if rho > k:
            print(name, 'none')
            return
        if rho * Qb > lam and (wp**rho * comb(n, A) << lam) <= (comb(As - rho, k + r) << (Qb * rho)):
            break
        rho += 1
    assert n <= 2**L and k % mu == 0
    leaf = (w * L + (Qb + 2 * c * L if mask else 0)) / 8
    print(
        name,
        dict(
            L=L,
            Q=Qb,
            c=c,
            k=k,
            mu=mu,
            w=w,
            t=t,
            n=n,
            rho=rho,
            a=a,
            eps=round(eps_bits(n, k, wp, Qb, rho, As), 2),
            q=round(t * log2(n / a), 2),
            bits=round(log2(n / a), 2),
            gap=round(log2(a / k), 2),
            john=round(log2(n / k) / 2, 2),
            seedB=2 * rho * Qb // 8,
            fullB=wp * rho * Qb // 8,
            gB=(k + r) * Qb // 8,
            g2B=(k + c * mu - 1) * L // 8,
            hB=k // mu * c * L // 8,
            zeta_grind=ceil(lam + log2(k // mu + r - 1) - (c * L - 1)),
            range_grind=(range_bits(n, t, 0), range_bits(n, t, 1)),
            mults=t * rho * wp,
            MB=round(n * leaf / 1e6),
        ),
    )


def lC(n, a):
    return (lgamma(n + 1) - lgamma(a + 1) - lgamma(n - a + 1)) / log(2)


def RHO(n, k, den, lam):
    f = lambda p: p * den - lC(n, k + 2 * p - 1) + lC(max(k + 3 * p - 3, k + 2 * p - 1) - p, k + p - 1) >= lam + 0.01
    hi = min(2 * k, int((n / 2 - k) / 4))
    lo = 1
    if hi < 1 or not f(hi):
        return None
    while lo < hi:
        m = (lo + hi) // 2
        if f(m):
            hi = m
        else:
            lo = m + 1
    return lo


def fac(m):
    o = []
    p = 2
    while m > 1:
        while m % p == 0:
            o.append(p)
            m //= p
        p += 1
    return o


def ev(nu, t, h, L, e, c, mu2, H, Bw, lam, dig):
    tgt = lam + 0.5
    n = t << h
    mu = 1 << mu2
    k = mu * H
    kap = c * L
    Qb = e * L
    w = ceil(2**nu / (k * L))
    leaf = ceil(w * L / 512)
    bf = w * (ceil(log2(k)) / 2 + 1)
    nd = 1 if dig == 256 else 2
    if n * (leaf + nd + bf / 32) > 2 ** (Bw - 1):
        return
    rho = RHO(n, k, Qb - log2(w), tgt)
    if not rho:
        return
    r = rho - 1
    a = max(k + 3 * r, k + 2 * r + 1, k + c * mu - 1 + r) - 1
    rw = ceil(log2(w))
    fs = fac(L)
    errs = [log2(nu)] + [1] * (nu + 1 + rw + mu2) + [log2(x - 1) for x in fs] + [log2(H + r - 1) + 1]
    g = [max(0, ceil(tgt + x - kap)) for x in errs]
    alg = sum(2.0**x for x in g)
    bud = 2.0 ** (Bw - 1)
    if 4.61 * alg > bud / 4:
        return
    gq = max(0, tgt - t * log2(n / a))
    if 4.61 * (alg + 2**gq) > bud:
        return
    non = sum(x + 6 for x in g if x) + ceil(gq) + 6
    msgs = [2] * (nu + 1 + rw + mu2) + [x - 1 for x in fs] + [H]
    poly = (k + r) * Qb + (k + c * mu - 1) * L + H * kap
    bits = poly + t * w * L + (t * h + 1) * dig + (sum(msgs) - H) * kap + non
    calls = (
        t * (leaf + h * nd)
        + (t - 1) * nd
        + 2
        + ceil(2 * rho * Qb / 512)
        + ceil((k + r) * Qb / 512)
        + ceil((k + c * mu - 1) * L / 512)
        + sum(ceil(x * kap / 512) for x in msgs)
        + ceil(nu * kap / 512)
        + 1
    )
    return (
        bits,
        calls,
        dict(
            nu=nu,
            t=t,
            h=h,
            L=L,
            e=e,
            c=c,
            k=k,
            mu=mu,
            w=w,
            rho=rho,
            a=a,
            gq=round(gq, 1),
            galg=max(g),
            poly=poly // 8,
            col=t * w * L // 8,
            path=(t * h + 1) * dig // 8,
            tot=ceil(bits / 8),
            calls=calls,
            seedcalls=ceil(2 * rho * Qb / 512),
            gap=round(log2(a / k), 2),
            ratio=round(2 * log2(n / a) / log2(n / k), 2),
            GB=round(n * w * L / 8e9, 2),
            mults=t * rho * w,
        ),
    )


def opt(a):
    nu, Bw, lam, dig, key = a
    best = None
    for h in range(max(8, Bw - 19), Bw - 3):
        for t in range(3, 45):
            ln = log2(t << h)
            if t * (ln - 6) < lam - Bw or t * (ln - 13.5) > lam:
                continue
            for L in range(ceil(ln), ceil(ln) + 8):
                for c in range(2, 18):
                    if not lam - Bw + 12 <= c * L <= lam + L:
                        continue
                    for e in (2, 3):
                        for mu2 in (3, 4, 5, 6):
                            for H in sorted({int(4 * 1.09**i) for i in range(36)}):
                                k = H << mu2
                                if (
                                    t * log2((t << h) / k / 1.2) < lam - Bw + 3
                                    or t * log2((t << h) / k / 2.6) > lam - 8
                                ):
                                    continue
                                if best and key == 0 and k * L * (e + 1) + t * 2**nu / k + t * h * dig > best[0]:
                                    continue
                                if best and key == 1 and (k * L * (e + 1) + t * 2**nu / k) / 512 + t * h > best[1]:
                                    continue
                                x = ev(nu, t, h, L, e, c, mu2, H, Bw, lam, dig)
                                if x and (best is None or x[key] < best[key]):
                                    best = x
    d = best[2]
    n = d['t'] << d['h']
    r = d['rho'] - 1
    d['eps'] = round(eps_bits(n, d['k'], d['w'], d['e'] * d['L'], d['rho'], d['k'] + 3 * r), 2)
    return a, d


if __name__ == '__main__':
    # level 153 leaves 128 bits after a union bound over 2^25 steps
    cert('one input', 32, 64, 4, 414, 18, 203, 13, 128, 20)
    cert('two inputs', 32, 64, 4, 945, 27, 236, 15, 128, 20)
    cert('two inputs+1000', 32, 64, 4, 1188, 27, 283, 16, 128, 20)
    cert('two inputs,153', 20, 80, 8, 1150, 25, 418, 19, 153, 20)
    cert('two+1000,153', 20, 80, 8, 1647, 27, 469, 21, 153, 20)
    cert('one input 64 MiB', 16, 64, 8, 486, 18, 364, 17, 128, 20)
    cert('one input 1 GiB', 32, 64, 4, 342, 18, 232, 11, 128, 20)
    cert('P2 one', 32, 64, 8, 1175, 25, 184, 33, 256, 20)
    cert('P2 two', 32, 64, 8, 1944, 27, 295, 41, 256, 20)
    for Q in (64, 96, 128, 256):
        cert('Q sweep', 32, Q, 4, 414, 18, 203, 13, 128, 20)
    sys.stdout.flush()
    from multiprocessing import Pool

    J = (
        [(nu, B, 128, 256, 0) for B in (26, 32) for nu in (17, 20, 22, 23, 24, 25, 26)]
        + [(nu, 32, 256, 384, 0) for nu in (20, 22, 25)]
        + [(nu, B, 128, 256, 1) for B in (26, 32) for nu in (20, 22, 25)]
    )
    with Pool(int(os.environ.get('JOBS', 1))) as p:
        for x in p.imap(opt, J):
            print(x, flush=True)
