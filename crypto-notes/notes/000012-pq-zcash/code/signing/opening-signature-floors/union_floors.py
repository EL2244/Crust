# Calls to check a union (Theorem 6): a search in double precision. value_array.c tunes the shares and exponents.
# An entry is obtained when its slack (first figure) is positive. Its parameters go to unions.json, for
# check_entries.py.
import os, json
import ctypes, math, numpy as np
from functools import lru_cache
from scipy.stats import binom
from scipy.special import logsumexp
from multiprocessing import Pool
from inequalities import theta

L = math.log2
lib = ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)), 'value_array.so'))
D = ctypes.c_double
n = 8191
tau = 0.08
g = np.concatenate([np.arange(0, 16, 0.002), np.arange(16, 512.01, 0.25)])
w = lambda i, a: np.maximum(0, np.log2(a * 2.0 ** (-i) + 1 - a) / a + i - 1e-12)


def kap(l, bp, sg, m):
    K = [l]
    for _ in range(m):
        K.append(K[-1] + bp + 0.006 + min(0, L(sg / K[-1])))
    return K


def xq(z):
    h = 2e-4
    M = 15000
    t = np.arange(M + 1) * h
    F = np.fft.rfft
    P = np.ones(M + 1, complex)
    for s in z[:-1]:
        c = np.zeros(2 * M)
        c[1 : M + 1] = np.exp(-t[:-1] / s) - np.exp(-t[1:] / s)
        P = P * F(c)
    c = np.zeros(2 * M)
    c[1 : M + 1] = np.diff(np.minimum(1, t / z[-1]))
    P = P * F(c)
    cd = np.cumsum(np.fft.irfft(P, 2 * M))
    return h * np.argmax(1 - cd <= tau - 1e-6) + 1e-4


@lru_cache(None)
def val(q, m, l, bp, sg, Lam):
    o = (ctypes.c_double * 200)()
    lib.opt(q, m, D(l), D(bp), D(sg), D(Lam), D(tau), D(10), o)
    z = np.round(np.array(o[3 : 4 + m]) / sum(o[3 : 4 + m]), 5)
    z[m] = round(1 - z[:m].sum(), 5)
    a = [round(x, 3) for x in o[90 : 90 + m]]
    K = kap(l, bp, sg, m)
    G = g[g <= sg]
    lv = [L(z[m]) - sg * j for j in range(q + 1)]
    v = [2.0**x if x > -1000 else 0.0 for x in lv]
    for i in range(m - 1, -1, -1):
        W = w(G[:-1], a[i])
        nn = [v[0] + z[i]]
        for j in range(1, q + 1):
            f = max(0, L(v[j - 1]) + Lam + L(m * q) + 10) if v[j - 1] > 0 else 0
            r = np.minimum(1, j * W / (K[i] + f / a[i]))
            nn.append(
                min(
                    nn[-1],
                    v[j]
                    + np.min(z[i] * 2.0 ** (-np.minimum(1000, j * G[1:])) * (j * G[1:] < 1000) + r * (v[j - 1] - v[j])),
                )
            )
        v = nn
    return (-L(v[q]) if v[q] > 0 else 9999), K[m], round(float(xq(z)), 4), [float(x) for x in z], a


@lru_cache(None)
def ent(kp, tl, dv):
    be = 2.0**-kp
    al = be / 2
    O = int(n / be)
    while binom.sf(n, O, be) > tl:
        O -= 1
    s0 = int(binom.ppf(tl, O, al))
    g0 = max(2 * s0, int(binom.ppf(tl, O, be))) if be < 0.5 else 2 * s0
    loss = binom.sf(n, O, be) + 2 * binom.cdf(s0 - 1, O, al) + (binom.cdf(g0 - 1, O, be) if be < 0.5 else 0)
    k = lambda p, lo, OO, hi=n: -logsumexp(
        np.arange(lo, hi + 1) * math.log(p) + (OO - np.arange(lo, hi + 1)) * math.log(1 - p)
    ) / math.log(2)
    s1 = n
    if dv:
        ki = k(al, s0, O)
    else:
        s1 = int(binom.isf(tl, O, al))
        loss += 2 * binom.sf(s1, O, al)
        ki = k(al / (1 - al), s0, O - s1, s1)
    return ki, k(be, g0, O), loss, O, s0, s1, g0


def cell(a):
    nm, lN, qs, kps, kw = a
    l = kw.get('l', 256)
    b = kw.get('b', 768)
    sg = kw.get('sg', 256)
    dv = kw.get('dv', 1)
    lam = kw.get('lam', 128)
    gam = kw.get('gam', 0.003)
    N = 2.0**lN
    qP = max(2 * N, 2.0 ** kw.get('lqP', 0))
    r3 = 3 * N + qP + 64
    best = (-99,)
    for kp in kps:
        be = 2.0**-kp
        al = be / 2
        th, x = theta(al, be)
        for tl in (0.002, 0.004, 0.008):
            ki, ko, loss, O, s0, s1, g0 = ent(kp, tl, dv)
            for ls in (-3.5, -3, -2.5, -2):
                for lf in (-3.5, -3, -2.5, -2, -1.5):
                    lT = lam + ls
                    T = 2.0**lT
                    lR = lT + lf - lN
                    gg = 2 ** (lN + th * (L(th / math.e) - lR))
                    ov = 2 ** (lN + 0.38 * (L(0.38 / math.e) - lR)) * dv
                    de = math.exp(-10) + 787 * N * 2 ** (-lR / 2)
                    p0 = 1 - 2 * gg - ov - loss - 3 * de
                    if p0 < 0.1:
                        continue
                    top = 1 - tau - (gam + 0.004) / p0
                    t2 = 2.0**ls + 2.0 ** (2 * lT - min(l, 256) if l < 384 or sg < 384 else 2 * lT - 384)
                    if top <= t2:
                        continue
                    tot = 0
                    inf = []
                    cert = []
                    for i, q in enumerate(qs):
                        kk = ki if i < 2 else ko
                        r = r3 if dv or i == 2 else r3 - N
                        bi = (1e99,)
                        Lam = math.ceil(2 * (lam - 1.5 - L(r))) / 2 + 0.5
                        for s in (lam - 12, lam - 11):
                            Ks = kap(l, b - s, sg, 78)
                            lK = L(T * (1 - 2**lf) / r)
                            m0 = max([j for j in range(79) if Ks[j] <= kk - (Lam - 4) - lK - 12], default=0)
                            for m in (m0 + 1, m0, m0 - 1):
                                if m < 1 or m > 78 or Ks[m] > kk - 60 - lK - 12:
                                    continue
                                rest = T - 2 ** (lT + lf) - m * 2.0**s - 2.0**17 * N * r
                                if rest <= 0:
                                    continue
                                lv, Km, xx, z, aa = val(q, m, l, b - s, sg, Lam)
                                K = rest / (xx * r) * (1 - 1e-9)
                                sl = kk - L(K) - lv - 12 - Km
                                if sl >= 0 and lv <= Lam <= 128 and L(m) + 2 * lN + s - b + Lam <= -20:
                                    bi = min(
                                        bi,
                                        (
                                            1.001 * 2**lv / (p0 * K),
                                            s,
                                            m,
                                            round(lv, 2),
                                            round(float(xx), 4),
                                            round(float(L(K)), 2),
                                            round(float(sl), 1),
                                            Lam,
                                            dict(
                                                q=q,
                                                s=s,
                                                m=m,
                                                Lambda=str(Lam),
                                                x=str(xx),
                                                last=int(K * z[m]),
                                                zeta=list(map(str, z)),
                                                a=list(map(str, aa)),
                                            ),
                                        ),
                                    )
                                    break
                        tot += bi[0]
                        inf.append(bi[1:-1])
                        cert.append(bi[-1])
                    new = (
                        round(L((top / t2 - 1) / tot), 2),
                        round(L((top / 2.0**ls - 1) / tot), 2),
                        round(float(top / (1 + tot)), 4),
                        round(t2, 4),
                        kp,
                        th,
                        x,
                        tl,
                        ls,
                        lf,
                        round(gg, 4),
                        round(float(p0), 4),
                        int(ki),
                        int(ko),
                        O,
                        s0,
                        s1,
                        g0,
                        inf,
                    )
                    if new > best:
                        best = new
                        out = dict(
                            row=nm,
                            logN=lN,
                            calls=sum(qs) + 3,
                            ell=l,
                            b=b,
                            sigma=sg,
                            disjoint=not dv,
                            security=lam,
                            gamma=str(gam),
                            qPV=int(qP) + 64,
                            log_inv_beta=str(kp),
                            hc=[str(x), str(th)],
                            hc_halves=['0.3', '0.38'],
                            O=O,
                            half_min=s0,
                            half_max=s1,
                            union_min=g0,
                            T=int(T),
                            R=int(2.0**lR),
                            tau=str(tau),
                            settings=cert,
                        )
    return ' '.join(map(str, (nm, lN, sum(qs) + len(qs), qs, best))), (out if best[0] > 0 else None)


rg = lambda c, d=2: tuple(c + i / 64 for i in range(-2 * d, 2 * d + 1, 2))
C = {13: 3.46875, 15: 2.75, 17: 2.1875, 18: 1.96875, 20: 1.59375, 22: 1.3125, 23: 1.1875, 24: 1.0, 25: 0.9375}
J = []


def row(nm, kw, cells, sh=0, d=2):
    for lN, qss in cells.items():
        for qs in qss:
            J.append((nm, lN, qs, rg(C[lN] + sh, d), kw))


row(
    'main',
    {},
    {
        24: [(16, 16, 16), (16, 16, 17)],
        23: [(16, 16, 17)],
        22: [(16, 16, 17)],
        20: [(17, 16, 17)],
        18: [(17, 17, 18)],
        17: [(17, 17, 18), (17, 17, 19), (18, 17, 18)],
        15: [(18, 18, 19)],
        13: [(19, 18, 20)],
        25: [(15, 15, 16), (16, 15, 16)],
    },
)
row(
    'disjoint',
    dict(dv=0),
    {
        24: [(15, 15, 16)],
        23: [(15, 15, 17)],
        22: [(16, 16, 17)],
        20: [(16, 16, 18)],
        18: [(17, 17, 18)],
        17: [(17, 17, 18), (17, 17, 19)],
        15: [(18, 18, 19)],
        13: [(19, 18, 20)],
    },
    sh=0.03125,
    d=3,
)
row(
    'b896',
    dict(b=896, sg=512),
    {
        24: [(15, 14, 15)],
        23: [(15, 15, 16), (15, 15, 15)],
        22: [(15, 15, 16)],
        20: [(16, 16, 16)],
        18: [(16, 16, 17)],
        17: [(17, 16, 17), (17, 17, 17)],
        15: [(17, 17, 18), (17, 17, 19)],
        13: [(18, 18, 19)],
    },
    d=3,
)
row(
    'P2',
    dict(l=384, b=1152, sg=384),
    {
        24: [(12, 12, 14), (13, 12, 14), (13, 13, 14)],
        23: [(13, 13, 14), (13, 13, 15)],
        22: [(13, 13, 14), (13, 13, 15), (14, 13, 15)],
        20: [(14, 14, 15), (14, 14, 16), (14, 13, 15)],
        18: [(15, 15, 16), (15, 14, 16)],
        17: [(15, 15, 16), (15, 15, 17)],
        15: [(16, 16, 17), (16, 15, 17)],
        13: [(17, 17, 18), (17, 16, 18), (16, 16, 18)],
    },
    d=4,
)
row(
    'l8192',
    dict(l=8192),
    {24: [(7, 7, 12)], 22: [(9, 9, 13)], 20: [(11, 11, 14)], 18: [(12, 12, 15)], 13: [(15, 15, 16)]},
    sh=0.125,
    d=5,
)
row('qP26', dict(lqP=26), {24: [(16, 16, 16)]})
row('l320', dict(l=320), {24: [(16, 16, 16)]})
row('gam.1', dict(gam=0.1), {24: [(16, 16, 16)]})
row('addr', dict(b=792), {24: [(16, 15, 16), (16, 16, 16)]}, sh=0.09375)
row('lam127', dict(lam=127), {24: [(16, 15, 16), (16, 16, 16)]})
if __name__ == '__main__':
    print(
        'row, log N, calls, (q1,q2,q3), (slack with birthday term, slack, adv, target, log 1/beta, theta, xi, size tail, log T - lambda, log RN/T, g, p0, k1, k3, O, sizes, settings (s, m, log 1/v0, x, log K, budget slack, Lambda))'
    )
    best = {}
    with Pool() as p:
        for r, c in p.imap(cell, J):
            print(r, flush=True)
            if c and c['calls'] > best.get((c['row'], c['logN']), {'calls': 0})['calls']:
                best[c['row'], c['logN']] = c
    with open('unions.json', 'w') as f:
        f.write('[\n' + ',\n'.join(json.dumps(c) for c in best.values()) + '\n]\n')
