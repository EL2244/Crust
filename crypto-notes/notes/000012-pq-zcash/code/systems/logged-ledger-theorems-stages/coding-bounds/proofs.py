#!/usr/bin/env python3
"""Group proof, approval proof, merge proof and block proof sized on a chosen coding bound.

The bounds are different guarantees for the same kind of test. A weaker bound needs more openings for the same error.
  unique:  half the distance, Ben-Sasson et al., ePrint 2020/654
  general: cube-root radius for any linear code, Theorem 6.1 of ePrint 2025/2051
  cubic:   after ePrint 2026/2056
and for approval proofs also
  subset:  the count over subsets of columns, as in ePrint 2025/1085
  sharp:   Lemma S3.1 of logged-ledger-theorems-soundness.md
Printed: bytes, hash calls of Check, parameters, round errors and grinding bits. The keys MB, ms, gr, tot and cy
are a cost: a weighted count of the prover's hash calls, table bytes and grinding, with fixed weights. The cost is
used only to rank or cap the sets and is not printed."""

import os
from math import ceil, lgamma, log, log2 as lg
from functools import lru_cache
import folding as L

JOBS = int(os.environ.get('JOBS', os.cpu_count()))
COST = ('MB', 'ms', 'gr', 'tot', 'cy')


def show(x):
    """A set without its cost keys."""
    return x and {k: v for k, v in x.items() if k not in COST}


def cl(x):
    """Hash calls on x bytes."""
    return (ceil(x / 8) * 8) // 136 + 1


def lC(n, j):
    """lg of a binomial coefficient."""
    return (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)


@lru_cache(None)
def rad(reg, k, N):
    """Options (agreement, bad coins on a line, list size)."""
    if reg == 'unique':
        return [((N + k + 1) // 2, N, 1)]
    o = []
    if reg == 'general':
        r = (k - 1) / N
        for e in range(1, 12):
            A = ceil((r + r / 2**e) ** (1 / 3) * N)
            z = (A / N) ** 3
            h = z - r
            if z < 0.9:
                o.append((A, N * (1 - z**0.5) / h + 2 / (h * (z ** (1 / 3) - z**0.5)), L.lst(N, k, A)))
        return o
    for m in (3, 4, 5, 6, 8, 10, 12, 16, 20, 24, 32, 48, 64, 96, 128):
        A, E = L.cnt(k, N, m)
        if A < 0.9 * N:
            o.append((A, E, L.lst(N, k, A)))
    return o


def tops(N, t):
    """Width of the top layer sent whole."""
    return min((t * lg(N / x) + 64 * x / 136, x) for x in (32, 64, 128, 256, 512) if x >= t)[1]


def leaf(K, reg, b=16, Ns=(16384, 32768, 65536), mus=(2, 4, 8, 16)):
    """Group proof of capacity K: six rounds, eps_1 <= 2^-111.5 and eps_6 <= 2^-111.5 (20 grinding bits each)."""
    best = None
    m = (64, 32, 4 * (1 + K // 32) + 1)
    y = b // 8
    for mu in mus:
        g = ceil((91 * K // 32 + 12) * 4 * 16 / mu / b)
        wide = ceil(128 * 17 / (b * (mu - 1)))
        for N in Ns:
            for tp in range(4, 120):
                k0 = 1604 + tp
                k = mu * k0
                if 3 * k > 2 * N:
                    break
                c = [(ceil(111.5 / lg(N / (A - 1))), A, E, l) for A, E, l in rad(reg, k, N) if A >= k + 128 * mu]
                c = [x for x in c if mu * (tp - 1) < x[0] <= mu * tp and 8 * x[3] * 2.0**-128 < 2**-111.6]
                for t, A, E, l in c:
                    s = ceil((lg(E) - lg(2**-111.5 - 8 * l * 2.0**-128)) / b)
                    st = tops(N, t)
                    lv = int(lg(N // st))
                    c0 = 32 + y * (wide + 2 + s)
                    P = [16 * (5 * x - 4) for x in m]
                    ms = [y * s * k + P[0], P[1], P[2], 16 * k0 + 16 * sum(x - 1 for x in m), y * (k + 128 * mu)]
                    B = 464 + sum(ms) + 24 + t * (c0 + y * g + 64 * lv) + 64 * (st - t)
                    C = (
                        t * (cl(8 * ceil(c0 / 8) + 8 * ceil(y * g / 8)) + lv)
                        + cl(64 * st + 112)
                        + cl(512)
                        + sum(cl(32 + x) + 1 for x in ms)
                        + 18
                    )
                    e1 = -lg(E * 2.0 ** (-b * s) + 8 * l * 2.0**-128)
                    x = dict(
                        B=B,
                        C=C,
                        mu=mu,
                        N=N,
                        t=t,
                        s=s,
                        A=A,
                        k=k,
                        L=l,
                        MB=round(N * (c0 + y * g) / 1e6),
                        e=(round(e1, 1), 119.7, 120.7, round(128 - lg(5 * (m[2] - 1)), 1), round(128 - lg(k0), 1)),
                    )
                    if x['MB'] <= 250 and (not best or x['B'] < best['B']):
                        best = x
    return best


@lru_cache(None)
def cov(S, w, l, a):
    """-lg of the largest chance that l points in distinct strata lie in an a-set."""
    q, r = divmod(a, S)
    x = [
        lC(r, i) + lC(S - r, l - i) + i * lg((q + 1) / w) + ((l - i) * lg(q / w) if l > i else 0)
        for i in range(max(0, l - S + r), min(l, r) + 1)
        if q or l == i
    ]
    if not x:
        return 999
    m = max(x)
    return lC(S, l) - m - lg(sum(2 ** (y - m) for y in x))


def ap(S, lv, l, k, eta, s):
    """Approval proof at a set: bytes B and calls C; cy is the cost."""
    N = S << lv
    d = k + l - 1
    A = d + k + 1
    ru = ceil((k * ceil(1088 / k) + 272 * s) / k)
    nb = ceil((2112 + 8 * s) / k)
    rows = ru + nb + 8
    R = 2 * eta * (d + 1)
    col = 32 + 2 * (rows + 8 + eta)
    B = 32 + R + 528 * s + 16 * (A - 1) + l * (32 + 2 * rows + 64 * lv) + 64 * (S - l)
    C = l * (cl(col) + lv) + cl(64 * S + 112) + 1 + cl(32 + R + 544 * s + 16 * (4 * s - 1)) + cl(32 + 16 * A) + 2
    w = rows + 8 + eta
    ps = N * cl(col) + N - S + cl(64 * S)
    tr = 19.5 * ps / 4087 + 8.9 * N * w * lg(d + 1) / (1024 * 177 * lg(69))
    cy = (
        2
        * (6.3 + 3.6 + tr + 3.1 * eta * rows * (d + 1) / (26 * 143 * 69) + 8.1 * s / 4 + 19.3 * rows * A / (143 * 101))
        + 23.9
        + 17.2 * (tr * l / S) / (28.4 * 37 / 64)
    )
    return dict(B=B, C=C, cy=round(cy), set=(S, lv, l, k, eta, s), N=N, n1=k * nb, d=d, A=A)


def appr(reg, lam=125.4, cap=9e9):
    """Smallest approval proof at lam bits with cost cy at most cap."""
    best = None
    for k in (16, 32, 64, 128, 256, 512):
        for lv in range(0, 8):
            for S in (32, 48, 64, 96, 128, 160, 192, 256, 320, 384, 512, 640, 768, 1024):
                N = S << lv
                if N > 16384 or N < 256:
                    continue
                for l in range(20, min(S, 330) + 1):
                    d = k + l - 1
                    A0 = d + k + 1
                    if A0 > 0.9 * N:
                        break
                    if reg in ('subset', 'sharp'):
                        c = [(a, 0, 0) for a in range(A0, A0 + 30, 1)]
                    else:
                        c = [x for x in rad(reg, d + 1, N) if x[0] >= A0]
                    c = [x for x in c if cov(S, 1 << lv, l, x[0] - 1) >= lam]
                    for a, E, li in c:
                        if reg in ('subset', 'sharp'):
                            E = lC(N, d + 2) - (reg == 'sharp') * max(0, lC(a, d + 1) - lg(d + 2))
                            li = lC(N, d + 1) - lC(a, d + 1)
                        else:
                            E, li = lg(E), lg(li)
                        eta = ceil((E + lam + 0.1) / 16)
                        s = ceil((li + lam + 4) / (125 - lg(2 * (2144 + k) + 6)))
                        x = ap(S, lv, l, k, eta, s)
                        x['a'] = a
                        x['e'] = (
                            round(-lg(2 ** (E - 16 * eta) + 2 ** (li - s * (125 - lg(2 * x['n1'] + 6)))), 1),
                            round(128 - lg(2 * s - 2), 1),
                            round(cov(S, 1 << lv, l, a - 1), 1),
                        )
                        if x['e'][1] >= lam and x['cy'] <= cap and (not best or x['B'] < best['B']):
                            best = x
                    if c:
                        break
    return best


def nd(cb, k1, j, mu, N, t, gB, M=245, k=1640, y=2):
    """Merge proof with cb slots on a grid k1 x (4j+3); gB bytes of message 2. MB and ms are the cost."""
    kk = mu * k
    m2 = 4 * j + 3
    col = ceil(cb * (4 * j * k1 + 128) / mu / 8)
    st = tops(N, t)
    lv = int(lg(N // st))
    p1 = 5 * k1 - 4
    p2 = 5 * m2 - 4
    if cb > 1:
        ms = [
            gB,
            16 * (cb * p1 + k1),
            16 * (cb * p2 + 2 * m2 - 1),
            16 * cb * (2 * M - 1),
            16 * (6 * cb - 4),
            16 * k,
            y * (kk + 128 * mu),
        ]
    else:
        ms = [gB, 16 * (p1 + k1), 16 * p2, 16 * (2 * M - 3 + k), y * (kk + 128 * mu)]
    mb = N * col / 1e6
    return dict(
        C=t * (cl(col) + lv) + cl(64 * st) + sum(map(cl, ms)),
        B=t * (col + 64 * lv) + 64 * (st - t) + sum(ms),
        MB=round(mb + 0.021 * cb * k1 * j),
        ms=round(0.447 * mb + 0.0108 * cb * k1 * j),
        cb=cb,
        k1=k1,
        j=j,
        mu=mu,
        N=N,
        t=t,
    )


def merge(reg, cb, child, bl=20, self_=1, key='ms', b=16, Ns=(8192, 16384, 32768, 65536), b1=20, k1s=(64, 128, 256)):
    """Best merge proof by key: round 1 and the last at 132.5 bits with b1 and bl grinding bits; room >= child and,
    if self_, room for its own Check at root depth 8."""
    best = None
    r = 8 if cb > 1 else 6
    for mu in (1, 2, 4, 8, 16):
        kk = 1640 * mu
        for N in Ns:
            if 3 * kk > 2 * N:
                continue
            for A, E, l in rad(reg, kk, N):
                if A < kk + 128 * mu:
                    continue
                t = ceil((132.5 - bl) / lg(N / (A - 1)))
                s = ceil((lg(E) + 132.5 - b1) / b)
                if t > 512:
                    continue
                for k1 in k1s:
                    for j in range(ceil(child / k1), 40000 // k1):
                        x = nd(cb, k1, j, mu, N, t, b // 8 * s * kk, y=b // 8)
                        if not self_ or x['C'] + 8 * r <= k1 * j:
                            e = [
                                b * s - lg(E),
                                128 - lg(3),
                                128 - lg(5 * (k1 - 1)),
                                128 - lg(5 * (4 * j + 2)),
                                128 - lg(488),
                                128 - lg(4 * max(cb - 1, 1)),
                                128 - lg(1640),
                                t * lg(N / (A - 1)),
                            ]
                            bb = [max(8, ceil(132.3 - z)) for z in e]
                            bb[1] = 20 if cb > 2 else 19
                            x.update(
                                s=s,
                                A=A,
                                room=k1 * j,
                                e=[round(z, 1) for z in e],
                                b=bb,
                                gr=round(27e-6 * sum(2**z for z in bb)),
                            )
                            x['tot'] = x['ms'] + x['gr']
                            if not best or (x[key], x['tot']) < (best[key], best['tot']):
                                best = x
                            break
    return best


WD = {'unique': (16, 20), 'general': (20,), 'cubic': (20,)}  # bytes a challenge word
RG = tuple(WD)


def block(a):
    """Block proof: front plus folded opening on 200 B a call. Picks the least bytes + LM x cost.
    Returns (a, bytes, word bytes, levels (R, k, N, A, t, grinding bits at folds, grinding bits at queries))."""
    reg, J, lam, bat = a
    l = ceil(lg(J))
    fr = 16 * (48 + 2 * l + 8 * (2 * l + 22) + 7) + 3 + (25 + l + 8 * (l + 10) + 21) * 2.54 / 8 + 1100 * bat
    LM = 2 if J < 5000 else 0.7
    o = []
    for wd in WD[reg]:
        for R in (4, 5, 6, 7, 8):
            k = ceil(50 * J / 2**R)
            u = L.up(reg, k, 5, lam, 32, wd)
            for N in [int(k * 2 ** (i / 2)) for i in range(2, 26)]:
                if N << R > 2**35:
                    break
                o += [
                    (x[1] + y[1] + LM * (x[0] + y[0]), x[1] + y[1] + fr, x[0] + y[0], wd, x[2] + y[2])
                    for x in L.lev(reg, k, N, R, 4 << R, lam, 32, wd, 1)
                    for y in u
                ]
    x = min(o)
    return a, round(x[1]), x[3], [z[:7] for z in x[4]]


def tree(m, c):
    """(merge proofs, shared roots) of a tree merging m items c at a time."""
    n = r = 0
    while m > 1:
        k = m // c + (m % c > 1)
        m = k + (m % c == 1)
        n += k
        r += 1 + (k - 1) // 256
    return n, r


if __name__ == '__main__':
    from multiprocessing import Pool

    print(
        'design sets: approval proof',
        show(ap(64, 4, 37, 32, 26, 4)),
        cov(64, 16, 37, 100),
        'merge proof',
        show(nd(4, 64, 31, 2, 65536, 32, 4 * (3280 + 696))),
        show(nd(4, 64, 35, 2, 65536, 32, 4 * 3976)),
        show(nd(1, 64, 31, 1, 65536, 23, 8 * (1640 + 194))),
    )
    for r in RG:
        for K in (128, 256, 512):
            print('group proof', r, K, show(leaf(K, r)))
    J = [
        ('sharp', 200),
        ('subset', 200),
        ('unique', 9e9),
        ('general', 9e9),
        ('general', 400),
        ('cubic', 400),
        ('cubic', 260),
        ('cubic', 9e9),
    ]  # bound, cap on the cost
    with Pool(JOBS) as p:
        A = p.starmap(appr, [(r, 125.4, c) for r, c in J])
    for (r, c), x in zip(J, A):
        print('approval proof', r, show(x))
