#!/usr/bin/env python3
# search.py pool SOURCE | front SOURCE BLOCKS GROUND | seal SOURCE BLOCKS GROUND MAXBYTES : shapes at 132 bits a round.
# Calls and bytes are exact counts; time is a linear model.
import sys
from math import log2
from functools import lru_cache
from itertools import product
import rounds

cd = lambda a, b: -(-a // b)
st = lambda w: sum(cd(4 + min(124, w - i), 8) for i in range(0, w, 124))


def cost(nb, R, zk, k, lv):  # verifier calls, proof bytes
    J = len(lv) - 1
    m = [nb + 8 - sum(x[0] for x in lv[: l + 1]) for l in range(J + 1)]
    wide = lv[0][0] == 7
    ms = (
        [4 + zk * (R + 10)]
        + ([6] * (nb + 5) + [21, 2295] + [9] * (nb + 4) + [21] if wide else [189] + [6] * (nb + 8 + zk) + [18])
        + [6] * 8
        + [3] * zk
        + [192]
        + [6] * (lv[0][0] + zk)
    )
    c = 1 + 2 + 1 + 3 * wide
    W = 0
    for l, (ka, d, t, g) in enumerate(lv):
        leaf = R + 11 * zk if l == 0 else 3 << ka
        c += t * (leaf // 8 + 1 + d) + cd(t, 16) - 1 + max(0, cd(cd(g + t * d, 64) - 1, 8))
        W += t * (leaf + 4 * d)
        ms += [4, 4] + [6] * lv[l + 1][0] if l < J else [3 * k + 1] + [6] * m[J]
    return c + sum(map(st, ms)), 8 * (W + sum(ms))


# assumed unit costs: a (word+16) of an oracle (hiding leaf: +40), a nonce, a block
P = dict(u=2.68e-6, g=9e-6, blk=0.034)


def work(nb, R, zk, cap, lv):
    return (
        P['u'] * sum((t << d) * ((R + 51 * zk if l == 0 else 3 << ka) + 16) for l, (ka, d, t, g) in enumerate(lv))
        + P['g'] * sum(2 ** x[3] for x in lv)
        + P['blk'] * cap
    )


@lru_cache(None)
def tmin(dim, d, g, T, src, rows, fr, gf=0):  # least number of strata with T bits in every round
    D = dim - 1
    u = src.endswith('*')
    for t in range(4, 1025):
        n = t << d
        if n < dim + 3 or g + t * log2(n / D) / 2 < T:
            continue
        if n >= 1 << 28:
            return
        A = int(n * 2 ** (-(T - g) / t - 1e-7)) + 1
        if A >= n or A * A <= n * D:
            continue
        E = rounds.SRC[src.rstrip('*')](n, D, A)
        if E is None:
            continue
        L = rounds.lst(n, D, A)
        if (rows if u else 1) * E + 2 * L <= 2 ** (192 - T + gf) and L * max(fr, L * dim * 16) <= 2 ** (192 - T):
            return t


def search(nb, R, zk, k0, need, T, src, ksl, d0, G0, dr, G1, al=1, tmax=1024, nmax=1 << 28, gf=0, cf=0):
    out = []
    fr = 2 ** max(31, 3 * (nb - 5) * (k0 == 7))
    for ks in ksl:
        s = sum(ks)
        for ds in product(d0, *[dr] * len(ks)):
            for gs in product(G0, *[G1] * len(ks)):
                blk = need(0)
                for it in range(12):
                    blk = cd(blk, al) * al
                    k = cd(blk << 8 - k0, 1 << s)
                    if k << s > 1 << nb + 8 - k0:
                        break
                    lv = []
                    r = s
                    for ka, d, g in zip((k0,) + ks, ds, gs):
                        if lv:
                            r -= ka
                        lv.append(
                            (
                                ka,
                                d,
                                tmin(k << r, d, g, T, src, cd(R, 2) if not lv else 1 << ka - 1, 0 if lv else fr, gf),
                                g,
                            )
                        )
                    if any(x[2] is None for x in lv) or lv[0][2] > tmax or lv[0][2] << lv[0][1] > nmax:
                        break
                    c, b = cost(nb, R, zk, k, lv)
                    cap = k << s >> 8 - k0
                    b += 8 * cf * (k0 + s + zk)
                    if need(c) <= cap:
                        out.append(
                            (
                                round(work(nb, R, zk, cap, lv) + cf * (k0 + s + zk) * P['g'] * 2**gf),
                                b,
                                c,
                                cap,
                                ','.join(
                                    map(str, [nb, R, 1, zk, 8 * zk, 1 + 256 * gf, k] + [y for x in lv for y in x])
                                ),
                            )
                        )
                        break
                    blk = need(c)
    return out


def pareto(o, i=0, j=1):
    r = []
    m = 1e18
    for x in sorted(o, key=lambda x: (x[i], x[j])):
        if x[j] < m:
            r.append(x)
            m = x[j]
    return r


# base pool and seal shapes
Z0 = work(12, 52, 1, 3968, [(6, 13, 48, 21), (5, 13, 16, 16)])
S0 = work(11, 52, 0, 1984, [(6, 14, 36, 21), (4, 14, 14, 20)])
if __name__ == '__main__':
    if len(sys.argv) < 3:
        for r, acc in (('Johnson', 1368), ('cube root', 1320), ('unique', 1320)):
            for s in rounds.RUNG[r][:2]:
                a = list(map(int, s.split(',')))
                lv = [tuple(a[i : i + 4]) for i in range(7, len(a), 4)]
                c, b = cost(a[0], a[1], a[3], a[6], lv)
                print(r, s, 'calls', c, 'bytes with accumulator', b + acc + 8 * (a[5] > 1) * sum(x[0] for x in lv))
    elif sys.argv[1] == 'pool':  # two or three levels, Pareto in (time, bytes)
        src = sys.argv[2]
        nz = lambda c: max(3968, 372 + 2 * c)
        m = 0
        o = search(
            13, 52, 1, 6, nz, 132, src, [(5,)], range(12, 16), range(17, 23), range(10, 15), range(14, 22), tmax=63
        ) + search(
            13,
            52,
            1,
            6,
            nz,
            132,
            src,
            [(4, 3), (4, 4), (5, 3)],
            range(12, 15),
            range(18, 22),
            range(10, 14),
            range(15, 21),
            tmax=63,
        )
        for x in pareto(o):
            if x[0] > m * 1.035 and x[0] < 1.8 * Z0:
                print(' x%.2f wire %d calls %d blocks %d %s' % (x[0] / Z0, x[1] + 1368, *x[2:]))
                m = x[0]
    elif sys.argv[1] == 'front':  # seals on the Pareto front in (time, bytes)
        src, cap, gf = sys.argv[2], *map(int, sys.argv[3:])
        kw = dict(gf=gf, cf=gf > 0)
        m = 0
        p = search(
            12,
            50,
            0,
            6,
            lambda _: cap,
            132,
            src,
            [(4,), (5,)],
            range(13, 19),
            range(19, 25),
            range(11, 19),
            range(16, 25),
            **kw,
        ) + search(
            12,
            50,
            0,
            6,
            lambda _: cap,
            132,
            src,
            [(3, 3), (4, 3)],
            range(13, 19),
            range(19, 25),
            range(12, 19),
            range(17, 25),
            **kw,
        )
        for x in pareto(p):
            if x[0] > m * 1.1 and x[0] < 8 * S0:
                print(' x%.2f wire %d %s' % (x[0] / S0, x[1] + 1368, x[4]))
                m = x[0]
        x = pareto(p)[-1]
        print(' shortest: x%.2f wire %d %s' % (x[0] / S0, x[1] + 1368, x[4]))
    else:  # least model time of a seal of at most MAXBYTES
        src, cap, gf, mb = sys.argv[2], *map(int, sys.argv[3:])
        kw = dict(gf=gf, cf=gf > 0)
        p = search(
            12,
            50,
            0,
            6,
            lambda _: cap,
            132,
            src,
            [(4,), (5,)],
            range(16, 19),
            range(20, 25),
            range(14, 19),
            range(18, 25),
            **kw,
        ) + search(
            12,
            50,
            0,
            6,
            lambda _: cap,
            132,
            src,
            [(3, 3), (4, 3), (3, 4)],
            range(16, 19),
            (20, 21, 22, 23, 24),
            range(14, 19),
            (18, 20, 22, 23),
            **kw,
        )
        for x in sorted(y for y in p if y[1] + 1368 <= mb)[:3]:
            print(src, cap, gf, 'x%.2f %d %s' % (x[0] / S0, x[1] + 1368, x[4]))
