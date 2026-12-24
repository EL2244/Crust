#!/usr/bin/env python3
# closing.py unique|mixed pool ; closing.py unique|mixed rest CALLS BLOCKS : shapes that close the recursion at half the
# distance or at the cube-root radius.
# pool: step shapes; rest: seal, wide and middle shapes over a step of CALLS calls and BLOCKS blocks.
import sys
from search import *

src = sys.argv[1]
T = 132
LOW = 4 if src == 'unique' else 8


def lvl(dim, leaf, lw, dr, G, tm, nm, fr):  # Pareto options of one level: (model time, calls, (d,t,g))
    o = []
    for d in dr:
        for g in G:
            t = tmin(dim, d, g, T, src, 1, fr)
            if t and t <= tm and t << d <= nm:
                o.append((P['u'] * (t << d) * (lw + 16) + P['g'] * 2**g, t * (leaf // 8 + 1 + d), (d, t, g)))
    return pareto(o)


def fam(nb, R, zk, k0, need, ksl, d0, G0, G1, al=1, tm=256, nm=1 << 24, km=10**9, lo=0):
    out = []
    fr = 2 ** max(31, 3 * (nb - 5) * (k0 == 7))
    for ks in ksl:
        s = sum(ks)
        step = max(al, cd(1 << s, 1 << 8 - k0), 64)
        seen = set()
        for cap in range(cd(max(need(0), lo), step) * step, (1 << nb) + 1, step):
            k = cap << 8 - k0 >> s
            if k > km or k < 8:
                continue
            L = [lvl(k << s, R + 11 * zk, R + 51 * zk, d0, G0, tm, nm, fr)]
            r = s
            for ka in ks:
                r -= ka
                L.append(lvl(k << r, 3 << ka, 3 << ka, range(LOW, 17), G1, tm, 1 << 24, 0))
            cur = [(0, 0, [])]
            for l in L:
                cur = pareto([(a[0] + b[0], a[1] + b[1], a[2] + [b[2]]) for a in cur for b in l])
            for x in cur:
                key = tuple((y[0], y[2]) for y in x[2])
                if key in seen:
                    continue
                lv = [(a,) + b for a, b in zip((k0,) + ks, x[2])]
                c, b = cost(nb, R, zk, k, lv)
                if need(c) <= cap:
                    seen.add(key)
                    out.append(
                        (
                            round(work(nb, R, zk, cap, lv)),
                            b,
                            c,
                            cap,
                            ','.join(map(str, [nb, R, 1, zk, 8 * zk, 1, k] + [y for z in lv for y in z])),
                        )
                    )
            if al == 1 and need(0) == need(1):
                break
    return out


if sys.argv[2] == 'pool':
    z0 = Z0
    K = [(4,), (5,)] + [x for x in product((2, 3, 4, 5), repeat=2) if 5 <= sum(x) <= 8]
    for k0, R in ((6, 52), (5, 26)):
        zb = 64 if k0 == 6 else 0
        o = []
        for nb in (13, 14):
            o += fam(
                nb,
                R,
                1,
                k0,
                lambda c: 374 + zb + 2 * c,
                K + ([(3, 3, 3), (4, 3, 2)] if k0 == 5 else []),
                range(9, 16),
                (17, 19, 20, 21, 22),
                (14, 16, 18, 19, 20, 21),
                lo=4096 << nb - 13,
            )
        for nm, f in (
            ('any', lambda y: 1),
            ('last message <= 2048 words', lambda y: int(y[4].split(',')[6]) <= 682),
            ('t0<=63', lambda y: int(y[4].split(',')[9]) < 64),
        ):
            y = [x for x in o if f(x)]
            print('pool k0', k0, nm, len(y))
            m = 0
            for x in pareto(y):
                if x[0] > 1.05 * m and x[0] < 3 * z0:
                    print('  x%.2f' % (x[0] / z0), *x[1:])
                    m = x[0]
            if y:
                x = min((x for x in y if x[0] < 2.2 * z0), key=lambda x: x[2], default=min(y))
                print('  least calls x%.2f' % (x[0] / z0), *x[1:])
else:
    c, capz = int(sys.argv[3]), int(sys.argv[4])
    s0 = S0
    K = [(4,), (5,), (3,)] + [x for x in product((2, 3, 4, 5), repeat=2) if 5 <= sum(x) <= 8]
    nb = (166 + c).bit_length()
    for k0, R in ((6, 52),):
        o = fam(
            nb, R, 0, k0, lambda _: 166 + c, K, range(9, 17), (17, 19, 20, 21, 22, 23), (14, 16, 18, 19, 20, 21, 22)
        )
        for nm, km in (('<=2048', 682), ('any', 9999)):
            y = [x for x in o if int(x[4].split(',')[6]) <= km]
            print(
                'seal k0',
                k0,
                nm,
                ' | '.join(
                    'x%.2f wire %d calls %d %s' % (x[0] / s0, x[1] + 1320, x[2], x[4])
                    for x in [
                        min((z for z in y if z[0] <= h * s0), key=lambda z: z[1], default=min(y))
                        for h in (1.15, 1.4, 2)
                    ]
                ),
            )
    # assumed unit costs and base shape of wide proofs
    P.update(u=1.0e-6, blk=0.012)
    w0 = work(17, 106, 0, 122880, [(7, 11, 237, 16), (4, 10, 91, 14), (4, 9, 32, 14)])
    KW = [(4, 5), (5, 4), (5, 5), (4, 4), (4, 4, 3), (4, 3, 3), (4, 3, 2), (3, 3, 3)]
    for fan, nb, nm in ((32, 17, 19), (16, 17, 19)):
        need = lambda x: max(cd(200 + 7 * fan, fan) * fan + fan * (c + 38), 8 * (x + 62) + 19500)
        if need(0) > 1 << nb:
            continue
        w = fam(nb, 106, 0, 7, need, KW, (10, 11, 12), (16, 18, 20, 22), (14, 16, 18, 20), al=2048, nm=1 << nm, km=682)
        if not w:
            print('fan', fan, 'nb', nb, 'n0 <= 2^%d' % nm, 'none')
            continue
        for x in sorted({min(w), min((y for y in w if y[0] <= 1.04 * min(w)[0]), key=lambda y: y[2])}):
            nd = max(12, (x[2] + 240 - 1).bit_length())
            d = [
                y
                for y in fam(
                    nd,
                    106,
                    0,
                    7,
                    lambda _: x[2] + 240,
                    [(5,), (4,), (4, 3), (3, 3), (3, 2), (4, 2)],
                    (8, 9, 10, 11),
                    (16, 18, 20),
                    (14, 16, 18, 20),
                    al=2048,
                    nm=1 << 19,
                    km=682,
                )
                if y[2] + 400 <= capz
            ]
            y = min((z for z in d if z[0] <= 1.1 * min(d)[0]), key=lambda z: z[2]) if d else None
            print(
                'fan',
                fan,
                'n0 <= 2^%d' % nm,
                'wide x%.2f' % (x[0] / w0),
                *x[1:],
                '| middle',
                *(('x%.2f' % (y[0] / w0),) + y[1:] if y else ('none',)),
            )
