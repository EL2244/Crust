#!/usr/bin/env python3
# pairs.py VARIANT [BITS] : the shortest mergeable proof (grouped positions) and block proof (one tree) at multiples of
# the original model time, with no index word in leaves. VARIANT is as in search.py. Bytes are means, before Lemma L4
# shortens the accumulator.
# Environment: ONE=b, split merge with b hash calls beside the child (variants 2, 3); REL=b, thin registry with a
# release circuit of b calls; HS=1, also try 1.5 times the time.
import sys, search as srch
from search import *

w = int(sys.argv[1])
T = srch.T = int(sys.argv[2]) if len(sys.argv) > 2 else 132
P, Bn = {1: ('pool 81', 'block 60'), 2: ('pool 104', 'block 66'), 3: ('pool 128', 'block 107')}[w]
_, acc, _, src = SH[P]
need = {1: lambda c: max(3968, 350 + 2 * c, 2166 + c), 2: lambda c: 366 + 2 * c, 3: lambda c: 366 + 2 * c}[w]
# split merge: only one-child ids in the pool shape
if os.environ.get('ONE'):
    need = lambda c: int(os.environ['ONE']) + c


@lru_cache(None)
def pb(t, s, e, d):  # mean sibling bytes: groups of 2^e strata, or one tree (e < 0)
    if e < 0:
        return 32 * iid(t, log2(s << d))
    G = s >> e
    O = lambda N: N * (1 - (1 - 1 / N) ** (t // G))
    N = 2 << e
    x = N - O(N)
    for _ in range(d - 1):
        x += 2 * O(N) - O(2 * N)
        N *= 2
    return 32 * G * x


def lev(k, ka, l0, last, lam, W, zk, gf, mm):
    o = []
    pin = src == 1 and last
    lg = k.bit_length()
    for e, d, g in product((0, 1, 2) if zk else (-1,), range(max(8, lg - 3), min(19, lg + 8)), range(14, 24)):
        for q, Gs in (
            [(q, range(1, 64)) for q in range(1, (2 << e) + 3)] if zk else [(0, [s]) for s in range(16, 32, 2)]
        ):
            for Gn in Gs:
                s = Gn << max(e, 0)
                n = s << d
                if n < 4 * k:
                    continue
                if pin:
                    ts = [q * Gn] if zk else range(9, 21)
                else:
                    x = per(n, k, src, l0, k << ka, gf)
                    if x < 1 or zk and g + q * Gn * x < T:
                        continue
                    ts = [q * Gn if zk else ceil((T - g) / x + 1e-9)]
                for t in ts:
                    p = None
                    if zk and (t > 63 or s > 64 and l0 and d < 13):
                        continue
                    if pin:
                        th = int(n * 2 ** (-(T - g) / t))
                        lo = int(lc(n, k) / 64)
                        if th < k + 60 or t > 20:
                            continue
                        c = next(
                            (
                                rho
                                for rho in range(max(2, lo - 12), lo + 45)
                                if (x := pinth(n, k, W, rho, mm, 1)) and x[0] <= th
                            ),
                            0,
                        )
                        if not c:
                            continue
                        p = (c, pinth(n, k, W, c, mm, 1)[1], mm)
                    by = pb(t, s, e, d)
                    ca = t * (cd(W, 8) + d - 1) + s + cd(s, 16) - 1 + max(0, cd(cd(g + t * (d + e), 64) - 1, 8))
                    o.append(
                        (
                            (
                                n * (W + 16 + 40 * l0 * zk - (W % 8 == 0) * 3.5) * WORD
                                + NONCE * 2**g
                                + CALL * ca * zk * (w > 1),
                                t * 8 * W
                                + by
                                - t * last * (16 if p else 24)
                                + (8 * p[0] if p else 0)
                                + lam * (ca + (p[0] * 3 / 8 if p else 0)),
                            ),
                            ((ka, d, t, g), n, p, s, e, by, ca),
                        )
                    )
                if zk and not pin:
                    break
    r = []
    m = 1e18
    for x in sorted(o):
        if x[0][1] < m:
            r.append(x)
            m = x[0][1]
    return r


def show(S, x):
    return (
        ','.join(
            map(
                str, [S['nb'], S['R'], 1, S['zk'], S['ns'], 1 + 256 * S['gf'], S['k']] + [z for y in S['lv'] for z in y]
            )
        )
        + ('/%d,%d,%d' % S['pin'] if S['pin'] else '')
        + '~'
        + ','.join(str(y[3]) for y in x)
        + ('!' + ','.join(str(y[4]) for y in x) if S['zk'] else '')
        + '^256'
    )


def run(S0, R, KS, kf, t0, nd, hs):
    res = []
    zk = S0['zk']
    for ks in KS:
        sm = sum(ks[1:])
        for k, lam, mm in product(kf(sm), (0, 6, 12, 20, 30, 45, 70) if zk else (0,), (3, 4) if src == 1 else (0,)):
            if k % (1 << mm):
                continue
            L = [
                lev(
                    k << sum(ks[i + 1 :]),
                    ka,
                    i == 0,
                    i == len(ks) - 1,
                    lam,
                    (R + 11 * zk if i == 0 else 3 << ka),
                    zk,
                    S0['gf'],
                    mm,
                )
                for i, ka in enumerate(ks)
            ]
            for x in merge(L, t0 * max(hs)):
                S = dict(S0, R=R, k=k, lv=[y[0] for y in x], pin=x[-1][2])
                t = ms(S, [y[1] for y in x]) - 3.5 * WORD * sum(y[1] for y in x[1:])
                B, C = cost(S, acc)
                J = len(ks) - 1
                by = (
                    sum(B.values())
                    + sum(y[5] - B['paths %d' % l] for l, y in enumerate(x))
                    - S['lv'][J][2] * (16 if S['pin'] else 24)
                )
                c = (
                    sum(v for a, v in C.items() if a[:4] not in ('head', 'path', 'colu', 'coin'))
                    + sum(y[6] for y in x)
                    + (cd(2 * S['pin'][0] - 4, 8) if S['pin'] else 0)
                )
                if nd(c) <= k << sm >> 2:
                    res.append((round(t), round(by), c, S, x))
    o = []
    for h in hs:
        y = min((x for x in res if x[0] <= h * t0 * 1.004), key=lambda x: x[1], default=None)
        if y:
            s = show(y[3], y[4])
            print('  x%.2f ms %d B %d calls %d %s' % (h, y[0], y[1], y[2], s), flush=True)
            o.append(y[2])
    return o


S0 = parse(SH[P][0])
print(P, T)
k0 = S0['k']
if os.environ.get('REL'):  # thin release step over a plain inner shape
    b = int(os.environ['REL'])
    a = 16 if w == 1 else 1
    c = (
        run(
            dict(S0, nb=(b - 1).bit_length()),
            50 + (w == 1),
            [(6, 4), (6, 5)] + [(6, 4, 3), (6, 3, 3), (6, 4, 2)] * (w > 1),
            lambda sm: [cd(cd(b << 2, 1 << sm), a) * a],
            ms(S0),
            lambda c: 0,
            (1, 0.8, 0.6, 0.5, 1.25),
        )[0]
        + 158
    )
else:
    c = (
        run(
            S0,
            {1: 51, 2: 51, 3: 50}[w],
            [[x[0] for x in S0['lv']]],
            lambda sm: (
                [496, 504, 512]
                if w == 1
                else range(k0 - 68, k0 - 24) if os.environ.get('ONE') else range(k0 - 18, k0 + 3)
            ),
            ms(S0),
            need,
            (1, 1.25, 0.8) + (1.5,) * ('HS' in os.environ),
        )[0]
        + 158
        + 6 * (w == 2)
    )
S1 = parse(SH[Bn][0])
print(Bn, 'blocks', c)
al = 16 if w == 1 else 1
run(
    dict(S1, nb=(c - 1).bit_length()),
    50 + (w == 1),
    [(6, 4), (6, 5)] + [(6, 3, 3), (6, 4, 2), (6, 3, 2)] * (w > 1),
    lambda sm: [cd(cd(c << 2, 1 << sm), a) * a for a in {al, max(1, al // 2)}],
    ms(S1),
    lambda c: 0,
    (1, 1.5, 2),
)
