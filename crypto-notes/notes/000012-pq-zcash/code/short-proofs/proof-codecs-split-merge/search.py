#!/usr/bin/env python3
# search.py VARIANT : the shortest block proofs within 1, 1.5 and 2 times the model time of the original shape.
# VARIANT is 1 (81 kB, polynomial-multiplier test), 2 (104 kB, Johnson bound) or 3 (128 kB, cube-root bound).
# Options accumulate down the output: k0, the bits folded at level 0; short, the test on short agreement sets;
# iid, independent positions in one tree; codec, dropping what the verifier can recompute, the last sumcheck rounds
# included.
# Each line gives model time in ms, bytes, hash calls, shape and, for one tree, the code lengths.
import sys
from model import *
from functools import lru_cache
from itertools import product

T = 132
# unit costs in ms (inputs): a word of an oracle, a nonce, a block, a verifier call
WORD, NONCE, BLOCK, CALL = 2.68e-6, 9e-6, 0.034, 0.068


def ms(S, ns=None):
    return (
        WORD
        * sum(
            n * ((S['R'] + 51 * S['zk'] if l == 0 else 3 << v[0]) + 16)
            for l, (v, n) in enumerate(zip(S['lv'], ns or [v[2] << v[1] for v in S['lv']]))
        )
        + NONCE * (sum(2 ** x[3] for x in S['lv']) + (2 ** S['gf'] * sum(x[0] for x in S['lv']) if S['gf'] else 0))
        + BLOCK * ((S['k'] << sum(x[0] for x in S['lv'][1:])) >> 8 - S['lv'][0][0])
    )


@lru_cache(None)
def per(n, k, src, l0, prev, gf=0):
    "best bits a query such that fold, ring, sample rounds keep T"
    D = k - 1
    r = D / n
    best = 0
    if src == 1:
        for e in range(2, 11):
            m = 1 << e
            a = ceil(sqrt(r) * (1 + 0.5 / m) * n)
            if a >= n:
                continue
            L = n * (a - D) / (a * a - n * D)
            if 192 - log2(8 / 3 * n * (m + 0.5) ** 3 / r + L * (2**31 if l0 else L * prev)) >= T:
                best = max(best, -log2((a - 1) / n))
    elif src == 3:
        a0 = int((D * n * n) ** (1 / 3))
        for a in range(a0 - 1, a0 + 64):
            if a**3 > D * n * n and a < n:
                x = a / n
                eta = (a**3 - D * n * n) / n**3
                e = n * (1 - x**1.5) / eta + 2 / (eta * x * (1 - sqrt(x)))
                L = 1 if 2 * a > n + D else n * (a - D) // (a * a - n * D)
                if 192 - log2(e + 2 * L) >= T and 192 - log2(L * 2**32 if l0 else max(1, L * (L - 1) / 2 * prev)) >= T:
                    return -log2((a - 1) / n)
    else:
        r = k / n
        m = int((2.0 ** (192 - T + gf) * 3 * r**1.5 / n / n) ** (1 / 7) - 0.5)
        while m >= 3:
            a = ceil(sqrt(r) * (1 + 0.5 / m) * n)
            L = n * (a - D) / (a * a - n * D)
            if a < n and L * (2**31 if l0 else L * prev) <= 2 ** (192 - T):
                return -log2((a - 1) / n)
            m = m * 9 // 10
    return best


@lru_cache(None)
def pinth(n, k, w, rho, mm, short):
    "least Theta (points a cheater may pass) and A with seed round >= T; short: the test on short agreement sets, dual form"
    r = rho - 1
    mu = 1 << mm
    k2 = k + 3 * mu - 1
    top = rho * (64 - log2(w)) - lc(n, k + 2 * r + 1)
    A = k + 3 * rho - 2
    if A >= n:
        return None
    if top + lc(A - rho, k + r) < T:
        lo, hi = A, A + 3000
        if top + lc(hi - rho, k + r) < T:
            return None
        while lo < hi:
            m = (lo + hi) // 2
            if top + lc(m - rho, k + r) >= T + 0.001:
                hi = m
            else:
                lo = m + 1
        A = lo
    th = max(A, k2 + r) - 1
    if short:
        n1 = A - 1
        H = k // mu
        for T1 in range(max(k2 + r, k2 + 5 * mu - 1, cd(n1 + k2 + mu + 1, 2), n1 - 700), th + 1):
            io = max(0, n1 + k2 + 2 * mu - 2 * T1)
            r1 = n1 - T1
            if r1 < io or io > mu - 1:
                continue
            m = T1 * (r1 - io)
            col = log2(n1 + (m + 4) * (m + 2) * (m + 1) / 2) + lc(n1, io) - lc(r1, io)
            z = lc(3 * T1 * r1 + H + 39, 3)
            if 192 - col >= T and 192 - z >= T:
                return T1 - 1, A
    return th, A


def price(S, acc, o, ns):
    B, C = cost(S, acc)
    J = len(S['lv']) - 1
    b = sum(B.values())
    if o.get('iid'):
        for l, (v, n) in enumerate(zip(S['lv'], ns)):
            b += 32 * iid(v[2], log2(n)) - B['paths %d' % l]
    if o.get('codec'):
        b -= B['last rounds'] + 24 + 24 + 4 * (J + 1) + (16 * S['lv'][J][2] + 24 if S['pin'] else 24 * S['lv'][J][2])
    return b, sum(C.values()) - C['header+fold']


def levels(k, ka, l0, prev, src, o, dr, gr, gf, pin=False, last=False):
    "pareto (time, bytes or calls) options of one level"
    key = (k, ka, l0, src, gf, pin, T, tuple(gr), tuple(sorted((a, b) for a, b in o.items() if l0 or a != 'R0')), last)
    if key in CA:
        return CA[key]
    out = []
    R = o['R0'] if l0 else 3 << ka
    ns = [(c << d, d) for d in dr for c in ((16, 18, 20, 22, 24, 26, 28, 30) if o.get('iid') else [0])]
    for (n, d), g in product(ns, gr):
        if pin:
            for mm in (3, 4, 5):
                if k % (1 << mm):
                    continue
                for t in range(8, 30):
                    nn = n or t << d
                    th = int(nn * 2 ** (-(T - g) / t))
                    if th < k:
                        continue
                    lo = int(lc(nn, k) / 64)
                    c = next(
                        (
                            [rho]
                            for rho in range(max(2, lo - 12), lo + 45)
                            if (x := pinth(nn, k, R, rho, mm, o.get('short', 0))) and x[0] <= th
                        ),
                        [],
                    )
                    if c:
                        out.append(((ka, d, t, g), nn, (c[0], pinth(nn, k, R, c[0], mm, o.get('short', 0))[1], mm)))
                    if (
                        c
                        and len(
                            [1 for y in out if y[0][1] == d and y[0][3] == g and y[1] == (n or y[1]) and y[2][2] == mm]
                        )
                        >= 2
                    ):
                        break
        elif n:
            p = per(n, k, src, l0, prev, gf) if n > k + 2 else 0
            if p > 0.3:
                out.append(((ka, d, ceil((T - g) / p + 1e-9), g), n, None))
        else:
            for t in range(6, o.get('tmax', 100) + 1 if l0 else 100):
                if (
                    t << d > k + 2
                    and g + t * log2((t << d) / (k - 1)) / (3 if src == 3 else 2) >= T
                    and g + t * per(t << d, k, src, l0, prev, gf) >= T
                ):
                    out.append(((ka, d, t, g), t << d, None))
                    break
    f = lambda x: (
        x[1] * (R + 16) * WORD + NONCE * 2 ** x[0][3],
        x[0][2] * (8 * R - (last and o.get('codec', 0)) * (16 if pin else 24))
        + 32 * (iid(x[0][2], log2(x[1])) if o.get('iid') else x[0][2] * x[0][1])
        + (8 * x[2][0] + 24 * (k >> x[2][2]) + (24 << x[2][2]) if x[2] else 0)
        + o.get('lam', 0) * (x[0][2] * (x[0][1] + R // 8 + 1) + (x[2][0] * 3 / 8 if x[2] else 0)),
    )
    r = []
    m = 1e18
    for x in sorted(out, key=f):
        if f(x)[1] < m:
            r.append((f(x), x))
            m = f(x)[1]
    CA[key] = r
    return r


CA = {}


def merge(L, cap):
    cur = [((0, 0), ())]
    for l in L:
        n = sorted(((a[0] + f[0], a[1] + f[1]), x + (y,)) for a, x in cur for f, y in l if a[0] + f[0] <= cap)
        cur = []
        m = 1e18
        for z in n:
            if z[0][1] < m - 16:
                cur.append(z)
                m = z[0][1]
    return [x for _, x in cur]


def search(nb, words, blk, src, acc, o, K0, KS, gf=0):
    "unmasked shapes within the time cap"
    res = []
    for k0, ks in product(K0, KS):
        R = cd(words, 1 << 8 - k0)
        s = sum(ks)
        o['R0'] = R
        for bl in blk:
            k = cd(bl << 8 - k0, 1 << s)
            if src == 1:
                k = cd(k, 8) * 8
            if k << s > 1 << nb + 8 - k0 or not 60 <= k <= 1700:
                continue
            L = []
            r = s
            for i, ka in enumerate((k0,) + ks):
                if i:
                    r -= ka
                lgk = (k << r).bit_length()
                L.append(
                    levels(
                        k << r,
                        ka,
                        i == 0,
                        (k << r) << ka,
                        src,
                        o,
                        range(max(4, lgk - 3), min(lgk + 8, 19)),
                        range(14, 25),
                        gf,
                        src == 1 and i == len(ks),
                        i == len(ks),
                    )
                )
            for x in merge(L, o['tcap']):
                S = dict(nb=nb, R=R, zk=0, ns=0, gf=gf, k=k, lv=[y[0] for y in x], pin=x[-1][2])
                ns = [y[1] for y in x]
                t = ms(S, ns)
                if t > o['tcap']:
                    continue
                b, c = price(S, acc, o, ns)
                res.append(
                    (
                        round(t, 1),
                        round(b),
                        c,
                        ','.join(map(str, [nb, R, 1, 0, 0, 1 + 256 * gf, k] + [z for y in S['lv'] for z in y]))
                        + ('/%d,%d,%d' % S['pin'] if S['pin'] else ''),
                        ns if o.get('iid') else '',
                    )
                )
    return res


if __name__ == '__main__':
    K1 = [(3,), (4,), (5,)]
    K2 = list(product((2, 3, 4), repeat=2))
    K3 = list(product((2, 3), repeat=3))
    w = sys.argv[1]
    for nm, nb, words, blk, gf in {
        '1': [('block 60', 11, 208, 1958, 0)],
        '2': [('block 66', 12, 200, 2651, 16)],
        '3': [('block 107', 12, 200, 3252, 0)],
    }[w]:
        s, acc, b, src = SH[nm]
        t0 = ms(parse(s))
        print(nm, 'model ms', round(t0))
        for on, o, K0 in (
            ('k0 6', {}, (6,)),
            ('k0 4-6', {}, (4, 5, 6)),
            ('+short', {'short': 1}, (4, 5, 6)),
            ('+iid', {'short': 1, 'iid': 1}, (4, 5, 6)),
            ('+codec', {'short': 1, 'iid': 1, 'codec': 1}, (4, 5, 6)),
        ):
            if on == '+short' and src != 1:
                continue
            o['tcap'] = 2.05 * t0
            r = search(nb, words, [blk], src, acc, o, K0, K1 + K2 + (K3 if src > 1 else []), gf)
            for h in (1, 1.5, 2):
                print(
                    ' ', on, 'x%.1f' % h, min((x for x in r if x[0] <= h * t0 * 1.003), key=lambda x: x[1]), flush=True
                )
