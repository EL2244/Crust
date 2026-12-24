#!/usr/bin/env python3
# Byte optimizer for a tower of hidden Keccak layers under one clear top layer. All sizes are in bits.
# usage: tower.py [logW budget tag,tag ...]; without arguments it runs the list PLANS.
# budget: S or M. One tag per hidden layer, lowest first: plain, d384 or d512, optionally +c for a tail of one digest
# and c calls.
import sys, math, functools, copy
from math import log2, ceil, floor, lgamma

LAM = 128
V = 14  # V: low nonce bits the verifier searches itself


def nonce(g):
    return 0 if g <= V - 1 else g - V + 1.44


class P:
    pass


def setup(budget):
    p = P()
    p.B, p.G = {'S': (32, 32), 'M': (38, 38)}[budget]
    p.sf = 256
    p.gs = p.G - 3 - 8  # small rounds: 1/8 of budget over 256 rounds
    p.gf = p.G - 8  # fold / gamma rounds
    p.gy = 13

    # hash model: options (layers y-fractions, bits per call), arity, rate, prover cost per call (compressions)
    def kec(R):
        o = []
        for c in range(1, R + 1):
            need = ceil(R / c)
            j = 1
            while j + j // 2 < need:
                j += 1
            b = need - j  # backward rounds actually used (<=j/2)
            fr = [0.6] * j
            for t in range(max(b, 0)):
                fr[2 * t] += 0.6
                fr[2 * t + 1] += 1.0
            fr[0] = min(fr[0], 1.0)
            if not o or j < len(o[-1][0]):
                o.append((fr, 1600 * c))
        return o

    p.opts = kec(24)
    p.ar = 5
    p.rate = 1344
    p.pc = 2.5
    # j=6: first checkpoint = input (1280 free bits in nodes)
    p.opts = [(f, 4640 if b == 4800 else b) for f, b in p.opts]
    p.dig = 256
    p.gyh = p.gy
    p.tc = 0
    p.td = 0
    return p


def variant(p, tag):
    p = copy.copy(p)
    tag, _, c = tag.partition('+')
    if tag != 'plain':
        p.gyh = p.G - 5  # ground pin challenge
    if tag in ('d384', 'd512'):
        p.ar = 2
        p.rate = 1088
        p.dig = int(tag[1:])  # binary nodes, wide digests
    if c:
        p.tc = int(c)
        p.td = p.dig + 24  # one digest and a 24-bit nonce
    return p


def halv(n, stop=3):
    r = 0
    while n > stop:
        n = (n + 1) // 2
        r += 1
    return r, n


def gkr_clear(p, fr, W):
    best = None
    for g in {min(p.gs, V - 1), p.gs}:
        s = LAM + 1 - g
        t = 0
        for f in fr:
            r, tl = halv(ceil(f * W / s))
            t += ceil(log2(s)) * (s + nonce(g - 1)) + r * (2 * s + nonce(g)) + tl * s + nonce(g - 1)
        if best is None or t < best:
            best = t
    return best


def gkr_hidden(p, fr, W, rounds):
    # messages hashed by the inner hash; returns (clear bits, calls)
    clear = 0
    calls = 0
    for f in fr:
        g = p.G - 9
        # after frobenius (one round of arity s: s-1 elements, or two of arity sqrt s)
        s0 = ceil(LAM + 1 - g)
        n = f * W / s0
        A = ceil(n ** (1 / rounds))
        s = s0 + ceil(log2(max(A - 1, 1)))
        per = p.dig + nonce(g)
        fa = 1 if A >= 24 else 2
        calls += fa * ceil((ceil(s ** (1 / fa)) - 1) * s / p.rate) + rounds * ceil((2 * (A - 1) * s + 64) / p.rate)
        clear += (fa + rounds) * per + s + nonce(g)
    return clear, calls


@functools.lru_cache(None)
def rot(n, k, Lam, lam):  # pin parameters (e,s0) with first-round error at most 2^-lam
    C = lambda t: t * log2(n) - lgamma(t + 1) / math.log(2)
    e0 = ceil((C(k + 1) + lam + 1) / Lam)
    e = e0
    while e < k:
        N = k + e - 1
        lo, hi = 0, 8 * k
        if C(N + hi + 1) - (hi + 1) * Lam > -(lam + 1):
            return None
        while lo < hi:
            md = (lo + hi) // 2
            if C(N + md + 1) - (md + 1) * Lam > -(lam + 1):
                lo = md + 1
            else:
                hi = md
        s0 = lo
        ok = True
        mg = lam + 1 + log2(s0 * (s0 // e + 1) + 2)
        for j in range(1, s0 // e + 1):
            top = min(e - 1, s0 - j * e)
            for sig in {0, top // 4, top // 2, 3 * top // 4, top}:
                if C(k - 1 + (j + 1) * (sig + 1) + sig) - (j * e + sig) * Lam > -mg:
                    ok = False
        if ok:
            return e, s0
        e += max(1, k // 100)
    return None


# fmt: off
KS = [
    8, 10, 12, 14, 16, 18, 20, 22, 24, 26, 28, 30, 32, 35, 38, 41, 45, 50, 56, 64, 72, 80, 96, 112, 128, 144, 160, 176,
    192, 208, 224, 256, 288, 320, 352, 384, 448, 512, 576, 640, 768, 896, 1024, 1280, 1536, 2048, 3072, 4096, 6144,
    8192, 16384, 32768,
]
# fmt: on


def trees(p, W, final):
    """yield (desc, messages, path units, q, column bits, row blobs, k) for one tree holding W bits."""
    bud = p.B - (2 if final else 3.6)
    gq = p.G - (2 if final else 5)
    gy = p.gy if final else p.gyh
    ar = 2 if final else p.ar
    for k in KS:
        col = W / k
        if col < 200:
            continue
        k0 = math.sqrt(W * 8 / 300) * 1.5
        if k > 2.6 * k0 or k < k0 / 5:
            continue
        leafcost = (col / 512 + 1 if final else (col / p.rate + 1 / (p.ar - 1)) * p.pc) + col / 512 * 0.12 * log2(k)
        nmax = 2**bud / leafcost
        for q in range(3, 26):
            need = (LAM - gq) / q
            if nmax < q * ar * ar:
                continue
            hmax = floor(log2(nmax / q) / log2(ar))
            extra = min(q - 1, floor((nmax / ar**hmax - q) / (ar - 1)))
            # strata of two depths: T path units in total
            Thi = min(q * hmax + extra, ceil(q * (need + log2(4.2 * k / q)) / log2(ar)))
            Tlo = ceil(q * (need + log2(2.3 * k / q)) / log2(ar))
            for T_ in range(Thi, Tlo - 1, -1):
                h = T_ / q
                n = ar ** (T_ // q) * (q + (T_ % q) * (ar - 1))
                a = q * ar**h / 2**need
                if a < k + 1:
                    break
                ln = ceil(log2(n))
                smin = LAM + 1 - p.gs
                if k <= q or a < 2.2 * k or a > 40 * k:
                    continue
                bb = None
                for L in range(ln, ln + 9):
                    D = ceil(smin / L)
                    kap = D * L
                    for eta in (1, 2, 3):
                        x = rot(2 ** (ceil(log2(n) * 4) / 4), k, L * eta, ceil(LAM - gy))
                        if not x or 2 * k - 2 + x[1] > a:
                            continue
                        c = (k + x[0]) * L * eta + 2 * k * L + 9 * kap
                        if bb is None or c < bb[0]:
                            bb = (c, L, eta, D, x)
                if bb:
                    c, L, eta, D, (e, s0) = bb
                    kap = D * L
                    kk = k - k % D
                    r = ceil(W / (kk * L))
                    g = max(0, LAM - kap)
                    fr = ceil(log2(kap))
                    base = nonce(gq) + nonce(gy) + kap + 3 * nonce(g)
                    # fmt: off
                    yield (
                        (
                            'k', kk, 'q', q, 'lgn', round(log2(n), 4), 'L', L, 'eta', eta, 'D', D, 'e', e, 's0', s0,
                            'r', r,
                        ),
                        (base + fr * (kap + nonce(g)), (base - p.dig, ceil(2 * math.sqrt(kap) * kap / p.rate) + 1)),
                        h,
                        q,
                        r * L,
                        [(kk + e - 1, L * eta, q), (2 * kk - 1, L, q + D)],
                        k,
                    )
                    # fmt: on


def grid(W):
    return 2 ** (ceil(log2(W) * 48) / 48)


def solve(p, W0, depth, pv):
    @functools.lru_cache(None)
    def clear(W):
        best = (1e18, None)
        for d, msg, h, q, col, rows, k in trees(p, W, True):
            msg = msg[0]
            rb = sum((b[0] - b[2]) * b[1] for b in rows)
            t = msg + q * h * p.sf + q * col + rb + min(q * h, LAM + 32)
            if t < best[0]:
                # fmt: off
                best = (t, [(
                    'top', round(W), d, 'msg', round(msg / 8), 'path', round(q * h * p.sf / 8), 'cols', q * col // 8,
                    'rows', round(rb / 8),
                )])
                # fmt: on
        return best

    @functools.lru_cache(None)
    def hid(W, lv):
        p = pv[lv]
        # pareto list of (calls, clear, desc) for the hidden commitment
        res = []
        for d, (msg0, hm), h, q, col, rows, k in trees(p, W, False):
            calls0 = q * h + ceil((q - 1) / (p.ar - 1)) + q * ceil((col + 64) / p.rate)
            # messages in clear, or hidden: ring switch (2 rounds of arity sqrt s) and one arity-m fold round hashed;
            # folding by powers of one challenge costs log2 m field bits, charged as a 4% data surcharge
            for msg, calls, dd in [
                (msg0, calls0, d),
                (hm[0] + 3 * (p.dig + nonce(p.gf)), calls0 * 1.04 + hm[1], d + ('hidmsg',)),
            ]:
                res.append(
                    (
                        calls + sum(ceil((b[0] * b[1] + 64) / p.rate) for b in rows) + p.tc,
                        msg + p.dig * (1 + len(rows)) + p.td,
                        [dd],
                    )
                )
        res.sort(key=lambda t: (t[0], t[1]))
        par = []
        for r in res:
            if not par or r[1] < par[-1][1] - 100:
                par.append(r)
        return par[:6]

    @functools.lru_cache(None)
    def layer(N, d):
        # N hash calls to be proved; d further hidden levels allowed
        best = (1e18, None)
        for fr, bits in p.opts:
            if (d > 0 and len(fr) > 3) or (d == 0 and len(fr) < 4):
                continue
            W = grid(N * bits)
            fr = tuple(fr)
            t, pl = after(W, fr, d)
            if t < best[0]:
                best = (t, [('layer', 'calls', N, 'j', len(fr), 'W', round(W))] + pl)
        return best

    @functools.lru_cache(None)
    def after(W, fr, d):
        gc = gkr_clear(p, fr, W)
        if d == 0:
            t, pl = clear(W)
            best = (gc + t, [('gkr clear', round(gc / 8))] + pl)
        else:
            best = (1e18, None)
        if d > 0:
            for rounds in [2, 3, 4, 5, 6, 7, 8]:
                cl, ca = gkr_hidden(pv[d], fr, W, rounds)
                for c, m, ds in hid(W, d):
                    N = ceil(2 ** (ceil(log2(c + ca) * 64) / 64) - 0.5)
                    if N > 3000:
                        continue
                    t, pl = layer(N, d - 1)
                    if cl + m + t < best[0]:
                        best = (
                            cl + m + t,
                            [
                                ('gkr', rounds, round(cl / 8), 'calls', ca),
                                ('hidden pcs', ds, 'clearB', round(m / 8), 'calls', c),
                            ]
                            + pl,
                        )
        return best

    # the input statement is charged as Keccak calls in the two-layer form
    return after(grid(W0), (1.0, 1.6), depth)


# Witness bits of layer 2 from first_layer.out, and the tails of sieves 2 and 3 from sieve.out. The last three plans are
# the calibration.
PLANS = [
    ('25.67', 'S', 'd512+190,d512+45'),
    ('25.44', 'M', 'd512+170,d512+45'),
    ('25.67', 'S', 'd384+175,d384+45'),
    ('25.44', 'M', 'd384+160,d384+45'),
    ('23.99', 'S', 'plain,plain'),
    ('23.61', 'M', 'plain,plain'),
]
PLANS += [('23', 'S', 'plain'), ('25', 'S', 'plain,plain'), ('26.5', 'S', 'plain,plain')]
if __name__ == '__main__':
    a = sys.argv[1:]
    if len(a) % 3:
        sys.exit('usage: tower.py [LOG_WITNESS S|M TAGS]...')
    for w, b, tg in list(zip(a[::3], a[1::3], a[2::3])) or PLANS:
        tags = tg.split(',')
        p = setup(b)
        D = len(tags)
        pv = {D - i: variant(p, t) for i, t in enumerate(tags)}
        t, pl = solve(p, 2 ** float(w), D, pv)
        print(w, b, tg, round(t / 8), 'B')
        [print('   ', l) for l in pl]
        sys.stdout.flush()
