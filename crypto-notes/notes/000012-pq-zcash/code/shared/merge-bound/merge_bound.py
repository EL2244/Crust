# Theorem 1 of notes/recursion/merging-cutting-proofs.md at Q = N* = T, with the parameters of its Appendix A.
# A node is a merge proof, a leaf a wallet proof, and the seal the final proof. A round is a round of challenges.
import numpy as np
from math import log2 as lg, lgamma, log, ceil

q = 2.0**128
lC = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)
k, M, k1 = 1621, 196, 64


def wf(bytes_):
    return min(2.0 ** (4 * bytes_), 2.0**255.5) / 2**0.5  # work factor of h cut to this many bytes


def node(name, cb, G, Wd, SB, dep, t, rho, bl, b2=18, nz=1752):
    l = SB << dep
    r = rho - 1
    a = k + 3 * r
    m2 = 4 * G + 3 * Wd
    Th = max(a, nz + r) - 1
    st = [(i + 1) * l // t - i * l // t for i in range(t)]
    e = [
        63 * rho - lC(l, k + 2 * r + 1) + lC(a - rho, k + r),
        128 - lg(3),
        128 - lg(5 * (k1 - 1)),
        128 - lg(5 * (m2 - 1)),
        128 - lg(max(2 * M - 2, cb - 1 + k + 16 * r - 1)),
        t * lg(t / Th) + sum(map(lg, st)),
    ]
    B = lambda L: ceil((L + 8) / 136)
    col = 8 * cb * (4 * G + 2 * Wd)
    words = [
        SB * 64 + 64,
        8 * (k + r),
        16 * cb * (5 * k1 - 4 + k1),
        16 * cb * (5 * m2 - 4),
        16 * cb * (2 * M - 1 + k),
        2 * nz,
    ]
    wc = [ceil(words[0] / 128)] + [B(x) for x in words[1:5]] + [ceil(words[5] / 128)]
    return dict(
        nm=name,
        cb=cb,
        r=6,
        l=l,
        t=t,
        k2=13 * G,
        e=e,
        b=[10, b2, 10, 10, 10, bl],
        calls=t * (B(col) + dep) + sum(wc),
        wc=wc,
        colc=B(col),
        room=64 * G - 16,
        body=sum(words) + t * (col + 64 * dep) - 64 * min(t, SB),
        Th=Th,
        a=a,
        m2=m2,
        col=col,
    )


def six(b2=18):
    return [
        node('two payments', 2, 23, 1, 40, 9, 32, 136, 15, b2),
        node('two nodes', 2, 24, 2, 40, 9, 32, 136, 15, b2),
        node('any two', 2, 28, 2, 40, 9, 32, 136, 15, b2),
        node('any one', 1, 28, 2, 32, 11, 21, 193, 18, b2),
    ]


# four slots, eight rounds. tot = grinding bits + the error bits, to the nearest tenth, of Section 5 of
# merging-cutting-proofs-instance.md
def eight(b2=18):
    b = [10, b2, 10, 10, 10, 10, 10, 17]
    tot = [126.7, 126.4 + b2, 129.7, 128.8, 129.4, 134.4, 124.4, 122.1]
    return [dict(nm='any four', cb=4, r=8, l=65536, t=29, k2=364, e=[x - y for x, y in zip(tot, b)], b=b)]


# wallet proofs: l, t, error bits (rounded down; Corollary S4 of merging-cutting-proofs-instance.md), grinding, v, e
PAY = [
    dict(nm='spend', r=4, l=65536, t=16, e=[165.41, 116.70, 115.23, 99.89], b=[16, 16, 16, 20], v=866, err=79, cnt=1),
    dict(nm='approval', r=4, l=6400, t=25, e=[145.45, 119.59, 117.37, 109.66], b=[6, 6, 9, 10], v=307, err=54, cnt=2),
]
_n = node('', 2, 24, 2, 40, 9, 32, 136, 15)
SELF = [dict(nm='two nodes as leaf', r=6, l=_n['l'], t=32, e=_n['e'], b=_n['b'], v=_n['a'], err=67, cnt=1)]


def read(k2, al, x, s):
    n = 0
    z = 0
    for kj, xj, sj in zip((k1, k2, k1 * k2), x, s):
        l = xj * kj
        p = l / (l - kj + 1)
        nu = np.maximum(6, np.ceil(0.84 * p / (sj * al)) + 3)
        n = n + l * nu
        z = z + p * nu * nu / 2 / q
    return n, z


def err(T, nodes, sig, a0, de, x, s, N, h, use=0, seal=0, Delta=0, own=0, parts=None):
    W, Wp = wf(64), wf(sig)
    Ws = wf(use) if use else np.inf
    ch = {}
    LEAF = SELF if own else PAY
    NL = sum(L['cnt'] for L in LEAF)
    if Delta < 0:
        a0 = a0 * Delta / T
        Delta = T  # no cap: Delta = T
    wh = lambda L: 1 + L['v'] / (L['err'] + 1)
    vv = lambda L: L['v']
    for L in LEAF:
        for i in range(L['r']):
            ch[L['nm'], i + 1] = 2.0 ** -L['b'][i] * (
                2 ** -L['e'][i] + T / Wp + (i == 0) * wh(L) * L['l'] * T / W + (i == L['r'] - 1) * vv(L) * T / Ws
            )
    gL = max((L['r'] + 1) / Wp + (L['t'] + 2) * wh(L) / W for L in LEAF)
    vL = sum(L['cnt'] * vv(L) for L in LEAF)
    gN = max((n['r'] + 1) / Wp + (n['t'] + 2) / W for n in nodes)
    F = max(n['cb'] for n in nodes)
    wb = max(map(wh, LEAF))
    for n in nodes:
        cb = n['cb']
        J = 96
        if Delta:
            w = 1 / (1 - a0 * Delta)
            P = np.array([w - 1])
            al = np.array([a0])
            ww = np.array([w])
            FP = F * w
            FL = NL * w
            wl = w
            pl = w
            sw = cb * w
        else:
            Pm = a0 * (N - cb) * (1 + de) ** h
            P = Pm * np.arange(J + 1) / J
            # sizes only: w = (1+alpha)^(sz+1)
            if not h:
                de = a0
                P = (1 + a0) ** ((N - cb) * np.arange(J + 1) / J) - 1
                Pm = P[-1]
            ww = 1 + a0 + (1 + de) * P
            al = ww / (1 + P) - 1
            # bound each cell [P_(j-1), P_j] by its largest P and smallest alpha
            al = np.minimum(al, np.concatenate(([al[0]], al[:-1])))
            FP = F + P
            FL = NL
            wl = 1 + a0
            pl = 1
            sw = cb * (1 + a0) + (1 + de) * Pm
        wb = max(wb, ww[-1])
        nn, zz = read(n['k2'], al, x, s)
        nl, zl = read(n['k2'], np.array([a0]), x, s)
        d = 2 ** -n['e'][1] + T / Wp
        HN = ww * d + (1 + P) * zz + nn * T * (1 / Wp + FP * gN + 1 / Ws)
        HL = (wl * d + pl * zl + nl * T * (1 / Wp + FL * gL + (1 + vL) / Ws))[0]
        H = np.maximum(np.maximum.accumulate(HN), HL)
        if Delta:
            best = cb * H[0]
        else:
            # max over slots whose Psi sum to at most Pm (cells rounded up)
            cur = H.copy()
            I = np.arange(J + 1)
            ix = I[:, None] - I[None, :]
            for _ in range(cb - 1):
                cur = np.where(ix >= 0, cur[None, :] + H[np.clip(ix + 1, 0, J)], 0).max(1)
            best = cur[-1]
        for i in range(n['r']):
            ch[n['nm'], i + 1] = 2.0 ** -n['b'][i] * (
                best if i == 1 else sw * (2 ** -n['e'][i] + T / Wp + (i == 0) * n['l'] * T / W)
            )
        if parts is not None:
            parts[n['nm']] = dict(
                n0=lg(nl[0]),
                z0=lg(zl[0]),
                ntop=lg(nn[-1]),
                sw=sw,
                XN=lg(cb * nl[0]) - n['b'][1],
                XL=lg(cb * nl[0] * vL) - n['b'][1],
            )
    kap = seal * (T * 2.0**-120 + T * T * 2.0**-249 + 2 * T * T * 2.0**-256)
    if parts is not None:
        parts['ch'] = {a: T * b for a, b in ch.items()}
        parts['wb'] = wb
    return kap + 1.5 * T * T / 2.0**256 + T / Wp + T * T * wb * (1 / Wp + 1 / W) + 2 * T / Ws + T * max(ch.values())


def solve(goal, *a, **kw):
    lo, hi = 30, 130
    for _ in range(18):
        m = (lo + hi) / 2
        if err(2.0**m, *a, **kw) <= goal:
            lo = m
        else:
            hi = m
    return lo


SH = [
    ((8, 4, 2), (0.08, 0.12, 0.8)),
    ((8, 4, 2), (0.12, 0.16, 0.72)),
    ((16, 8, 2), (0.16, 0.2, 0.64)),
    ((16, 8, 3), (0.22, 0.24, 0.54)),
    ((32, 16, 4), (0.28, 0.29, 0.43)),
    ((64, 32, 8), (0.31, 0.32, 0.37)),
    ((128, 64, 32), (0.33, 0.33, 0.34)),
]


def best(nodes, sig, N=8190, h=64, goal=0.5, **kw):
    b = (0,)
    D = kw.get('Delta', 0)
    for a0 in (
        [y / D for y in (0.4, 0.5, 0.6, 0.7, 0.8)]
        if D
        else [2.0 ** (-i / 2) for i in range(10, 30)] if h else [y / N for y in (1, 1.5, 2, 2.5, 3, 3.5, 4, 5)]
    ):
        for de in ([0] if D or not h else [y / h for y in (0, 0.25, 0.5, 1, 1.5, 2, 3)]):
            for x, s in SH:
                if b[0] and err(2.0 ** b[0], nodes, sig, a0, de, x, s, N, h, **kw) > goal:
                    continue
                r = solve(goal, nodes, sig, a0, de, x, s, N, h, **kw)
                if r > b[0]:
                    b = (r, a0, de, x, s)
    return b
