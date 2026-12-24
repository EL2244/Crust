# Evaluates the short-digest theorem and the tree theorem from their statements; with the argument search, also searches
# short-digest rows.
from math import *
from multiprocessing import Pool
import numpy as np, sys

p, k, l, kap, M, TH = 65521, 35841, 59888, 747, 573440, 134
# fmt: off
ST = [
    (2308, 200), (2598, 150), (2889, 120), (3183, 100), (3474, 86), (3784, 75), (4125, 66), (4533, 58), (5110, 50),
    (5739, 44), (7112, 38), (10020, 32), (17116, 26), (41885, 20),
]
# fmt: on
LL = lambda s: 2 * (s - 1) * log2(p) + log2(l * (l + 1))
PIN = 4 * (128 - log2(4480))
lC = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2)


def KL(y, f):
    y = np.minimum(y, 1 - 1e-15)
    return y * np.log2(y / f) + (1 - y) * np.log2((1 - y) / (1 - f))


def yinv(x, f):
    lo = np.full(len(x), f)
    hi = np.ones(len(x))
    for _ in range(40):
        md = (lo + hi) / 2
        g = KL(md, f) >= x
        hi = np.where(g, md, hi)
        lo = np.where(g, lo, md)
    return hi


ls = lambda v: max(v) + log2(sum(2 ** (x - max(v)) for x in v))


def grid(n0, rad, n1):
    ND = ceil(n0 / {40: 3, 255: 2}[rad])
    k1 = ceil(ND / 48)
    K = kap + k1
    AJ = ceil(1.02 * sqrt(n1 * K))
    if AJ > n1:
        return None
    js = set(max(1, k1 * x // 16) for x in range(1, 17))
    j = k1
    while j * 1.06 < AJ:
        j = int(j * 1.06) + 1
        js.add(j)
    js = [0] + sorted(x for x in js if x < AJ) + [AJ]

    def d(a):
        if a < k1:
            return lC(n1, a) + (ND - 48 * a) * log2(p)
        x = lC(n1, k1) - lC(a, k1)
        return min(x, log2(n1 * (a - k1 + 1) / (a * a - n1 * (k1 - 1)))) if a * a > n1 * (k1 - 1) else x

    return js, np.array([d(a + 1) for a in js[:-1]]), log2(n1 * (AJ - K + 1) / (AJ * AJ - n1 * (K - 1))), k1, AJ


def ev(n0, rad, s, ns, lam, G=None, t0=None, ub=1e9, bias=0):
    f = 1 / rad + bias
    t1 = len(ns)
    n1 = sum(ns)
    G = G or grid(n0, rad, n1)
    if not G:
        return None
    js, dg, L0, k1, AJ = G
    R = len(dg)
    H = sum(ceil(log(x, 3) - 1e-9) for x in ns)
    st = [x for x in ST if x[1] <= s and x[0] <= n0]
    A = st[0][0]
    tr = t1 * (np.log2(js[1:]) - log2(t1) - sum(map(log2, ns)) / t1)
    al = (A + (n0 - A) * yinv((LL(s) + dg + TH + log2(R)) / (n0 - A), f)) / n0
    need = lam + tr
    m_ = need > 0
    if t0 is None:
        if np.any(al[m_] > 0.999):
            return None
        t0 = max(1, int(np.max(np.ceil(need[m_] / -np.log2(al[m_]))))) if m_.any() else 1
    base = t0 + t1 + H + ceil(t1 / 2)
    if base + 4 > ub:
        return None
    worst = float(np.max(t0 * np.log2(al) + tr))
    ag = n0 * 2 ** (-need / t0)
    cl = [(L0, 0)]
    for i, (a, ss) in enumerate(st):
        an = st[i + 1][0] if i + 1 < len(st) else n0
        ok = ag < n0
        y = (ag[ok] - an) / max(1, n0 - an)
        v = np.where(y <= f, 0, dg[ok] - (n0 - an) * KL(np.maximum(y, f), f))
        cl.append((LL(ss), min(0, ls(list(v) + [-1e6]))))
    for o in range(1, 60):
        e = -PIN * o - 1 + log2(len(cl))
        pe = ls([-TH] + [min(e / 2 + L + pi, e + 2 * L + pi) for L, pi in cl])
        if pe <= -128:
            break
    return base + o, dict(
        n0=n0,
        rad=rad,
        s=s,
        t0=t0,
        t1=t1,
        H=H,
        o=o,
        n1=n1,
        strata=sorted((x, ns.count(x)) for x in set(ns)),
        k1=k1,
        AJ=AJ,
        R=R,
        I=len(cl),
        logpass=round(worst, 3),
        logpin=round(float(pe), 2),
        b=round((n0 + n1) / kap, 1),
        native=n0 + n1 + sum(x // 2 for x in ns) + ceil(t1 / 2) + o,
    )


def shapes(nmax, tl, th):
    for t in range(tl, th):
        for h in range(1, 13):
            for r in range(t):
                for f in ((3, 2) if r else (3,)):
                    ns = [3**h] * (t - r) + [f * 3**h] * r
                    if sum(ns) <= nmax:
                        yield ns, t * h + r
            ns = [2 * 3**h] * t
            if sum(ns) <= nmax:
                yield ns, t * h + t


# two heights: full strata at the lower one, the remaining leaves shared equally at the upper one
def filled(nmax):
    for t in range(4, 60):
        for h in range(1, 13):
            if t * 3**h <= nmax:
                yield [3**h] * t, t * h
            for r in range(1, t + 1):
                x = min(3 ** (h + 1), (nmax - (t - r) * 3**h) // r)
                if x > 3**h:
                    yield [3**h] * (t - r) + [x] * r, t * h + r


def job(a):
    lam, b, b0, ub = a
    best = (ub, None)
    n0 = b0 * kap
    for ns, H in shapes(b * kap - n0, 5, 30):
        t = len(ns)
        base = t + H + ceil(t / 2)
        if base + 22 > best[0] or base < 60 or sum(ns) < 1000:
            continue
        for rad in (40, 255):
            G = grid(n0, rad, sum(ns))
            if not G:
                continue
            for s in (200, 150, 120, 100, 86, 75):
                x = ev(n0, rad, s, ns, lam, G, None, best[0])
                if x and x[0] < best[0]:
                    best = x
    return lam, b, best


def tree(b, lam, of, cap=False, john=False):
    B = (1e9,)
    for w in (1, 2, 3, 4):
        bw = 256 + 512 * w
        K = ceil(M / bw)
        for ns, H in filled(b * kap * 768 // bw):
            t = len(ns)
            n = sum(ns)
            ne = t * 2 ** (sum(map(log2, ns)) / t)
            A = floor(ne * 2 ** (-lam / t))
            if cap:
                if ne * 2 ** (-lam / t) >= M / bw:
                    B = min(B, (t * w + H + ceil(t / 2), w, t, H, n))
                continue
            if A < K:
                continue
            L = 1e9 if john else lC(n, K) - lC(A, K)
            if A * A > n * (K - 1):
                L = min(L, log2(n * (A - K + 1) / (A * A - n * (K - 1))))
            if L < 1e8:
                B = min(B, (t * w + H + ceil(t / 2) + of(L), w, t, H, n, A, round(L), of(L)))
    return B


def tj(a):
    b, lam = a
    return (
        b,
        lam,
        'tree',
        tree(b, lam, lambda L: ceil((2 * L + 127) / PIN)),
        'johnson',
        tree(b, lam, lambda L: 1, john=True)[:5],
        'cap',
        tree(b, lam, 0, True),
        'rbr+4',
        tree(b, lam + 4, lambda L: max(1, ceil(2 * L / (PIN - 134))))[0],
    )


if __name__ == '__main__':
    print('logL', [(s, round(LL(s), 1), round(A / (M / 768), 2)) for A, s in ST], 'pin', PIN)

    def shape(t, H, n):
        return [ns for ns, h in shapes(n, t, t + 1) if h == H and sum(ns) == n][0]

    for b, b0, rad, s, t, H, n, t0 in (
        (16, 12, 255, 200, 14, 67, 2916, 59),
        (24, 18, 255, 200, 14, 70, 3402, 41),
        (32, 20, 255, 200, 12, 70, 7776, 36),
        (48, 24, 40, 120, 10, 67, 17496, 37),
        (64, 36, 40, 120, 10, 69, 20412, 29),
        (128, 48, 40, 150, 9, 71, 54675, 25),
        (256, 48, 40, 150, 8, 69, 118098, 24),
        (1024, 64, 40, 120, 7, 70, 413343, 20),
    ):
        print(
            'row',
            b,
            ev(b0 * kap, rad, s, shape(t, H, n), 84, None, t0),
            'bias2^-32',
            ev(b0 * kap, rad, s, shape(t, H, n), 84, None, t0, 1e9, 2**-32)[1]['logpass'],
            flush=True,
        )
    for c, t in ((2, 8), (3, 4), (4, 3)):
        A = 746 * c
        e = (c - 1) * t
        h = int((2**128 // A) ** (1 / e))
        while A * h**e > 2**128:
            h -= 1
        print(
            'lower',
            c,
            A,
            h,
            h <= p,
            round(c * t * log2(h), 2),
            all(cc * 746 * (50 - cc) > (cc - 1) * (k - cc + 1) for cc in range(2, c + 1)),
        )
    for a in (1, 2, 3, 4, 5):
        z = (k - 8) // (48 * a)
        A = (a + 1) * z
        h = int((2**128 // A) ** 0.125)
        while A * h**8 > 2**128:
            h -= 1
        print('lower-linear', a, A, round(A / (M / 768), 3), h <= p, round(8 * (a + 1) * log2(h), 2))
    print('restart', [(o, round(1 - (p / 65536) ** (32 * o), 3)) for o in (7, 11, 13)], 'k log p', k * log2(p))
    with Pool() as P:
        for x in P.imap(tj, [(b, lam) for lam in (84, 104) for b in (16, 24, 32, 48, 64, 128, 256, 1024)]):
            print(x, flush=True)
        if 'search' not in sys.argv:
            sys.exit()
        J = [
            (lam, b, b0, ub)
            for lam, b, ub in ((104, 16, 200), (104, 32, 168), (104, 64, 151), (104, 256, 143), (104, 1024, 136))
            for b0 in (12, 14, 18, 20, 24, 28, 36, 48, 64, 80)
            if b0 < b and (b <= 64 or b0 >= 28) and 4 * b0 >= min(b, 64)
        ]
        R = {}
        for lam, b, x in P.imap(job, J):
            if x[1] and x[0] < R.get((lam, b), (1e9,))[0]:
                R[lam, b] = x
        for key in sorted(R):
            print('search', key, R[key], flush=True)
