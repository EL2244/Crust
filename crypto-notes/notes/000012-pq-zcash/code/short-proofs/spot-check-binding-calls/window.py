# Window condition on the shapes of shapes.txt: Sigma_s in exact integers, binomial moments in floating point with a
# Chernoff tail, int64 min-plus recursion.
# Build the kernel first: gcc -O3 -shared -fPIC minplus.c -o minplus.so
import sys, math, re, numpy as np, ctypes, os
from scipy.special import gammaln, logsumexp
from multiprocessing import Pool

C = 768 - 128
X = 74
LAM = 133
G = 3000
lib = ctypes.CDLL('./minplus.so')
# fmt: off
TH = [
    0.02, 0.15, 0.3, 0.5, 0.7, 0.9, 1.2, 1.5, 1.8, 2.2, 2.6, 3.1, 3.7, 4.4, 5.2, 6.2, 7.5, 9, 11, 13, 16, 20, 24, 30,
    38, 50, 64, 85, 110, 150,
]
# fmt: on


def sups(n, s, cs):
    out = {}
    need = set(cs) | set(c - 1 for c in cs if c > 0)
    b = 1
    mx = max(need)
    for c in range(mx + 1):
        if c in need:
            out[c] = min(s * n, (b - 1).bit_length() + s * (n - c))
        b = b * (n - c) // (c + 1)
    return out


def g(n, s, c, ths):
    if c >= n:
        return np.zeros(len(ths))
    m = n - c
    rho = 2.0**-s
    mu = m * rho
    top = int(min(m, 8 * mu + 2500))
    x = np.arange(0 if c > 0 else 1, top + 1)
    lp = gammaln(m + 1) - gammaln(x + 1) - gammaln(m - x + 1) + x * math.log(rho) + (m - x) * math.log1p(-rho)
    lr = np.log((c + x) / n)
    v = logsumexp(lp[None, :] + np.array(ths)[:, None] * lr[None, :], axis=1)
    if top < m:
        v = np.logaddexp(v, top * math.log(math.e * mu / top))
    return np.minimum(0, v / math.log(2))


def table(a):
    n, s = a
    lo = []
    hi = []
    c = 0
    while c <= n:
        st = 1 if min(c, n - c) < 200 else int(0.008 * min(c, n - c))
        h = min(n, c + st - 1)
        lo.append(c)
        hi.append(h)
        c = h + 1
    sp = sups(n, s, lo)
    o = 3 + (n).bit_length() if (n + 1) & n else 3 + (n + 1).bit_length() - 1
    assert o == 3 + math.ceil(math.log2(n + 1))
    S = np.array([sp[c] + o for c in lo])
    SX = np.array([sp[max(c - 1, 0)] + o for c in lo])
    GH = np.array([g(n, s, c, TH) for c in hi])
    return np.array(lo), S, SX, GH


P = lambda a: a.ctypes.data_as(ctypes.c_void_p)


def run(a):
    t, tabs, lam = a
    step = (LAM + TH[t] * lam) / G
    F0 = np.full(G, C - X, dtype=np.int64)
    F1 = F0.copy()
    marg = []
    for lo, S, SX, GH in tabs:
        l = np.floor(-(GH[:, t] + 1e-7) / step).clip(0, G + 1).astype(np.int64)
        k = l < G
        marg.append(int(min((F1[G - 1 - l[k]] - S[k]).min(), (F0[G - 1 - l[k]] - SX[k]).min())))
        a0 = np.full(G, 1 << 60, dtype=np.int64)
        a1 = a0.copy()
        np.minimum.at(a0, l[k], (C * lo - S)[k])
        np.minimum.at(a1, l[k], (C * lo - SX)[k])
        R0 = np.empty(G, dtype=np.int64)
        R1 = R0.copy()
        lib.mp(P(F0), P(F1), P(a0), P(a1), P(R0), P(R1), G)
        F0, F1 = R0, R1
    return marg, int(F1[G - 1])


if __name__ == '__main__':
    pool = Pool(int(os.environ.get('JOBS', 1)))
    margins = []
    for line in open(sys.argv[1] if len(sys.argv) > 1 else 'shapes.txt'):
        m = re.match(r"v=(\d+) lam'=(\d+)", line)
        if not m:
            continue
        v, lam = int(m[1]), int(m[2])
        d = [tuple(map(int, w.split('x'))) for w in line.split(':')[1].split()]
        u = sorted(set(d))
        tb = dict(zip(u, pool.map(table, u)))
        tabs = [tb[x] for x in d]
        r = pool.map(run, [(t, tabs, lam) for t in range(len(TH))])
        mg = np.array([x[0] for x in r])
        best = mg.max(axis=0)
        margins.append(best.min())
        Ms = [x[1] for x in r]
        M = max(Ms)
        print(
            'v',
            v,
            'lam',
            lam,
            'all T ok' if best.min() >= 0 else 'FAIL',
            'min margin bits',
            best.min(),
            'at j',
            int(best.argmin()),
            'Mmax',
            M,
            'log2 %.3f' % math.log2(M),
            'theta',
            TH[int(np.argmax(Ms))],
            'p',
            1 + sum(n for n, s in d),
            'digest bits',
            sum(n * s for n, s in d),
            'coin bits',
            round(sum(math.log2(n) for n, s in d)),
            'log salted cost %.1f' % math.log2(sum(n * 2**s for n, s in d)),
            flush=True,
        )
    sys.exit(0 if margins and min(margins) >= 0 else 1)
