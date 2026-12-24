"""The bound of proofs/lower-bounds/masked-sharing.md: Gram matrices that permutations fix, chain values, and the counts of Theorem 1 and Corollary 2."""
import itertools
from fractions import Fraction
from math import comb, exp, log, pi, sqrt

import numpy as np
from scipy.optimize import minimize
from scipy.special import log_ndtr


def johnson(T, N):
    k = T - 1; nU = comb(N, k); kk = min(k, N - k)
    d = [comb(N, m) - (comb(N, m - 1) if m else 0) for m in range(kk + 1)]
    E = lambda i, m: sum((-1)**j * comb(m, j) * comb(k - m, i - j) * comb(N - k - m, i - j) for j in range(i + 1))
    P = np.array([[float(Fraction(d[m] * E(i, m), nU * comb(k, i) * comb(N - k, i))) for i in range(kk + 1)] for m in range(kk + 1)])
    return nU, np.array(d, float), P
def table(T, N, gam):  # products of the means over outsiders, by |A|, |A'|, |A cap A'|
    o = N - T; M = min(T, o + 1); G = np.zeros((M + 1,) * 3)
    for a in range(1, M + 1):
        for b in range(1, M + 1):
            for c in range(max(0, a + b - T), min(a, b) + 1):
                G[a, b, c] = sum(comb(a - 1, t) * comb(o - a + 1, b - 1 - t) / comb(o, b - 1) * gam[a + b - c - t - 1]
                                 for t in range(min(a, b)) if comb(o - a + 1, b - 1 - t))
    return G
def best_sharing(T, N):
    nU, d, P = johnson(T, N); o = N - T; M = min(T, o + 1); nr = []
    for p in P:
        G = table(T, N, p)
        nr.append(max(0, sum(comb(T - 1, a - 1) * comb(a - 1, c - 1) * comb(T - a, b - c) * comb(o, a - 1) * comb(o, b - 1) * G[a, b, c] / (a * b)
                             for a in range(1, M + 1) for b in range(1, M + 1) for c in range(max(1, a + b - T), min(a, b) + 1))))
    nr = np.array(nr); g = np.sqrt(nr / d)
    return np.sum(np.sqrt(d * nr))**2 / nU, g * nU / np.sum(g * d)
def chain(T):
    cur = [frozenset([x]) for x in range(T)]; ch = [cur]
    while len(cur) > 3:
        nx = [cur[i] | cur[i + 1] for i in range(0, len(cur) - 1, 2)]
        if len(cur) % 2: nx[-1] |= cur[-1]
        ch.append(nx); cur = nx
    if len(cur) == 3: ch.append([cur[0] | cur[1], cur[2]])
    return ch + [[frozenset(range(T))]]
def build(T, N, last):  # the last level takes only coalitions that miss at most 'last' signers
    nU, d, P = johnson(T, N); M = min(T, N - T + 1); ch = chain(T); seen = set(); cur = []; cnt = []
    for r, p in enumerate(ch):
        for B in p:
            for m in range(1, min(M, len(B), last if r == len(ch) - 1 else M) + 1):
                for A in map(frozenset, itertools.combinations(sorted(B), m)):
                    if A not in seen: seen.add(A); cur.append(A)
        cnt.append(len(cur))
    bits = np.array([sum(1 << x for x in A) for A in cur]); sz = np.array([len(A) for A in cur])
    inter = np.bitwise_count(bits[:, None] & bits[None, :])
    Gm = [table(T, N, p)[sz[:, None], sz[None, :], inter] for p in P]
    def proj(p):
        Q = np.zeros((T, T))
        for B in p: Q[np.ix_(sorted(B), sorted(B))] = 1 / len(B)
        return Q
    R = []
    for r, p in enumerate(ch):
        w, U = np.linalg.eigh(proj(p) - (proj(ch[r + 1]) if r + 1 < len(ch) else 0))
        R.append(np.array([U[min(A), w > 0.5] for A in cur[:cnt[r]]]))
    return nU, d, Gm, cnt, R, sz
def value(g, T, B, mu1, mu, th=0.0):  # chain value plus th times its first level
    nU, d, Gm, cnt, R, sz = B; G = sum(a * x for a, x in zip(g, Gm)) + np.diag(np.where(sz == 1, mu1, mu))
    tot = 0; gr = np.zeros(len(g))
    for c, r in zip(cnt, R):
        s = np.linalg.solve(G[:c, :c], r); tot += np.sum(s * r)
        for m, x in enumerate(Gm): gr[m] -= np.sum(s * (x[:c, :c] @ s))
    I = np.linalg.inv(G[:T, :T]); tot += th * np.trace(I)
    for m, x in enumerate(Gm): gr[m] -= th * np.sum(I * (x[:T, :T] @ I))
    return tot / T, gr / T, 1 / np.linalg.eigvalsh(G[:T, :T])
def least(T, N, B, mu1, mu, th=0.0):  # least chain value over all invariant Gram matrices; a lower value by convexity
    nU, d = B[0], B[1]; g0 = best_sharing(T, N)[1]
    def f(x):
        w = np.exp(x - x.max()); w /= w.sum(); g = nU * w / d
        v, gr, _ = value(g, T, B, mu1, mu, th); a = gr * g
        return v, a - w * a.sum()
    x = minimize(f, np.log(g0 * d / nU), jac=True, method='L-BFGS-B', options=dict(maxiter=150, ftol=1e-12, gtol=1e-9)).x
    w = np.exp(x - x.max()); w /= w.sum(); g = nU * w / d; v, gr, _ = value(g, T, B, mu1, mu, th)
    return v + min(gr * nU / d) - gr @ g, v
_x, _w = np.polynomial.legendre.leggauss(80); GX, GW = 3 * (_x + 1), 3 * _w
tail = lambda K: (K + GX, GW * np.exp(-(K + GX)**2 / 2 - 0.5 * log(2 * pi) - log_ndtr(-K)))
def depth(K, k): y, w = tail(K); return float(np.sum(w * y**(-k)))**(-1 / k)
def both(K, t): y, w = tail(K); return float(np.sum(w * np.exp(log_ndtr(-(K - t * y) / sqrt(1 - t * t)) - log_ndtr(-K))))
tau, n = 49, 256
def shift(r1, r2, s1, s2):
    a = [n * tau * r1**2 / s1**2] * 5 + [n * tau * r2**2 / s2**2] * 6
    return sqrt(sum(a)), [x / sum(a) for x in a]
def spread(T, N, B, mu1, mu, sp):
    o = N - T; cnt, sz = B[3], B[5]; q = 1 / (1 - 1 / (2 * sp))
    nu = np.where(sz == 1, 1 + 1 / mu1, 1 + 1 / (mu * np.array([comb(o, m - 1) for m in sz]))); mult = np.array([comb(o, m - 1) for m in sz])
    return sum(np.sum((mult * nu**(q / 2))[:c])**(2 / q) for c in cnt[1:])


def attempts(T, F, b0, W, eps, inv, late, smax, S, cuts=np.arange(6.5, 8.4, 0.05)):
    """Theorem 1: 1/lambda <= inv, late share <= late, largest share of an eigenvalue on the first level <= smax."""
    best = 0; b2 = T * T * F * b0 * b0; l2 = b2 * tau * max(W) / n
    for K in cuts:
        Bq = exp(-log_ndtr(-K) / 2); x1 = (sqrt(2) * Bq if late else 1 + Bq) * sqrt(T * eps * inv)
        if x1 >= 0.9: continue
        for ap in ([8, 16] if late else [np.inf]):
            a = 1 / (1 - 1 / ap)
            def room(k):
                J = max(1, k * a / 2)
                if 2 * J * tau * max(W) >= n: return 0
                g1, g2 = (sum(w * log(1 - 2 * J * tau * w * s / n) for w in W if w) for s in (smax, 1))
                return depth(K, k) * sqrt(b2) * exp(((1 - late) * g1 + late * g2) / 2)
            kap = 1.0
            for _ in range(8): kap = max(room(kap), 1e-3)
            kap *= 1 - 1e-6
            if kap > room(kap) or (late and 2 * ap * l2 >= 1): continue
            extra = 2 * l2 - log(1 - 2 * ap * l2) / (2 * ap) if late else 0
            for sp in ([1.05, 1.1, 1.2] if late else [1]):
                x2 = 0
                if late:
                    s = sp / (sp - 1)
                    if (s * s - s) * l2 >= 0.9 or (2 * sp - 1) * late >= 1: continue
                    x2 = 2 * sqrt(eps * exp(kap)) * (1 - (s * s - s) * l2) ** (-b2 / (4 * s * l2)) * sqrt(both(K, (2 * sp - 1) * late) * S[sp])
                if x1 + x2 < 1: best = max(best, exp(kap - extra) * (1 - x1) * (1 - x1 - x2))
    return best


def universal(T, V, b0, W, eps, mu1, S, steps=16, **kw):
    """Corollary 2: the worst interval of the first level, or one level alone."""
    grid = np.linspace(1 / (1 + mu1), V, steps + 1); out = []
    for lo, hi in zip(grid[:-1], grid[1:]):
        t = T * hi - (T - 1) ** 2 / (T * (1 + mu1))
        out.append(attempts(T, V, b0, W, eps, max(1, (1 + mu1) * t), 1 - lo / V, min(1, t / (T * lo)), S, **kw))
    m = np.linspace(mu1, 1, 4001)
    inv = max(2, ((1 + m[1:]) * np.minimum(1 / m[:-1], T * V - (T - 1) ** 2 / (T * (1 + m[1:])))).max())
    out.append(attempts(T, V, b0, W, eps, inv, 0, min(1, inv / (T * V)), S, **kw))
    return min(out)
