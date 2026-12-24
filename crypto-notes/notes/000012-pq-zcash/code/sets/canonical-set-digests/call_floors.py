# Lower bounds on hash calls for links and held unions (Theorems 1 and 2; "floor" in the output), and the longest advice
# that Theorem 3 excludes. These are bounds on queries, against attackers with unlimited computation.
# Every union and advice row that has a bound ends with the interval proof of the two-point inequality at its
# parameters.
import math, numpy as np
from math import log2, lgamma, log
from scipy.stats import binom, poisson, gamma as Gam
from scipy.linalg import expm
from multiprocessing import Pool
from two_point import th_, prove

lC = lambda a, b: (lgamma(a + 1) - lgamma(b + 1) - lgamma(a - b + 1)) / log(2)


def dilution(e, kap, lR, lN):
    th, x = th_(e, kap)
    return 2.0 ** (lN + th * (log2(th / math.e) - lR))


def bk(e, lR, lN, g, lo=1.0):
    hi = lo + 11.0
    if dilution(e, lo, lR, lN) > g:
        return None
    for _ in range(10):
        m = round((lo + hi) / 2 * 64) / 64
        if th_(e, m)[0] > 0 and dilution(e, m, lR, lN) <= g:
            lo = m
        else:
            hi = m
    return lo


def wa(i, a):
    return np.log2(a + (1 - a) * 2.0**i) / a - (1 - a) * i / a


def dp(q, bud, l, b, a, f, atom, pw, sig, step):
    g = np.concatenate([np.arange(0, 12, step), np.arange(12, 40, 0.25), np.arange(40, sig + 1, 2.0)])
    A = [l + f / a]
    K = l
    while True:
        c = b + 1 + log2(min(1, sig / A[-1]))
        if K + c > bud:
            break
        K += c
        A.append(A[-1] + c)
    m = len(A) - 1
    if m < 1:
        return None
    A = np.array(A)
    z = A[:m] ** -pw
    z = z / z.sum() * (1 - atom)
    J = np.arange(q + 1)
    P = 2.0 ** (-np.minimum(np.outer(J, g[1:]), 1000.0))
    W = np.outer(J, wa(g[:-1], a))
    v = atom * 2.0 ** (-np.minimum(J * sig, 1000.0))
    for i in range(m - 1, -1, -1):
        d = np.zeros(q + 1)
        d[1:] = v[:-1] - v[1:]
        v = v + np.min(z[i] * P + np.minimum(W / A[i], 1) * d[:, None], axis=1)
    return v, np.append(z, atom), m, K


def tail(z, x):
    z = z + 1e-9
    if len(z) < 200:
        Q = np.diag(-1 / z) + np.diag(1 / z[:-1], 1)
        return float(expm(Q * x)[0].sum()) + 1e-6
    th = np.linspace(0.01, 0.999 / z.max(), 600)
    return float(np.exp(np.min(-th * x - np.log(1 - np.outer(th, z)).sum(1))))


XS = (1.4, 1.6, 1.8, 2.0, 2.2)


def table(k, l, b, sig, lB, q=30, step=0.04, grid=None):
    # lB = log of the number of retries paid for (= xK). returns list of (cost[j], tau, params)
    out = []
    for a, at, pw in grid or [
        (a, at, pw) for a in (0.15, 0.2, 0.25, 0.3, 0.4, 0.5) for at in (0.03, 0.1, 0.2) for pw in (0.5, 1.0)
    ]:
        f = lB + 6 + log2(k / b + 1)
        r = dp(q, k - 2 * lB - 6, l, b, a, f, at, pw, sig, step)
        if r is None:
            continue
        v, z, m, Km = r
        for x in XS:
            K = 2.0**lB / x
            num = 1024 / 1023 / K + m * 2.0**-f + K * 2.0 ** (Km - k) + math.exp(-100)
            out.append((num / np.maximum(v, 1e-300), tail(z, x), (a, at, pw, x, m, round(f, 2))))
    return out


def pool_size(n, be, tl):
    # largest pool size O <= n/be with P(Binomial(O,be) > n) <= tl
    lo, hi = n, int(n / be)
    while lo < hi:
        m = (lo + hi + 1) // 2
        if binom.sf(n, m, be) <= tl:
            lo = m
        else:
            hi = m - 1
    return lo


def sizes(kap, n, tl=0.012):
    be = 2.0**-kap
    al = be / 2
    O = pool_size(n, be, tl)
    s0 = binom.ppf(tl, O, al)
    s1 = binom.isf(tl, O, al)
    g0 = binom.ppf(tl, O, be)
    a1 = al / (1 - al)
    xi = 2 * binom.cdf(s0 - 1, O, al) + 2 * binom.sf(s1, O, al) + binom.cdf(g0 - 1, O, be) + binom.sf(n, O, be)
    return (
        O,
        s0,
        s1,
        g0,
        xi,
        s0 * log2(1 / a1) + (O - s1 - s0) * log2(1 / (1 - a1)),
        g0 * log2(1 / be) + (O - g0) * log2(1 / (1 - be)),
    )


def union(args):
    lN, lT, lqP, l, b, sig, n = args
    N = 2.0**lN
    qP = 2 * N if lqP is None else max(2 * N, 2.0**lqP)
    res = []
    for g, fr in ((0.3, 0.25), (0.2, 0.25), (0.38, 0.5), (0.15, 0.125), (0.25, 0.125), (0.3, 0.5)):
        lR = lT + log2(fr) - lN
        kap = bk(0.5, lR, lN, g)
        if kap is None:
            continue
        O, s0, s1, g0, xi, kin, kout = sizes(kap, n)
        gg = dilution(0.5, kap, lR, lN)
        p0 = 1 - 2 * (gg + 0.003) - xi - 0.004
        base = 0.025 + 1e4 * N * N / 2.0**lR / 0.002**2 + (1 - p0) ** 100 + 1e-9
        tb = [
            table(k, l, b, sig, lT + log2(1 - fr) - log2(z) - 0.001)
            for k, z in ((kin, 2 * N + qP + 64), (kout, 3 * N + qP + 64))
        ]
        if not tb[0] or not tb[1]:
            continue
        for tm in (0.01, 0.02, 0.04, 0.06, 0.09, 0.13):
            X = []
            for t in tb:
                c = [u for u in t if u[1] <= tm]
                if not c:
                    X = None
                    break
                M = np.array([u[0] for u in c])
                X.append((M.min(0), [c[i][2] for i in M.argmin(0)]))
            if not X:
                continue
            room = (0.5 - base - tm) * p0
            s = max(
                (i + j + h + 3, round(log2(room / (X[0][0][i] + X[0][0][j] + X[1][0][h])), 2), i, j, h)
                for i in range(31)
                for j in range(i + 1)
                for h in range(31)
                if X[0][0][i] + X[0][0][j] + X[1][0][h] <= room
            )
            # fmt: off
            res.append((
                s, tm, round(gg, 4), fr, kap, O, int(s0), int(s1), int(g0), round(xi, 4), int(kin), int(kout),
                round(p0, 3), X[0][1][s[2]], X[0][1][s[3]], X[1][1][s[4]],
            ))
            # fmt: on
    if not res:
        return ('union', args, 'needs beta>1/2')
    r = max(res)
    th, x = th_(0.5, r[4])
    return ('union', args, r, round(float(th), 5), round(float(x), 3), prove(0.5, r[4], th, x))


def link_retry(args):
    lN, lT, l, b, sig, k = args
    N = 2.0**lN
    t = table(
        k,
        l,
        b,
        sig,
        lT - log2(3 * N + 64) - 0.001,
        step=0.05,
        grid=[(a, at, 1.0) for a in (0.2, 0.35, 0.5) for at in (0.03, 0.1)],
    )
    return (
        'link with retries',
        args,
        max(
            (j + 1, round(log2((0.5 - 1e-4 - u[1]) / u[0][j]), 2), u[2])
            for u in t
            for j in range(31)
            if u[0][j] + u[1] + 1e-4 <= 0.5
        ),
    )


def link_once(args):
    lam, l, b, sig, k = args
    o = []
    for a in (0.1, 0.15, 0.2, 0.35):
        for at in (0.1, 0.3, 0.5):
            f = lam + 8 + log2(k / b * 1.1)
            v, z, m, Km = dp(60, k - lam - 8, l, b, a, f, at, 1.0, sig, 0.04)
            e = 0.99 * (v - m * 2.0**-f) - 2.0 ** (Km - k) - 2.0 ** (-lam - 8)
            j = int(np.argmax(e <= 2.0**-lam))
            o.append((j, round(lam + log2(e[j - 1]), 2), a, m))
    return ('link one attempt', args, max(o))


def advice(args):
    lN, lT, l, q, n = args
    N = 2.0**lN
    z = 2 * N + q
    c = lT - log2(3) - 0.001
    best = (0,)
    for e in (0.25, 0.3, 0.35, 0.4):
        kap = bk(e, c - lN, lN, 0.4, 0.5)
        if kap is None:
            continue
        be = 2.0**-kap
        al = e * be
        tl = 0.005 / 3
        O = pool_size(n, be, tl)
        s0 = binom.ppf(tl, O, al)
        s1 = binom.isf(tl, O, be - al)
        a1 = al / (1 - be + al)
        assert a1 < 0.5
        k = s0 * log2(1 / a1) + (O - s1 - s0) * log2(1 / (1 - a1))
        lK = c - log2(z)
        Lam = lK - log2(20.1)
        jj = math.ceil(Lam * log(2) + 4)
        a = c - lN - log2(jj + 1)
        for J in range(1, min(40, q // 2) + 1):
            y = J * 1.0
            while poisson.cdf(J - 1, y) >= 0.1:
                y += 0.01
            f = log2(40 * (J + 1))
            mu = math.floor((J + 1) * a - lC(q, J + 1) - f)
            E = mu + lC(q, J) + f
            B = k - Lam - lK - 6 - l - E
            if B <= 0:
                break
            aa = a + 1.45
            bb = 3 * a
            m = ((-bb + math.sqrt(bb * bb + 4 * aa * B)) / (2 * aa)) ** 2
            g = y / m
            r = 1 + 1 / (g * N)
            if r**J > 2:
                continue
            lr = max(j * log2(1 + g * N * (E / j / a) ** 2) - Gam.ppf(0.049 / J, j) * 1.44 / r for j in range(1, J + 1))
            if lr < Lam:
                # fmt: off
                best = max(best, (
                    mu, round(Lam - lr, 2), J, round(a, 2), round(Lam, 2), round(m, 1), round(g, 4), e, kap, O, int(k),
                ))
                # fmt: on
    th, x = th_(best[7], best[8])
    return ('advice', args, best, round(float(th), 5), round(float(x), 3), prove(best[7], best[8], th, x))


def plain(v):
    return tuple(plain(x) for x in v) if isinstance(v, tuple) else v.item() if isinstance(v, np.generic) else v


def run(t):
    return plain(t[0](t[1]))


if __name__ == "__main__":
    n = 8191
    k = lC(2.0**40, n) + 215 * n - 1  # lower bound on log C(2^255,n)
    Ns = (13, 15, 17, 18, 20, 22, 24)
    jobs = [
        (union, (x, lT, lq, l, b, s, n))
        for lT, lq, l, b, s in (
            (127, None, 256, 768, 256),
            (127, 24, 256, 768, 256),
            (127, None, 256, 896, 512),
            (127, None, 384, 1152, 384),
            (127, None, 8192, 768, 256),
            (111, None, 256, 768, 256),
        )
        for x in Ns
    ]
    jobs += [
        (union, (19, 127, None, 256, 768, 256, n)),
        (union, (13, 127, None, 256, 768, 256, 2048)),
        (union, (13, 127, None, 256, 768, 256, 4096)),
    ]
    jobs = (
        [
            (link_once, (128, 256, 768, 256, k)),
            (link_once, (256, 384, 1152, 384, k)),
            (link_once, (128, 256, 896, 512, k)),
        ]
        + [(link_retry, (x, 127, 256, 768, 256, k)) for x in (13, 18, 24)]
        + [
            (advice, (x, 125, l, q, n))
            for l, q in ((256, 64), (8192, 64), (256, 1024), (256, 65536), (384, 64))
            for x in (13, 15, 17, 18, 20, 22, 24)
        ]
        + jobs
    )
    print('k', k)
    print('# link one attempt: (lambda,l,b,sigma,k), (floor, slack bits, a, m)')
    print('# link with retries: (log N,log T,l,b,sigma,k), (floor, slack bits, parameters)')
    print(
        '# advice: (log N,log T,l,q,n), (mu, slack bits, J, a, Lambda, m, g, alpha/beta, log 1/beta, pool, k), theta, xi, proof'
    )
    print(
        '# union: (log N,log T,log qP,l,b,sigma,n), ((floor, slack bits, q1,q2,q3), tau, g, rN/T, log 1/beta, pool, s0,s1,g0, size loss, k1,k3, p0, parameters), theta, xi, proof'
    )
    with Pool() as p:
        for r in p.imap(run, jobs):
            print(r, flush=True)
