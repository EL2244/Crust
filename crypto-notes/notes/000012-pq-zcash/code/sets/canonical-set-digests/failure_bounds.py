# Failure bounds of the union, link and advice rows of call_floors.out in high precision, with exact binomial and
# exponential tails
from mpmath import mp, mpf, log, exp, e as E, binomial, loggamma, ceil, floor, sqrt
import numpy as np, math

mp.dps = 40
L2 = lambda x: log(x, 2)


def V(q, l, b, sig, a, f, zeta):
    m = len(zeta) - 1
    K = [l]
    A = []
    for i in range(m):
        A.append(K[-1] + f / a)
        K.append(K[-1] + b + 1 + min(0, math.log2(sig / A[-1])))
    g = np.unique(np.concatenate([np.linspace(0, 16, 3201), np.linspace(16, sig, 2001)])).astype(np.longdouble)
    w = (np.log2(a * np.exp2(-g) + (1 - a)) + g) / a - (1 - a) / a * g
    w = np.maximum(w - 1e-15, 0)
    v = np.array([zeta[m] * np.exp2(np.longdouble(-j * sig)) for j in range(q + 1)], dtype=np.longdouble)
    for i in range(m - 1, -1, -1):
        nv = v.copy()
        nv[0] = zeta[i] + v[0]
        for j in range(1, q + 1):
            r = np.minimum(1, j * w[:-1] / A[i])
            nv[j] = np.min(zeta[i] * np.exp2(-j * g[1:]) + (1 - r) * v[j] + r * v[j - 1])
        v = nv
    return v, K[m], A


def zet(l, b, sig, a, f, m, at, pw):
    _, _, A = V(0, l, b, sig, a, f, [1 / (m + 1)] * (m + 1))
    z = np.array(A) ** -pw
    return list(z / z.sum() * (1 - at)) + [at]


def tail(z, x):
    mp.dps = 400
    lam = [1 / (mpf(float(t)) + mpf(10) ** -9) for t in z]
    s = 0
    for i, li in enumerate(lam):
        p = mpf(1)
        for j, lj in enumerate(lam):
            if j != i:
                p *= lj / (lj - li)
        s += p * exp(-li * x)
    mp.dps = 40
    return +s


def cdf(k, n, p):
    lo = max(0, int(n * p - 40 * math.sqrt(n * p)))
    t = exp(loggamma(n + 1) - loggamma(lo + 1) - loggamma(n - lo + 1) + lo * log(p) + (n - lo) * log(1 - p))
    s = t
    for i in range(lo, k):
        t *= mpf(n - i) / (i + 1) * p / (1 - p)
        s += t
    return s


def HC(al, be, th, xi):
    y = np.concatenate([-np.logspace(-2, 2.5, 4000), np.logspace(-2, 2.7, 6000)])
    ee = al / be
    r = 1 / (xi + th)
    Lf = xi * np.logaddexp(np.log(1 - be), np.log(be) + np.logaddexp(np.log(1 - ee), np.log(ee) + y) / xi)
    R = np.logaddexp(np.log(1 - al), np.log(al) + r * y) / r
    return float(np.min((R - Lf) / np.minimum(1, y * y)))


def U(lN, kap, th, xi, fr, O, s0, s1, g0, qs, par, l=256, b=768, sig=256, n=8191, lT=127, lq=None):
    N = mpf(2) ** lN
    T = mpf(2) ** lT
    be = mpf(2) ** -kap
    al = be / 2
    r = T * fr / N
    g = N * (th / (E * r)) ** th
    es = 2 * cdf(s0 - 1, O, al) + 2 * (1 - cdf(s1, O, al)) + cdf(g0 - 1, O, be) + 1 - cdf(n, O, be)
    a1 = al / (1 - al)
    k1 = -s0 * L2(a1) - (O - s0 - s1) * L2(1 - a1)
    k3 = -g0 * L2(be) - (O - g0) * L2(1 - be)
    p0 = 1 - 2 * (g + 0.003) - es - 0.004
    P = 0
    tm = 0
    qP = 2 * N if lq is None else max(2 * N, mpf(2) ** lq)
    for q, k, z, (a, x, m, f) in zip(qs, (k1, k1, k3), (2 * N + qP + 64, 2 * N + qP + 64, 3 * N + qP + 64), par):
        K = (T * (1 - fr) - 100 * (3 * N + qP + 64) - 101 * 1024 * z * N - m) / (x * z)
        zz = zet(l, b, sig, a, f, m, 0.2, 0.5)
        v, Km, _ = V(q, l, b, sig, a, f, zz)
        P += (1024 / mpf(1023) / K + m * mpf(2) ** -f + K * mpf(2) ** (Km - k) + exp(-100)) / mpf(float(v[q]))
        tm = max(tm, tail(zz, x))
    fail = 0.025 + 2.5e9 * N * N / r + (1 - p0) ** 100 + tm + P / p0
    print(
        'union',
        lN,
        lT,
        lq,
        l,
        b,
        n,
        'floor',
        sum(qs) + 3,
        'fail %.4f g %.4f p0 %.4f tau %.4f k %d %d HC %.2e'
        % (fail, g, p0, tm, k1, k3, HC(float(al), float(be), float(th), xi)),
        flush=True,
    )


import ast

for ln in open('call_floors.out'):
    if ln.startswith("('union'") and 'needs' not in ln:
        t = ast.literal_eval(ln)
        a = t[1]
        r = t[2]
        U(
            a[0],
            mpf(r[4]),
            mpf(t[3]) - mpf('0.00001'),
            t[4],
            r[3],
            r[5],
            r[6],
            r[7],
            r[8],
            r[0][2:],
            [(p[0], p[3], p[4], p[5]) for p in r[13:16]],
            a[3],
            a[4],
            a[5],
            a[6],
            a[1],
            a[2],
        )
k = 8191 * 255 - float(loggamma(8192) / log(2)) - 1e-6
print('k', k)
for lam, l, b, sig, m, q in (
    (128, 256, 768, 256, 2631, 28),
    (128, 256, 896, 512, 2248, 27),
    (256, 384, 1152, 384, 1745, 49),
):
    f = lam + 8 + math.log2(m)
    for at in (0.1, 0.3):
        zz = zet(l, b, sig, 0.2, f, m, at, 1.0)
        v, Km, _ = V(q, l, b, sig, 0.2, f, zz)
        print(
            'link',
            lam,
            b,
            at,
            'Km-k',
            round(Km - k),
            '-log success',
            [
                (
                    j,
                    round(
                        float(
                            -np.log2(
                                0.99 * (v[j] - np.longdouble(2) ** (-lam - 8))
                                - np.longdouble(2) ** (Km - k)
                                - np.longdouble(2) ** (-lam - 8)
                            )
                        ),
                        2,
                    ),
                )
                for j in range(q - 4, q)
            ],
            flush=True,
        )
for ln in open('call_floors.out'):
    if ln.startswith("('link with retries'"):
        t = ast.literal_eval(ln)
        lN, lT, l, b, sig, _ = t[1]
        q, _, (a, at, pw, x, m, f) = t[2]
        N = mpf(2) ** lN
        z = 3 * N + 64
        K = (mpf(2) ** lT - z - 101 * 1024 * z * N - m) / (x * z)
        zz = np.array(zet(l, b, sig, a, f, m, at, pw))
        v, Km, _ = V(q - 1, l, b, sig, a, f, zz)
        # Chernoff bound
        th = np.linspace(0.01, 0.999 / (zz.max() + 1e-9), 2000)
        tau = float(np.exp(np.min(-th * x - np.log(1 - np.outer(th, zz + 1e-9)).sum(1))))
        print(
            'link with retries',
            lN,
            'floor',
            q,
            'fail %.4f tau %.4f'
            % (
                1e-4
                + tau
                + (1024 / mpf(1023) / K + m * mpf(2) ** -f + K * mpf(2) ** (Km - k) + exp(-100)) / mpf(float(v[q - 1])),
                tau,
            ),
            flush=True,
        )
for ln in open('call_floors.out'):
    if ln.startswith("('advice'"):
        t = ast.literal_eval(ln)
        lN, lT, l, q, n = t[1]
        mu, _, J, _, _, _, _, ee, kap, O, _ = t[2]
        th = mpf(t[3]) - mpf('0.00001')
        N = mpf(2) ** lN
        z = 2 * N + q
        T = mpf(2) ** 125
        be = mpf(2) ** -kap
        al = ee * be
        r = floor(T / 3 / N * 0.999)
        g = N * (th / (E * r)) ** th
        from scipy.stats import binom, gamma

        s0 = int(binom.ppf(0.005 / 3, O, float(al)))
        s1 = int(binom.isf(0.005 / 3, O, float(be - al)))
        es = cdf(s0 - 1, O, al) + 1 - cdf(s1, O, be - al) + 1 - cdf(n, O, be)
        a1 = al / (1 - be + al)
        k = -s0 * L2(a1) - (O - s0 - s1) * L2(1 - a1)
        Lam = L2(T / 3 * 0.9995 / z / 20.1)
        K = ceil(20.1 * 2**Lam)
        a = L2(T / 3 * 0.9995 / N / ceil(Lam * log(2) + 5))
        tot = r * N + ceil(Lam * log(2) + 5) * ceil(N * 2**a) + (K + 1) * z + 3 * N
        f = L2(40 * (J + 1))
        c1 = (J + 1) * a - mu - L2(binomial(q, J + 1)) - f
        Ee = mu + L2(binomial(q, J)) + f
        y = gamma.ppf(0.9001, J)
        B = k - Lam - L2(K) - 6 - l - Ee
        m = ((-3 * a + sqrt(9 * a * a + 4 * (a + 1.45) * B)) / (2 * (a + 1.45))) ** 2
        et = y / m
        rr = 1 + 1 / (et * N)
        c3 = Lam - max(
            j * L2(1 + et * N * (Ee / j / a) ** 2) - 1.44 / rr * gamma.ppf(0.049 / J, j) for j in range(1, J + 1)
        )
        print(
            'advice',
            lN,
            l,
            q,
            mu,
            'target-count slack %.2f ratio slack %.2f g %.3f es %.4f T %.4f r^J %.3f HC %.1e'
            % (c1, c3, g, es, tot / T, rr**J, HC(float(al), float(be), float(th), t[4])),
            flush=True,
        )
