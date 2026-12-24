# Lengths of blind digests that Theorem 4 and Proposition 5 exclude. Only quantum evaluations of the digest are counted:
# the attacker has unlimited computation, and its search takes exponential time. README.md explains the output's labels.
# The formulas are evaluated with integer types and a Cantelli truncation (keeps >= 1/2).
import numpy as np
from math import log2, lgamma, log, sqrt, pi, tan, cos, ceil
from scipy.linalg import eigh_tridiagonal


def ground(F):
    L = int(min(3000, max(40, 9 * F ** (-1 / 3.0))))
    w, v = eigh_tridiagonal(2 + F * np.arange(L), -np.ones(L - 1), select='i', select_range=(0, 0))
    return abs(v[:, 0])


def prof(F, p):
    p1 = ground(F)
    b = len(p) - 1
    L = len(p1)
    S = np.zeros((b + 1, L + b))
    for a in range(b + 1):
        S[a, a : a + L] = p1
    ov = np.ones(b + 1)
    for _ in range(30):
        p0 = (p / ov) @ S
        p0 /= np.linalg.norm(p0)
        ov = S @ p0
    x = np.arange(L + b)
    q = S * p0 / ov[:, None]
    mu = q @ x
    va = q @ (x * x) - mu * mu
    return -np.log2(ov), mu, va


tab = []
for b in range(1, 7):
    for s in (0.5, 0.6, 0.7, 0.8, 0.9, 1, 1.1, 1.2, 1.35, 1.5, 2, 5):
        for c in (b / 2, b / 2 - 0.5, b / 2 - 1):
            if c < 0:
                continue
            y = np.arange(b + 1)
            p = np.exp(-((y - c) ** 2) / 2 / s / s)
            p /= p.sum()
            if p.min() < 1e-4:
                continue
            for F in np.geomspace(1e-6, 1, 130):
                tab.append((p, F) + prof(F, p))


def typ(m, p):
    t = np.floor(m * p).astype(int)
    t[p.argmax()] += m - t.sum()
    return t


def ev(n, m, e):
    p, F, k, mu, va = e
    t = typ(m, p)
    if t @ mu + sqrt(t @ va) > n:
        return None
    return t @ k + 1, (lgamma(m + 1) - sum(lgamma(x + 1) for x in t)) / log(2)  # log 1/Omega, log|Y|


def cost(om, H, eta, mode):
    ln = log2((H + 2) * log(2))
    if mode == 'exact':
        return 2 * om + 5 + ln, H - 3
    if mode == 'avg':
        return 2 * om + 7 + ln, H - 3
    if mode == 'list':
        return 2 * (2 * om + eta + 1) + 3 + log2((2 * H + 2) * log(2)), H - (2 * om + eta + 1)
    if mode == 'weak':
        return 2 * om + 5 + ln + 2 + eta + log2(2 + 2 * 2 ** (eta / 2)), H - 3


def best(n, lam, eta, mode, bmax=9):
    r = (0,)
    for e in tab:
        if len(e[0]) - 1 > bmax:
            continue
        lo, hi = 8, int(n / (e[0] @ e[3])) + 2
        ok = lambda m: (lambda z: z is not None and cost(*z, eta, mode)[0] <= lam)(ev(n, m, e))
        if hi <= lo or not ok(lo):
            continue
        while hi - lo > 1:
            mid = (lo + hi) // 2
            if ok(mid):
                lo = mid
            else:
                hi = mid
        z = ev(n, lo, e)
        l = int(cost(*z, eta, mode)[1])
        if l > r[0]:
            r = (l, l // 8, lo, [int(x) for x in typ(lo, e[0])], round(float(e[1]), 5), round(float(z[0]), 2))
    return r


n = 8191
# 2^126 evaluations is also part (b) at 2^128; 2^114 evaluations are 2^128 oracle queries at N=2^13 (page, Theorem
# 4(a)).
for lam in (128, 126, 114, 112, 64):
    print('exact', lam, best(n, lam, 0, 'exact'), flush=True)
print('avg 128', best(n, 128, 0, 'avg'))
for lam in (128, 114, 64):
    print('b=1', lam, best(n, lam, 0, 'exact', 1), flush=True)
# Proposition 5(b) succeeds with probability 1/2, and (c) and (d) with 1/4, so we allow 2^127 and 2^126 evaluations.
for eta in (0, 16, 32, 48):
    print('list', eta, best(n, 127, eta, 'list')[:2], flush=True)
for eta in (16, 32, 48, 64, 71, 72, 73):
    print('weak', eta, best(n, 126, eta, 'weak')[:2], flush=True)
for x in (16, 20):
    print('n=2^', x, best(2**x, 128, 0, 'exact')[:3], best(2**x, 64, 0, 'exact')[:3], flush=True)


# least Omega for given l
def minom(n, l, bmax=9):
    r = (1e9,)
    for e in tab:
        if len(e[0]) - 1 > bmax:
            continue
        Hh = -(e[0] * np.log2(e[0])).sum()
        m = int(l / Hh)
        while True:
            z = ev(n, m, e)
            if z is None or z[1] >= l + 3:
                break
            m += 1
        if z:
            r = min(r, (round(float(z[0]), 2), round(float(cost(*z, 0, 'exact')[0]), 2), m))
    return r


for l in (256, 384, 1024, 8192):
    print('l', l, 'n=2^13', minom(n, l), 'sets', minom(n, l, 1), 'n=2^17', minom(2**17, l), flush=True)
om, c, _ = minom(n, 256)
print(
    'wrong',
    om,
    max(
        eta
        for eta in range(300)
        if log2(8 * ceil(2 ** ((eta + 5) / 2 + om + 0.005)) + 4 * 2 ** (c + 0.005) + 64) <= 126
    ),
)
# closed form, sine windows
lc = lambda m, k: (lgamma(m + 1) - lgamma(k + 1) - lgamma(m - k + 1)) / log(2)
b = (0,)
for m in range(8, 8192, 2):
    W = 2 * n // m
    c = 2 + m * log2(1 + tan(pi / (2 * W + 2)) ** 2) + 5 + log2((lc(m, m // 2) + 2) * log(2))
    if c <= 128:
        b = max(b, (int(lc(m, m // 2) - 3), m, W, round(c, 2)))
print('sine', b, b[0] // 8)
for l, lam in ((256, 128), (384, 256), (1024, 128), (8192, 128)):
    m = l + 2 * lam
    for nn in (8192, 8191, 2**16, 2**20):
        W = nn // m
        if W >= 1:
            print('pke', l, m, nn, W, 'log 1/Om^2', round(m * log2(1 + tan(pi / (2 * W + 2)) ** 2), 2))
    W = 1
    while cos(pi / (2 * W + 2)) ** m < 0.5:
        W += 1
    print(' n for Om>=1/2', round(log2(m * W), 2))
# sets only: product Bernoulli windows, Cantelli truncation
b = (0,)
for m in range(9000, 40000, 250):
    for p0 in np.arange(0.15, 0.9, 0.005):
        for k in range(30, 80):
            for p1 in (p0, p0 - 0.5 * k / m, p0 - k / m):
                ov = sqrt(p0 * p1) + sqrt((1 - p0) * (1 - p1))
                r = sqrt(p0 * p1) / ov
                mu = k + (m - k) * r
                va = (m - k) * r * (1 - r)
                if mu >= n:
                    continue
                keep = 1 / (1 + va / (n - mu) ** 2)
                om = -(k * 0.5 * log2((1 - p1) * p0) + (m - k) * log2(ov) + log2(keep))
                if 2 * om + 5 + log2((lc(m, k) + 2) * log(2)) + 2 <= 126 and lc(m, k) - 3 > b[0]:
                    b = (lc(m, k) - 3, m, round(float(p0), 3), round(float(p1), 5), k, round(om, 2))
print('sets', b, b[0] / 8)
