# Theorems 3 and 4 at cap 2^63, as (search terms) + (term in eps) at T = 2^56 to 2^62.5; eps^2=sum_a eps_a^2 for given
# zeta; n(x,y) in 900-bit arithmetic, rest double
import numpy as np, math, mpmath as mp

mp.mp.prec = 900
Lf = np.concatenate([[0], 2.0 ** np.arange(-22, 7.6, 0.2)])
NU = 0.75 * 2 ** (-0.3 * np.arange(26))
MU = 2.0 ** np.arange(-24, 0.01, 0.15)
memo = {}


def Ln(tau):
    if tau not in memo:
        g = (1 - mp.mpf(2) ** -tau) ** 2
        X = [mp.mpf(2) ** (2 * mp.mpf(float(a))) for a in Lf]
        o = np.zeros((len(Lf), len(Lf)))
        for i, x in enumerate(X):
            for j, z in enumerate(X):
                y = 1 / z
                t = x + y + (x - 1) * (y - 1) * g
                o[i, j] = float(mp.log((t + mp.sqrt(max(t * t - 4 * x * y, 0))) / 2, 2) / 2)
        memo[tau] = np.maximum(o, 0)
    return memo[tau]


w = 2 * NU[:, None] * Lf[None]
mu = MU[:, None, None]


def tab(N, tau, cost):
    with np.errstate(divide='ignore'):
        aa = np.clip(1.4426950409 / w, 1, N)
    A = -np.log2(aa / N) + w * aa
    Hh = (A[:, :, None] - 2 * NU[:, None, None] * N * Ln(tau)[None]).max(axis=1)
    nm = math.log2(N + 1)
    v1 = Hh[None] - mu * (N * tau + nm) + np.minimum(0, N * (mu * (cost + tau) - w[None]))
    v2 = Hh[None] - mu * (nm + N * (tau + np.logaddexp2(0, w[None] / mu - tau)))
    return np.maximum.accumulate(v1, axis=2), np.maximum.accumulate(v2, axis=2)


for line in open('shapes.txt'):
    h, s = line.split(':')
    nm, logn, l, _ = h.split()
    l = int(l)
    if nm[0] != 'Q':
        continue
    sh = [tuple(map(int, x.split('x'))) for x in s.split()]
    tb = {u: tab(*u, 768 - 63) for u in set(sh)}
    S = mu * (l - 60) - w[None]
    V = []
    for u in sh:
        a, c = tb[u]
        V.append((S + c).max(axis=(0, 2)))
        S = S + a
    V.append((S - mu * 2**21).max(axis=(0, 2)))
    V = np.array(V)
    t = sum(a * c for a, c in sh)
    N = sum(a for a, c in sh)
    eta = math.log2((len(sh) + 1) * (t + 1))
    lam = math.ceil((768 + max(c for a, c in sh) + math.log2(N) + 8) / (60 - eta))
    print(
        nm,
        'q',
        len(sh),
        'N',
        N,
        'tags',
        t,
        'eta %.1f' % eta,
        'Lam/T',
        lam,
        'coins %.0f' % sum(math.log2(a) for a, c in sh),
    )
    for z in (112, 113, 113.5, 114, 114.5, 115, 116):
        e = ((V - z) / NU[None]).max(axis=1)
        le = np.logaddexp2.reduce(-e)
        eps = 2 ** (le / 2)
        o = []
        for lt in (56, 60, 62, 62.5):
            T = 2.0**lt
            La = lam * 2.0**63
            d = 2.0**-500
            if l == 768:
                a = 16 * (T + 1) ** 3 / 2.0**256 + 16 * (T + 1) ** 2 * 2 ** (-16 - z)
                b = ((2**0.5 + 3 * T**1.5 * La) * eps + 2 * T * La * d**0.5 + (2 * d) ** 0.5) ** 2
            else:
                a = 8 * (T + 1) ** 2 * (2 ** (-16 - z) + 2.0**-128)
                b = (1 + 3 * (T + N) * La**0.5) ** 2 * eps**2
            o.append((lt, '%.3g + %.3g = %.4g' % (a, b, a + b)))
        print(' zeta 2^-%g  min_a -2log eps_a %.1f  log eps^2 %.1f' % (z, e.min(), le), o, flush=True)
        # the bound over T^2/2^128 at the cap, when each position is reduced from a number with 8 spare bits
        loss = (1 + 2.0**-8) ** sum(a > 1 for a, c in sh)
        T = 2.0**63
        if l == 768:
            a = 16 * T**3 / 2.0**256 + 16 * T**2 * loss * 2 ** (-16 - z)
            b = ((2**0.5 + 3 * T**1.5 * La) * eps + 2 * T * La * d**0.5 + (2 * d) ** 0.5) ** 2
        else:
            a = 8 * T**2 * (loss * 2 ** (-16 - z) + 2.0**-128)
            b = (1 + 3 * T * La**0.5) ** 2 * eps**2
        print('   with 8 spare bits: loss %.3f, constant %.4g' % (loss, (a + b) * 2.0**128 / T**2))
