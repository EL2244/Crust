# classical exponent beta(L) of each shape in shapes.txt: exact binomial moments (log-concave tail bounded), rounding in
# the attacker's favour
import numpy as np, math
from scipy.special import gammaln, logsumexp
from multiprocessing import Pool

L2 = math.log(2)
lc = lambda n, k: (gammaln(n + 1) - gammaln(k + 1) - gammaln(n - k + 1)) / L2
NU = np.array([0.75 * 2 ** (-0.3 * i) for i in range(30)])


def gtab(a):
    N, tau = a
    p = 2.0**-tau
    g0 = 200 * 1.01 ** np.arange(0, 1000)
    ms = (
        np.arange(N + 1)
        if N <= 600
        else np.unique(np.concatenate([np.arange(0, 200), np.round(g0[g0 < N]), [N]])).astype(int)
    )
    g = np.zeros((len(ms), len(NU)))
    for i, m in enumerate(ms):
        R = N - m
        E = int(min(R, 2 * R * p + 1500))
        e = np.arange(0, E + 1)
        lp = lc(R, e) * L2 + e * math.log(p) + (R - e) * math.log1p(-p)
        with np.errstate(divide='ignore'):
            lr = np.log((m + e) / N)
        t = lp[None, :] + lr[None, :] / NU[:, None]
        if E < R:
            assert (t[:, -1] < t[:, -2]).all()
            t = np.hstack([t, t[:, -1:] + math.log(R - E)])
        g[i] = -NU * logsumexp(t, axis=1) / L2
    return ms, g


def val(shape, b, k, l, L, logT, tabs):
    MU = 2.0 ** np.arange(-math.log2(k) - 3, 0.01, 0.1)
    S = MU[:, None] * (l - 61) - NU[None] * L + np.log2(1 - NU)[None]
    v = []
    memo = {}
    for N, tau in shape:
        if (N, tau) not in memo:
            ms, g = tabs[(N, tau)]
            ml = np.concatenate([[0], ms[:-1] + 1])
            c1 = ml * (b - logT) + gammaln(ml + 1) / L2 - (N - ml) * tau - math.log2(N + 1)
            c2 = -np.minimum(N * tau, (N - ml) * tau + lc(N, ml)) - math.log2(N + 1)
            f = lambda c: np.array([(g + u * c[:, None]).min(axis=0) for u in MU])
            memo[(N, tau)] = (f(c1), f(c2))
        a, c = memo[(N, tau)]
        v.append((S + c).max())
        S = S + a
    v.append((S - MU[:, None] * k).max())
    return min(v)


for line in open('shapes.txt'):
    h, s = line.split(':')
    nm, logn, l, L = h.split()
    logn = int(logn)
    l = int(l)
    L = float(L) or (263.0 if l == 768 else 135.0)
    sh = [tuple(map(int, x.split('x'))) for x in s.split()]
    u = sorted(set(sh))
    with Pool() as P:
        tabs = dict(zip(u, P.map(gtab, u, 1)))
    tb = sum(a * c for a, c in sh)
    N = sum(a for a, c in sh)
    eta = math.log2((len(sh) + 1) * (tb + 1))
    lam = math.ceil((768 + max(c for a, c in sh) + math.log2(N) + 8) / (60 - eta))
    k = 256 * 2**logn
    be = val(sh, 768, k, l, L, 128, tabs)
    g = 0 if nm in ('C66', 'C72') else 16
    print(
        nm,
        'q',
        len(sh),
        'l',
        l,
        'L',
        L,
        'beta %.3f' % be,
        'g',
        g,
        'first term %.4f T/2^128' % (1.51 * 2 ** (128 - g - be)),
        'N',
        N,
        'blowup %.1f tagbits %d (%.2fk) eta %.1f Lam/T %d coins %.0f'
        % (N * 768 / k, tb, tb / k, eta, lam, sum(math.log2(a) for a, c in sh)),
        flush=True,
    )
