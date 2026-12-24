# Seeded against uniform multipliers, base-code list means, first moment.
from math import comb, log2, ceil, lgamma, log
import params as par


def cert(L, Qb, c, k, mu, w, t, lam, gr, unif):
    wp = w + 2 * c
    ww = 1 if unif else wp
    for rho in range(2, 3 * k):
        r = rho - 1
        As = k + 3 * r
        a = max(As, k + c * mu - 1 + r) - 1
        n = ceil(a * 2 ** ((lam - gr) / t) / t) * t
        while a**t << (lam - gr) > n**t:
            n += t
        if (ww**rho * comb(n, k + 2 * r + 1) << lam) <= (comb(As - rho, k + r) << (Qb * rho)):
            return dict(rho=rho, th=a, n=n, gap=round(log2(a / k), 3), multB=wp * rho * Qb // 8)


lC = par.lC
for p in [
    (32, 64, 4, 414, 18, 203, 13, 128, 20),
    (16, 64, 8, 486, 18, 364, 17, 128, 20),
    (32, 64, 4, 342, 18, 232, 11, 128, 20),
    (32, 64, 4, 945, 27, 236, 15, 128, 20),
    (32, 64, 4, 1188, 27, 283, 16, 128, 20),
    (20, 80, 8, 1647, 27, 469, 21, 153, 20),
    (32, 64, 8, 1175, 25, 184, 33, 256, 20),
    (32, 64, 8, 1944, 27, 295, 41, 256, 20),
]:
    s, u = cert(*p, False), cert(*p, True)
    L, k, n = p[0], p[3], s['n']
    m = lambda a: lC(n, a) - L * (a - k) + (n - a) * log2(1 - 2.0**-L)
    e = k
    while m(e + 1) >= 0:
        e += 1
    N = k + s['rho'] - 1
    a = N
    while lC(n, a) - p[1] * (a - N) > -p[7]:
        a += 1
    print(
        p,
        'seeded',
        s,
        'uniform',
        u,
        'diff',
        round(s['gap'] - u['gap'], 3),
        'base code: log2 mean list at theta+1',
        round(m(s['th'] + 1)),
        'largest a with mean>=1',
        e,
        'multipliers: first moment below target from',
        a,
        'A',
        N + s['rho'],
        'ratio',
        round(log2(n / s['th']) / (log2(n / k) / 2), 2),
        flush=True,
    )
print('zero word cost', 106 * log2(212 / 211))
for k, kd, A, n in ((418, 396, 748, 227448), (814, 792, 1596, 233280)):
    print(
        'prover, k',
        k,
        'bits per query %.3f gap %.3f gap over mu h %.3f ratio to Johnson %.3f'
        % (log2(n / (A - 1)), log2((A - 1) / k), log2((A - 1) / kd), log2(n / (A - 1)) / (log2(n / k) / 2)),
    )
