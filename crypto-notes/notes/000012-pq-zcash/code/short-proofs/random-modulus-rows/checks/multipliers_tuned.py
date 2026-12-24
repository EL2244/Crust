# The test on polynomial multipliers, tuned at equal errors on 64 strata: subsets of strata, Lagrange basis, and the
# error of uniform multipliers (an estimate of the slack in the bound for seeded ones). Floating point.
# Tuples: blocks, bytes, calls, places, MB. H is k0 = k / mu.
from math import *


def body(be, mu, k0, t, st, resp, masks, nb=64, ct=17088, true3=0, l=65536):
    k = mu * k0
    wide = ceil(17 * 128 / (16 * (mu - 1)))
    c0 = 32 + 2 * (wide + 1 + masks)
    cb = 1024 * be // mu
    lv = ceil(log2(l / st) - 1e-9)
    m3 = 4 * be + 1 if true3 else (64 if be < 16 else 128)
    ms = [
        32 + 1088 + ct,
        resp,
        16 * (5 * 63 + 1),
        16 * (5 * 31 + 1),
        16 * (5 * (m3 - 1) + 1),
        16 * k0 + 16 * (63 + 31 + m3 - 1),
        2 * (k + 128 * mu),
    ]
    B = sum(ms) + 4 * len(ms) + nb * (st - t) + t * (c0 + cb + nb * lv)
    h = [ms[0] + nb * st - 64] + ms[1:]
    mc = sum((y + 64) // 136 + 1 for y in h)
    cc = ceil(c0 / 128) + ceil(cb / 128)
    return (
        B,
        mc + t * (cc + lv) + 5,
        25 * (mc + t * cc + 5) + (nb // 4) * t * lv - 1084 * t // 62,
        round(l * (c0 + cb) / 1e6),
    )


lC = lambda n, j: (lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2) if 0 <= j <= n else -1e18


# seeds of degree d; d = 0 is the uniform law
def eA(n, k, m, A, d, s=2):
    return (m + 1) * (16 * s - log2(d + 1)) - lC(n, k + 2 * m + 1) + lC(A - m - 1, k + m)


Amax = lambda n, t: int(n * 2 ** (-110.9 / t)) + 1


def g(k, m, s=2):
    return 8 * ceil(2 * s * (k + m) / 8)


n = 65536
print(
    '62 of 62 strata',
    [body(be, 8, 1664, 62, 62, 8 * ceil(4 * (13312 + 1679) / 8), 3, l=63488)[:2] for be in (17, 21, 29)],
)
for nm, mu, k0, t3, d, bes, ct, ts in (
    ('H 1664', 8, 1664, 0, 37, (17, 21, 29), 17088, range(56, 63)),
    ('H 1619', 8, 1619, 1, 37, (17, 21, 29), 17088, range(55, 62)),
    ('small mu 8', 8, 1619, 1, 21, (6,), 8000, range(54, 61)),
    ('small mu 4', 4, 1623, 1, 29, (3, 6), 8000, range(35, 45)),
):
    k = mu * k0
    for form in ('basis', 'Lagrange', 'uniform'):
        out = []
        for t in ts:
            A = Amax(n, t)
            c = 3 if form == 'basis' else 2
            hi = min((A - k - (c == 2)) // c, A - k - 128 * mu)
            if hi < 10:
                continue
            f = lambda m: eA(n, k, m, A, 0 if form == 'uniform' else d)
            if f(hi) < 119.4:
                continue
            lo = hi // 2
            while hi - lo > 2:
                md = (lo + hi) // 2
                if f(md) >= 119.4:
                    hi = md
                else:
                    lo = md
            if 128 - log2(k0 + 16 * hi) < 113.05:
                continue
            out.append(
                (
                    body(bes[-1 if mu == 4 else min(1, len(bes) - 1)], mu, k0, t, 64, g(k, hi), 3, 64, ct, t3)[0],
                    t,
                    hi,
                    A,
                )
            )
        if out:
            b = min(out)
            print(
                nm,
                form,
                't,m,A',
                b[1:],
                [(be,) + body(be, mu, k0, b[1], 64, g(k, b[2]), 3, 64, ct, t3) for be in bes],
                'nb32',
                body(bes[-1 if mu == 4 else min(1, len(bes) - 1)], mu, k0, b[1], 64, g(k, b[2]), 3, 32, ct, t3)[0],
                flush=True,
            )
