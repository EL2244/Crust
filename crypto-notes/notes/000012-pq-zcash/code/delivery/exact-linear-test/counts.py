# Exact counts for the digit split, the unit property and theta; pooled shadows; operator-norm tails at testable levels.
import numpy as np, itertools
from math import *
from toy import *
from instance import op, half

for q, p in ((128, 5), (128, 13), (256, 13), (256, 37), (4096, 101), (2**16, 389)):
    w = np.arange(q)
    top = ((2 * p * w + q) // (2 * q)) % p
    up = lambda y: (2 * q * y + p) // (2 * p)
    low = (w - up(top) + q // 2) % q - q // 2
    inn = (q - 4 * p) // (2 * p)
    c = np.bincount(low - low.min())
    l = np.arange(low.min(), low.max() + 1)
    I_ = abs(l) <= inn
    print(
        'digits q',
        q,
        'p',
        p,
        'inner lows',
        I_.sum(),
        '>= q/p-5',
        I_.sum() >= q / p - 5,
        'tops a inner low',
        set(c[I_].tolist()),
        'distinct pairs',
        len(set(zip(top[abs(low) <= inn], low[abs(low) <= inn]))) == p * I_.sum(),
        'outer lows: tops',
        dict(zip(l[~I_].tolist(), c[~I_].tolist())),
    )
    if p < 40:  # theta, k = 2, every (z, gam, h'), both places
        y = np.arange(p)
        h = y - p // 2
        Z, A, B, H, G = np.meshgrid(y, y, y, h, h, indexing='ij', sparse=True)
        print(
            '   theta max',
            max(
                abs((up(Z) + H * up(A) + s * G * up(B) - up((Z + H * A + s * G * B) % p) + q // 2) % q - q // 2).max()
                for s in (1, -1)
            ),
            'bound',
            1 + 2 * (p - 1) // 4,
        )


def rank(M, p):
    M = M % p
    r = 0
    for c in range(M.shape[1]):
        nz = np.nonzero(M[r:, c])[0]
        if not len(nz):
            continue
        j = r + nz[0]
        M[[r, j]] = M[[j, r]]
        M[r] = M[r] * int(pw(int(M[r, c]), -1, p)) % p
        f = M[:, c].copy()
        f[r] = 0
        M = (M - f[:, None] * M[r]) % p
        r += 1
        if r == M.shape[0]:
            break
    return r


import builtins

pw = builtins.pow
for k, p in ((4, 5), (4, 13), (4, 17), (8, 5), (8, 3), (8, 7), (4, 7)):
    d = np.arange(k)[:, None] - np.arange(k)[None, :]
    sg = np.where(d >= 0, 1, -1)
    non = 0
    for c in itertools.product(range(p), repeat=k // 2):
        if any(c):
            g = np.array(c + (0,) * (k // 2))
            non += rank(sg * g[d % k], p) < k
    print('units k', k, 'p', p, 'p mod 8', p % 8, 'non-units of degree < k/2:', non, 'of', p ** (k // 2) - 1)
p = 5
print(
    'singular share k 2 p 5',
    sum((a * c + b * d) % p == 0 for a, b, c, d in itertools.product(range(p), repeat=4)) / p**4,
    '<',
    1 / (p - 1),
)
# worst theta' at full size: h' at +-(p-1)/2 signed by the roundings of up(gamma) (identity test, uses the key)
for row in ('q27',):
    P = mk(row)
    s = S(P)
    mx = 0
    for i in range(30):
        a = good(s, b't%d' % i)
        dl = s.N2(s.up(a['ga']) * P.p - P.q * a['ga'])[0].reshape(2, -1)
        h = np.zeros((2, P.k), I)
        h[:, : P.k // 2] = (P.p // 2) * np.sign(dl[:, : P.k // 2])
        cl = s.clue(a, b'c', h=h)
        o, _, th = s.ident(a, *cl, b'c')
        assert o and s.rel(*cl)[0]
        mx = max(mx, th)
    print(row, 'aimed theta', mx, 'of', P.th)
# shadows from pools of M samples and (a*, b*); the identity x = x_0 + xi and the Markov radius, extreme h', r
rg = np.random.default_rng(2)
for nm in ('s2b', 's8'):
    P = SM[nm]()
    s = S(P)
    M = P.M
    ok = 0
    ms = []
    N = 300
    B = P.k * P.sig**2 * (M + 1) * (1 + P.Bh**2 + P.Br2)
    for i in range(N):
        sk = s.key(b'%d' % i)
        a = rg.integers(0, P.q, (P.ka + 2, M + 1, P.ka, P.nu))
        e = s.gau(b'p', b'%d' % i, (P.ka + 2) * (M + 1) * P.nu).reshape(P.ka + 2, M + 1, P.nu)
        b = (s.mul('cmjf,jf->cmf', a, sk) + e) % P.q
        sub = rg.integers(0, 2, (P.ka + 2, M + 1))
        sub[:, M] = 0
        sub[-1, M] = 1
        if i % 2:
            sub[:, :M] = 1
        ra = np.einsum('cm,cmjf->cjf', sub, a) % P.q
        rb = np.einsum('cm,cmf->cf', sub, b) % P.q
        re = np.einsum('cm,cmf->cf', sub, e)
        s.cache = {b'g': (ra[: P.ka], ra[P.ka], rg.integers(0, P.Db, (P.ka, P.nu)))}
        s.X2 = lambda g, l: ra[-1]
        h = np.zeros((2, P.k), I)
        h[:, : P.k // 2] = P.p // 2
        r = np.zeros(P.n, I)
        r[: P.Br2] = 1
        u, v, W = s.clue(
            dict(g=b'g', b=rg.integers(0, 2**P.bb, (P.ka, P.nu)), be=rg.integers(-9, 9, (2, P.k)), al=b'', h=h),
            b'c%d' % i,
            r=r.reshape(P.ka, P.nu),
        )
        Th, Tr = s.T(s.hring(h)), s.T(W['r'])
        sh = re[-1][0 :: P.t] + Th @ re[P.ka] + Tr @ re[: P.ka].ravel()
        x0 = s.Lf(v, s.tv, P.Dv) - rb[-1][0 :: P.t] - Th @ rb[P.ka] - Tr @ rb[: P.ka].ravel()
        ok += s.rel(u, v, W)[0] and not ((s.x(sk, u, v) - x0 - sh + s.T(sk) @ W['ep'].ravel()) % P.q).any()
        ms.append(sh @ sh / B)
    ms = np.array(ms)
    print(
        'pooled',
        nm,
        'M',
        M,
        'identity',
        ok,
        'of',
        N,
        'mean square / bound: uniform subsets %.2f, full subsets %.2f; share past the Markov radius %.3f, %.3f'
        % (ms[::2].mean(), ms[1::2].mean(), (ms[::2] > 2).mean(), (ms[1::2] > 2).mean()),
    )
# tail bound at 2^-4, 2^-8, 2^-12: op^2 = max over roots; share above the bound
for k, K in ((8, 2), (8, 8), (32, 2), (32, 64)):
    F = np.exp(1j * pi * np.outer(np.arange(k), 2 * np.arange(k // 2) + 1) / k)
    N = 200000 if K < 64 else 20000
    for law, V, off, g in (
        ('tern', 2 / 3, 0, lambda z: rg.integers(-1, 2, z)),
        ('grid128', 128**2 / 12, 1, lambda z: rg.integers(-63, 65, z)),
        ('dg3.19', 3.19**2, 0, lambda z: S(mk('q27')).gau(b'l', b'%d' % k, int(np.prod(z))).reshape(z)),
    ):
        o = np.concatenate(
            [np.sqrt((abs(x @ F) ** 2).sum(1).max(1)) for x in np.array_split(g((N, K, k)).astype(np.int16), 40)]
        )
        print(
            'tail k',
            k,
            'K',
            K,
            law,
            'share over bound at 2^-4,-8,-12 (x 2^b):',
            [round(float((o > op(k, K, V, b) + off * half(k, K)).mean() * 2**b), 3) for b in (4, 8, 12)],
        )
# pass rate of a uniform x at the weakened cubes, 2e6 draws
rg = np.random.default_rng(7)
for row in ('q27',):
    P = mk(row)
    o = []
    for t in (-3, -1):
        om = side(P, t)
        o.append(
            round(
                float(
                    np.mean(
                        [
                            (
                                np.linalg.norm(np.maximum(0, rg.random((200000, 32)) * P.q / 2 - om / 2), axis=1)
                                <= P.R1
                            ).mean()
                            for _ in range(10)
                        ]
                    )
                ),
                4,
            )
        )
    print('uniform x', row, o)
