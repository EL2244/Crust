# Parameters of the sieve cascade with integer values: error terms, certificate bytes, encoded bytes and queries.
# Extraction is charged n (log2 n)^2 field operations for each of one encoding and m decodings per level.
# Reads is the share of the prover's queries that are link or fin queries, which read a column at random.
# A plan gives the budget, word bytes, w, field bits f, slack e, target bits, whether the tail is hidden, and (m,u) per
# level.
# Level rows: m, k, n, log n, u, g, gamma, log of the hit error, log of the decoding error, grid steps, bin load.
from math import log2, ceil, lgamma, log, expm1, log1p


def fa(t, n, u, gam, c, lb):
    mu = t / n
    L = 1
    while log2(n) + (L + 1) * log2(mu) - lgamma(L + 2) / log(2) > -lb:
        L += 1
    best = 1e99
    for s in range(-100, 16):
        x = x0 = 2 ** (s / 4)
        for _ in range(u):
            if L * log1p(x) > 200:
                x = 1e99
                break
            x = mu * expm1(L * log1p(x)) / L
        best = min(best, (c * 2**gam * x + lb * log(2)) / log1p(x0))
    return best, L


def dec(k, e, n, u, gam, c, lam):
    t = k + e
    s = 0
    na = 0
    while t < n:
        t2 = min(n, k + 2 * (t - k)) if 4 * t < n else min(n, ceil(t * 1.1))
        f, L = fa(t2, n, u, gam, c, lam + 9)
        s += f / (t - k + 2)
        t = t2
        na += 1
    return log2(s) - gam, na, L


def plan(nm, b, w, f, e, lam, tail, shape):
    N = ceil(8 * b / f)
    bits = 0
    rows = []
    ok = True
    work = 0
    ext = 0
    qs = 0
    reads = 0
    H = 0
    vq = 0
    for m, u in shape:
        k = ceil(N / m)
        n = ceil((k + e) * 2 ** ((lam - w) / u))
        g = ceil(log2(u)) + 2
        gam = w - g
        d, na, L = dec(k, e, n, u, gam, 6, lam)
        hit = -w + u * log2((k + e) / n)
        eta = 1 - u * L * 2.0**-gam / 2
        ok &= d - f <= -lam and hit <= -lam + 1e-9 and na <= 256
        bits += u * (m * f + ceil(log2(n))) + w + 7
        work += n * m * f / 8
        ext += (m + 1) * n * log2(n) ** 2
        qs += n + 2**w * (1 + u * 2.0**-g) / eta
        reads += 2**w * u * 2.0**-g / eta
        H += u
        vq += 2 * u + 2
        rows.append((m, k, n, round(log2(n), 1), u, g, gam, round(hit, 2), round(d - f, 2), na, L))
        N = k
    tb = ceil(N * f / 8)
    by = ceil(bits / 8) + (0 if tail else tb)
    print(
        nm,
        'f',
        f,
        'w',
        w,
        'e',
        e,
        'bytes',
        by,
        'tail',
        tb,
        'hits',
        H,
        'Vq',
        vq,
        'encGB',
        round(work / 1e9, 1),
        'lg queries',
        round(log2(qs), 2),
        'lg extraction',
        round(log2(ext), 2),
        'OK' if ok else 'NO',
        'reads',
        round(reads / qs, 2),
    )
    for x in rows:
        print('    ', x)


# Sieve 1 has 110,848 bytes for each of 7,680 places. Sieve 2 starts from the body in first_layer.out,
# and sieve 3 from at most 136 bytes for each call that checks layer 2 in tower.out.
PLANS = [
    ('S', 'sieve 1', 851312640, 28, 128, 64, 128, True, [(4, 30), (4, 22), (4, 17), (4, 14), (4, 12), (4, 10)]),
    ('S', 'sieve 1, 910 payments', 100871680, 28, 128, 64, 128, True, [(4, 16), (4, 13), (4, 11), (4, 10), (2, 9)]),
    ('S', 'sieve 1, 100 payments', 11084800, 28, 128, 64, 128, True, [(4, 11), (4, 9), (4, 8)]),
    ('S', 'sieve 2', 406336, 24, 112, 128, 128, True, [(4, 11), (4, 9)]),
    ('S', 'sieve 3', 136272, 24, 114, 128, 128, True, [(4, 9), (4, 8), (2, 9)]),
    ('M', 'sieve 1', 851312640, 32, 128, 64, 128, True, [(4, 19), (4, 15), (4, 12), (4, 10), (4, 9), (4, 8)]),
    ('M', 'sieve 2', 359456, 30, 108, 64, 128, True, [(4, 7), (4, 6)]),
    ('M', 'sieve 3', 113424, 30, 110, 64, 128, True, [(4, 6), (4, 6), (2, 6)]),
]
for s, nm, *x in PLANS:
    plan(s + ' ' + nm + ':', *x)
