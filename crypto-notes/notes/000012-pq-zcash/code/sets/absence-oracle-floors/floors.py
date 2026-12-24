# lower bounds on verifier queries and witness bits, each optimized over a grid of its free parameters
from math import log, log2, e, exp, sqrt, floor, ceil

LE = log2(e)
EPS = 2.0**-20  # probability that an honest proof is rejected


def npr(n, kap, th0):
    return n * LE * (1 - th0 * log(e / th0)) * (kap - 1) / kap


def queries(lam, n, S, l, lgN, K, tV, z, det, w=1, vc=False):  # Theorem 1: (b) if det, else (a)
    N = 2.0**lgN
    best = (0, None)
    for kap in (4, 8, 16, 32, 64):
        for lt in (2, 3, 4, 5, 6):
            th0 = 2.0**-lt
            gam = th0 / kap / 2
            n1 = npr(w * n, kap, th0)
            if vc:
                g2 = 2 * gam
                n1 = n * (1 + g2 * log2(g2) + (1 - g2) * log2(1 - g2))
            for y in (3, 4, 5, 6, 8):
                for la in (3, 4, 5, 6, 7, 8):  # target term 2^-la
                    for J in range(0, 16):
                        if det:
                            T = 2.0 ** (lam - la)
                            adv = 2.0**-la
                            s = floor(log2(T / 4 / N))
                            Kr = T / 2 / ((J + 1) * (N + z))
                            if (K + 1) * N + N * 2.0**s + (y + 1) * N * (N + z) / gam + (J + 1) * Kr * (N + z) + 2 > T:
                                continue
                            opts = [
                                (s, log2(gam * Kr) + d, (1 + 2.0**d) * adv, 1 + adv * log2((J + 1) * Kr))
                                for d in (-1, 0, 1, 2)
                            ]
                        else:
                            opts = []
                            for s in (0, 4, 8, 12, 16, 20, 24):
                                T = K * N + N * 2.0**s + (y + 1) * N * tV / gam + 3 * N + z + 2
                                opts.append((s, lam - log2(T) + log2(gam) - la, 2.0**-la, 0))
                        for s, Lam, x, f in opts:
                            Lp = Lam - (J + 1) * LE
                            if Lp <= 0 or s >= l:
                                continue
                            A = 1 + (l - s) / Lp
                            S1 = S + f + LE / (A - 1)
                            xi = EPS + exp(-y) + x
                            v = sum(1 - xi - S1 * A**i / n1 for i in range(J + 1))
                            if v > best[0]:
                                best = (v, (kap, lt, y, la, J, s, round(Lam, 1), round(A, 2)))
    return best


def bits(lam, n, S, sig, lgN, t, tV, obl=False, vc=False, z=None):  # Theorem 2: (c) if obl, else (a)
    N = 2.0**lgN
    best = (0, None)
    for kap in (2, 4, 8, 16, 32):
        for lt in (2, 3, 4, 5, 6):
            th0 = 2.0**-lt
            gam = th0 / kap / 2
            n1 = npr(n, kap, th0)
            n0 = (kap - 1) * n
            if vc:
                g2 = 2 * gam
                n1 = n * (1 + g2 * log2(g2) + (1 - g2) * log2(1 - g2))
                n0 = n
            for y in (3, 4, 5, 6, 8):
                for la in (3, 4, 5, 6, 7, 8):
                    Np = N if obl else N + n0 * (z or t)
                    T = (y + 1) * Np * tV / gam + (5 * N + (z or t) if obl else 3 * Np) + 2
                    Lam = lam - log2(T) + log2(gam) - la
                    x = Lam * (1 - EPS - exp(-y) - 2.0**-la)
                    if obl:
                        x -= 0.54
                        v = x * log(n1 * x / (S * Lam))
                    else:
                        de = 1 / sig
                        ell = log(n1 * x / (S * Lam))
                        v = (
                            x * (ell - 2 * de) / (1 + de)
                            - sqrt(2.89 * x * t * (ell + 1))
                            - t * log2(5.5 * (sig + 1) * log(e * n0))
                            - 1
                        )
                    if v > best[0]:
                        best = (v, (kap, lt, y, la, round(Lam, 1)))
    return best


# Theorem 2(b) per epoch, at t mean queries per epoch; 0 if vacuous
def bits_sum(lam, n, S, sig, lgN, K, tV, z, t):
    N = 2.0**lgN
    best = 0
    de = 1 / sig
    for kap in [4**i for i in range(1, 8)]:
        for lt in (1, 2, 3):
            th0 = 2.0**-lt
            gam = th0 / kap / 2
            n1 = npr(n, kap, th0)
            n0 = (kap - 1) * n
            for y in (1, 2, 4):
                for eta in (0.1, 0.2, 0.3, 0.5):
                    D = ((1 + eta) / (1 - eta)) ** 2
                    for R in [2.0**i for i in range(20, 44, 2)]:
                        Np = N + R * (K * N + z)
                        T = (K + 3 + (y + 1) * (K * N + tV) / gam) * Np + 2
                        for Lam in range(1, 33):
                            a = Lam / (D * n1)
                            xi = (
                                EPS
                                + exp(-y)
                                + 2.0 ** (Lam - lam) * T / gam
                                + gam
                                + (2 + 1 / eta) * (2 * tV / a + 1) * exp(-(eta**2) * a * min(R, n0) / 3)
                            )
                            x = Lam * (1 - xi) - t * LE
                            if x > 0:
                                best = max(
                                    best,
                                    x * (log(n1 * x / (S * Lam)) - 2 * de) / D / (1 + de) - t * log2(12 * tV * Np) - 4,
                                )
    return best


def d(p, q):
    return p * log2(p / q) + (1 - p) * log2((1 - p) / (1 - q))


def bits_any(lam, n, S, lgN, K, tV, z):  # Theorem 3 per epoch
    N = 2.0**lgN
    best = (0, None)
    for kap in (2, 4, 8):
        for lt in (1, 2, 3, 4):
            th0 = 2.0**-lt
            gam = th0 / kap / 2
            n1 = npr(n, kap, th0)
            if n1 <= 0:
                continue
            for y in (4, 5, 6, 8, 10):
                for la in (4, 5, 6, 7, 8, 9):
                    T = 2.0 ** (lam - la) * gam
                    th = 2 * K * (y + 1) * N / T
                    assert (K + 4) * N + (y + 1) * N * tV / gam + z + 2 + 2 * K <= T / 2
                    p = 1 - EPS - 2 * exp(-y) - 2.0**-la - S / n1
                    v = d(p, tV * th)
                    if v > best[0]:
                        best = (v, (kap, lt, y, la))
    return best


def against_queries(lam, n, S, sig, lgN, t, z, vc):  # Theorem 4, t_V = t
    N = 2.0**lgN
    best = 0
    for kap in (2, 4, 8, 16, 32):
        for lt in (2, 3, 4, 5, 6):
            th0 = 2.0**-lt
            gam = th0 / kap / 2
            n1 = npr(n, kap, th0)
            n0 = (kap - 1) * n
            if vc:
                g2 = 2 * gam
                n1 = n * (1 + g2 * log2(g2) + (1 - g2) * log2(1 - g2))
                n0 = n
            for y in (3, 4, 5, 6, 8):
                for la in (3, 4, 5, 6, 7, 8):
                    Np = N + n0 * z
                    T = (y + 1) * Np * t / gam + 3 * Np + 2
                    Lp = lam - log2(T) + log2(gam) - la - t * LE
                    if Lp <= 0:
                        continue
                    for e0 in (0.02, 0.03, 0.05, 0.07, 0.1, 0.14, 0.2):
                        x = 1 - EPS - exp(-y) - 2.0**-la - e0
                        best = max(
                            best,
                            Lp * t * ((e0 * n1 / S) ** (x / t) - 1) / (1 + 1 / sig)
                            - t * log2(5.5 * (sig + 1) * log(e * n0))
                            - 1,
                        )
    return best


def treebits(lam, n, roots, t):  # whole arities a, a+1 on t-1 levels, one leaf sent whole
    return min(
        (ceil(n / roots / (a ** (t - 1 - j) * (a + 1) ** j)) + lam * ((a - 1) * (t - 1) + j), a, j)
        for a in range(2, 200)
        for j in range(t)
    )


def treequeries(n, a, leaf, roots):  # whole depths: mean, worst, nodes
    L = ceil(n / leaf / roots)
    D = floor(log(L) / log(a))
    x = (L - a**D) / (a - 1)
    return 1 + (a * x * (D + 1) + (a**D - x) * D) / L, D + 2, roots * (L + (L - 1) / (a - 1))


def any_state(n, k, sig, g, lhs=2.0**-40):  # Theorem 6: largest t excluded, to within k / 2^14
    bad = lambda t: any(
        (1 - (sig * t * g / (x / 200 * k) + 0.54) / (b / 4)) * (1 - x / 200)
        - EPS
        - sqrt(2 ** (b / 4) / (n * k)) * (1 + sqrt(t * g))
        > lhs
        for x in range(1, 200)
        for b in range(5, 160)
    )
    lo, hi = 0, k
    for _ in range(14):
        m = (lo + hi) / 2
        if bad(m):
            lo = m
        else:
            hi = m
    return lo


n = 0.92e8
k = 1027
print(
    'Theorem 1, one opening, 1,024-bit inputs, deterministic: queries at N = 2^28, 2^17',
    [round(queries(128, n, 256, 1024, g, 1, 32, 2**10, 1, 1, True)[0], 2) for g in (28, 17)],
)
print(
    '7-ary tree, 994-bit leaves: mean queries, most queries, points of the builder',
    tuple(round(x, 2) for x in treequeries(n, 7, 994, 2)),
)
for det in (1, 0):
    print(
        'Theorem 1, absence,',
        'deterministic' if det else 'randomized',
        'verifier: queries per epoch at 512, 1,024, 1,336 input bits',
        [round(queries(128, n, 256, l, 28, k, 2**14, 2**24, det)[0], 2) for l in (512, 1024, 1336)],
    )
mean, most, points = treequeries(n, 10, 9, 2)  # ten sorted tags per leaf, one shared with the next leaf
assert 10 * 128 + ceil(log2(k)) + ceil(log2(points + 1)) <= 1336  # labels, epoch, node or tag
assert n + points <= 2**28 and k * (most + 1) <= 2**14
print(
    'sorted 10-ary trees, 128-bit labels and tags: mean and most queries per epoch, one of them for the tag',
    (round(mean + 1, 2), most + 1),
)
print(
    'Theorem 1, absence, 1,336 input bits: queries per epoch at S = 2^21',
    round(queries(128, n, 2**21, 1336, 28, k, 2**14, 2**24, 1)[0], 2),
    'and at S = 0.5 GB, w = 64',
    round(queries(128, n, 4e9, 1336, 34, k // 64, 2**14, 2**24, 1, 64)[0] * (k // 64) / k, 4),
)
print('Theorem 3: bits of witness and digest per epoch', round(bits_any(128, n, 256, 28, k, 2**14, 2**24)[0], 1))
print(
    'Theorem 2(b): bits per epoch at 1, 4, 14 queries per epoch',
    [round(bits_sum(128, n, 256, 256, 28, k, 2**14, 2**24, t)) for t in (1, 4, 14)],
)
print(
    'Theorem 2(c): witness bits, one opening, up to 27 queries',
    round(bits(128, n, 256, 256, 28, 27, 27, True, True)[0], 1),
)
print(
    'witness bits with t queries, t_V = z = t: one opening by Theorems 4 and 2(a), tree (bits, arity a, levels of arity a+1), absence from one epoch by Theorems 4 and 2(a)'
)
for t in (3, 5, 7, 14, 19):
    print(
        t,
        round(against_queries(128, n, 256, 256, 28, t, t, 1), 1),
        round(bits(128, n, 256, 256, 28, t, t, False, True)[0], 1),
        treebits(128, n, 2, t),
        round(against_queries(128, n, 256, 256, 28, t, t, 0), 1),
        round(bits(128, n, 256, 256, 28, t, t)[0], 1),
    )
print('Theorem 6: queries in all at g = 1, 2, 10', [round(any_state(n, k, 256, g), 1) for g in (1, 2, 10)])
