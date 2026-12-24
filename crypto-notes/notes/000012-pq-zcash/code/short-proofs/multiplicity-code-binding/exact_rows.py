# The list-recovery certificates in exact rationals, and then Theorem 5 on the short-digest rows in double precision.
from math import *
from fractions import Fraction as Fr

p, k, m, l, M = 65521, 35841, 48, 59888, 573440
# fmt: off
CERT = [
    (20, 41885, 19, 0), (26, 17116, 25, 0), (32, 10020, 31, 0), (38, 7112, 37, 0), (44, 5739, 43, 0),
    (50, 5110, 41, 29040), (58, 4533, 40, 81108), (66, 4125, 39, 146026), (75, 3784, 38, 229001),
    (86, 3474, 37, 339545), (100, 3183, 36, 490412), (120, 2889, 35, 715583), (150, 2598, 34, 1066480),
    (200, 2308, 32, 1697099),
]
# fmt: on


def phi_dd(s, j0, x):  # divided difference table, not the closed form
    r = s - 1 - j0
    n = s + 1
    if r == 0:
        return Fr(1)
    t = [0] * (n + 1 - r) + list(range(1, r + 1))
    g = [Fr(max(a - x, 0)) ** n for a in t]
    for d in range(1, n + 1):
        g = [Fr(0) if t[i + d] == t[i] else (g[i + 1] - g[i]) / (t[i + d] - t[i]) for i in range(n + 1 - d)]
    return 1 - g[0]


for s, A, j0, W in CERT:
    u = [(m + s - 1 - 2 * j if j < m else 0) + max(0, j - j0) for j in range(s)]
    mu = l * (k - 1) // A + 1
    lhs = (k - 1) * l ** (s + 1) * phi_dd(s, j0, Fr(W, l)) * prod(u)
    rhs = 2**128 * (mu + W + sum(u)) ** (s + 1)
    print('cert', s, A, lhs > rhs, l * (l + 1) * p ** (2 * s - 2) < 2 ** (32 * s), round(A * 768 / M, 3), flush=True)
lb = lambda x: log2(x >> (x.bit_length() - 64)) + x.bit_length() - 64 if x.bit_length() > 64 else log2(x)
LC = lambda n, j: lb(comb(n, j))


def KL(y, f):
    return log2(1 / f) if y >= 1 else y * log2(y / f) + (1 - y) * log2((1 - y) / (1 - f))


def lse(v):
    a = max(v)
    return a + log2(sum(2 ** (x - a) for x in v))


def row(lam, n0, rad, s, st, t0, o, detail=False, bits=None):
    ns = [x for x, c in st for _ in range(c)]
    t = len(ns)
    n = sum(ns)
    lns = log2(t) + sum(map(log2, ns)) / t
    ND = -(-n0 // {40: 3, 255: 2}[rad])
    k1 = -(-ND // m)
    K = 747 + k1
    As = ceil(1.02 * sqrt(n * K))
    assert K <= As <= n and As * As > n * (K - 1)
    js = {k1 * x // 16 for x in range(17)}
    j = k1
    while j < As:
        js.add(j)
        j = floor(1.06 * j) + 1
    js = sorted(js | {As})
    R = len(js) - 1
    c1 = LC(n, k1)

    def d(j):
        if j < k1:
            return LC(n, j) + (ND - m * j) * log2(p)
        x = c1 - LC(j, k1)
        return min(x, log2(n * (j - k1 + 1) / (j * j - n * (k1 - 1)))) if j * j > n * (k1 - 1) else x

    dg = [d(a + 1) for a in js[:-1]]
    th = sorted((A, lb(l * (l + 1) * p ** (2 * ss - 2))) for ss, A, _, _ in CERT if ss <= s and A <= n0)
    A, L1 = th[0]
    # the likeliest digit, if reduced from that many bits
    f = -(-(2**bits) // rad) / 2**bits if bits else 1 / rad

    def ok(lm):
        for g in range(R):
            a = n0 * 2 ** ((-lm + t * (lns - log2(js[g + 1]))) / t0)
            if a >= n0:
                continue
            y = (a - A) / (n0 - A)
            if y < f or (n0 - A) * KL(y, f) < L1 + dg[g] + 134 + log2(R):
                return False
        return True

    lo, hi = lam - 2, lam + 4
    for _ in range(30):
        md = (lo + hi) / 2
        if ok(md):
            lo = md
        else:
            hi = md
    ag = [n0 * 2 ** ((-lam + t * (lns - log2(js[g + 1]))) / t0) for g in range(R)]
    I = len(th) + 1
    eta = log2(I / 2) + 4 * o * (log2(4480) - 128)
    L0 = log2(n * (As - K + 1) / (As * As - n * (K - 1)))
    T = [-134, min(eta / 2 + L0, eta + 2 * L0)]
    for i, (a, L) in enumerate(th):
        an = th[i + 1][0] if i + 1 < len(th) else n0
        v = [-1e9]
        for g in range(R):
            if ag[g] >= n0:
                continue
            if an == n0 or (ag[g] - an) / (n0 - an) <= f:
                v.append(dg[g])
            else:
                v.append(dg[g] - (n0 - an) * KL((ag[g] - an) / (n0 - an), f))
        pi = min(0, lse(v))
        T.append(min(eta / 2 + L + pi, eta + 2 * L + pi))
        if detail:
            print('  coverage', a, 'to', an, 'log L %.1f' % L, 'log of expected class size %.1f' % (L + pi))
    for j in (floor(2 ** (lns - lam / t)), floor(2 ** (lns - lam / t)) + 1, k1, As) if detail else ():
        x = t * (lns - log2(j))
        print(
            '  agreement',
            j,
            'bits from leaves %.1f' % x,
            'share of right digits %.3f' % min(1, 2 ** ((x - lam) / t0)),
            'log candidates %.1f' % d(j),
        )
    if bits:
        return ok(lam), lo - lam, lse(T)
    H = sum(round(log(x, 3)) for x in ns)
    nat = n0 + n + sum((x - 1) // 2 for x in ns) + ceil(t / 2) + o
    print(
        'row',
        lam,
        'v',
        t0 + t + H + ceil(t / 2) + o,
        'H',
        H,
        'ok',
        ok(lam),
        'margin %.3f' % (lo - lam),
        'psi2 %.2f' % lse(T),
        'log of 2^-theta/L1 %.0f' % (-134 - L1),
        'b %.1f' % ((n0 + n) / 747),
        'native',
        nat,
        'limbs',
        48 * t0 + 64 * o,
        'n>p',
        n > p,
        'bits',
        768 * (t0 + t) + 1024 * o,
        'N_D',
        ND,
        flush=True,
    )
    return lo - lam


ROWS = [
    (84, 8964, 255, 200, [(81, 3), (243, 11)], 59, 13),
    (84, 13446, 255, 200, [(243, 14)], 41, 11),
    (84, 14940, 255, 200, [(243, 2), (729, 10)], 36, 11),
    (84, 17928, 40, 120, [(729, 3), (2187, 7)], 37, 9),
    (84, 26892, 40, 120, [(729, 1), (2187, 9)], 29, 9),
    (84, 35856, 40, 150, [(2187, 1), (6561, 8)], 25, 7),
    (84, 35856, 40, 150, [(6561, 3), (19683, 5)], 24, 8),
    (84, 47808, 40, 120, [(59049, 7)], 20, 7),
    (104, 10458, 255, 200, [(27, 4), (81, 17)], 68, 13),
    (104, 13446, 255, 200, [(243, 2), (729, 12)], 47, 11),
    (104, 17928, 255, 150, [(729, 1), (2187, 11)], 36, 11),
    (104, 26892, 40, 120, [(6561, 1), (19683, 8)], 33, 10),
    (104, 35856, 40, 120, [(59049, 7), (177147, 1)], 28, 9),
]
margins = [row(*a) for a in ROWS]
print('one more bit for the three rows with a margin above 1, with 0, 1 and 2 more pin calls')
for a in [
    (13446, 255, 200, [(243, 14)], 41, 11),
    (14940, 255, 200, [(243, 2), (729, 10)], 36, 11),
    (35856, 40, 150, [(2187, 1), (6561, 8)], 25, 7),
]:
    for x in range(3):
        row(85, *a[:-1], a[-1] + x)
print('the example of Section G')
row(104, 13446, 255, 200, [(243, 2), (729, 12)], 47, 11, True)
print('digits reduced from w random bits: rows that meet the band condition, largest loss of margin, largest psi2')
for w in (8, 16, 24, 32):
    r = [row(*a, bits=w) for a in ROWS]
    loss = max(x - y[1] for x, y in zip(margins, r) if y[0])
    print(w, sum(y[0] for y in r), 'of', len(r), '%.4f %.2f' % (loss, max(y[2] for y in r if y[0])))
