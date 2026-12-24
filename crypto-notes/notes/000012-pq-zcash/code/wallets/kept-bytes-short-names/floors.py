# Computes the lower bounds on kept bytes and name lengths (Section H), and checks several inequalities on small cases.
import itertools, random
from math import log2, comb, sqrt, ceil
from fractions import Fraction as Fr


def h(x):
    x = min(x, 0.5)
    return 0 if x <= 0 else -x * log2(x) - (1 - x) * log2(1 - x)


def dl(Q, lp, pw):
    return Q**pw / 2.0**lp


def dp(lp, pw, q1, qa, nu=None):
    best = (1e9, 0)
    for r in range(2, 260):
        for t4 in range(160, 1100):
            t = t4 / 4
            N = 2 * r * 2.0 ** (q1 + t)
            best = min(best, (dl(3 * 2.0**qa + N, lp, pw) + 3 * 2.0 ** (qa - t) + 2.0**-r, log2(N)))
    # delta' + delta_v (+ allowance 2^-nu), log N
    return best[0] + dl(3 * 2.0**qa, lp, pw) + (2.0**-nu if nu else 0), best[1]


g = e = 2.0**-40


def fl(lam, d, eps=2.0**-64, v=40):
    return ((1 - g) * (lam + v) - h(g) + max(0, (1 - e - d) * -log2(eps / 2**v + d) - h(e + d))) / 8


def tr_ok(lp, pw, qa, k):
    Q = 9 * 2.0**qa + 2.0**42
    return 2 * 2.0**k * dl(Q, lp, pw) <= Q / 2.0**128  # q=3qA, RW<=2q+W


print(
    'strangers: delta=Q^pw/2^lp; q1,qA | log N, log 1/(delta1+delta_v) | bytes W=T eps 2^-64, eps 2^-40 after transfer, eps 2^-64 after transfer | condition of transfer lemma (c) holds | bytes at V=2^49, before transfer'
)
for lp, pw, a, k in [
    (256, 2, (16, 45), 29), (256, 2, (16, 54), 38), (256, 2, (48, 45), 29), (256, 2, (57, 54), 38),
    (256, 1, (16, 45), 29), (256, 1, (16, 54), 38), (256, 1, (16, 45, 80), 29), (256, 1, (48, 45), 29),
    (256, 1, (57, 54), 38), (216, 1, (16, 45), 29), (216, 1, (16, 54), 38), (216, 1, (48, 45), 29),
    (216, 1, (57, 54), 38), (128, 1, (16, 45), 29), (128, 1, (16, 54), 38), (216, 2, (16, 45), 29),
    (216, 2, (16, 54), 38), (256, 2, (16, 75), 29), (256, 1, (16, 75), 29), (216, 1, (48, 75), 29),
    (216, 1, (57, 75), 38), (256, 2, (48, 75), 29), (256, 2, (57, 75), 38), (128, 1, (48, 45), 29),
    (128, 1, (57, 54), 38), (216, 2, (48, 45), 29), (216, 2, (57, 54), 38),
]:
    d, N = dp(lp, pw, *a)
    d = min(d, 0.999)
    print(
        lp,
        pw,
        a,
        '| %.0f %.1f | %.1f %.1f %.2f | %s | %.1f'
        % (N, -log2(d), fl(128, d), fl(125, d, 2.0**-40), fl(125, d), tr_ok(lp, pw, a[1], k), fl(128, d, v=49)),
    )
print('key stretching, 2^32 queries in Gen, after transfer:')
for lp, pw in ((256, 2), (256, 1), (216, 1)):
    print(
        lp,
        pw,
        [
            (
                '%.1f' % fl(93, dp(lp, pw, 32, k + 32)[0]),
                'loss %.1f' % (fl(128, dp(lp, pw, 16, k + 16)[0]) - fl(96, dp(lp, pw, 32, k + 32)[0])),
                tr_ok(lp, pw, k + 32, k),
            )
            for k in (29, 38)
        ],
    )
print("payer and payee both scan a year's records, delta=Q^2/2^256, after transfer with q=3*2^(k+q1):")
for k, q1 in ((29, 32), (38, 41)):
    d = dp(256, 2, q1, k + 16)[0] + dl(3 * 2.0 ** (k + q1), 256, 2)
    base = fl(125, dp(256, 2, 16, k + 16)[0])
    print(
        ' q1 %d debit %.1f bits, %.1f B, loss %.1f, condition of (c) holds %s, gamma raised by 2^%.0f'
        % (q1, -log2(d), fl(125 - q1, d), base - fl(125 - q1, d), tr_ok(256, 2, k + q1, k), log2(48) + k + q1 - 128)
    )
print(
    'credit term: log Q and log delta that (c) needs per slot, bytes if delta=Q/2^128 per slot:',
    ['%.1f %.1f %.1f' % (log2(9) + k + 16, log2(9) + 16 - 128 - 1, (128 + 40 - k - 2) / 8) for k in (29, 38)],
)
cap = log2(2.1e15)
E = log2(2.718281828459045)  # cap: supply in base units
print(
    'supply bits %.2f; scan of 2^41 costs %.1f B; days at 100/s, 50000/s: %.0f %.0f; epoch log k %.1f %.1f'
    % (cap, 41 / 8, 2**29 / 100 / 86400, 2**38 / 5e4 / 86400, log2(4096 * 75 * 100), log2(4096 * 75 * 5e4))
)
for k in (29, 38, 32, 41):
    print(
        ' k',
        k,
        'log V %.1f credit %.1f B; sorted tags plus visible values %.1f B'
        % (cap - k, (128 + cap - k) / 8, (128 + E + E + log2(2 ** (cap - k) + 1)) / 8),
    )


def probe_loss(k, w, q, n, z=10, m=None):
    m = k if m is None else m  # log of the number of cells
    best = 1
    for lt in range(1, 60):
        th = 2 ** (-lt / 4)
        s = q * (w + m) + z
        mu = 2 * s * 0.6931471805599453 / (2**k * th * th)
        for x in range(1, n + 1):
            if q * m + log2(comb(n, x)) + x * log2(min(mu, 1)) <= -z:
                best = min(best, th + (x - 1) / n + 2 * 2**-z)
                break
    return best


for k in (32, 41):
    v = cap - k
    for q in (1, 2, 8, 16):
        f = probe_loss(k, 256, q, 64)
        print(
            'channels, probes k=2^%d q=%d f=%.3f' % (k, q, f),
            ['%.1f' % (((1 - f) * L + v - log2(f) - 1) / 8) for L in (108, 122)],
        )
    print(
        ' first q with f=1:',
        next(q for q in range(1, 64) if probe_loss(k, 256, q, 64) >= 1),
        ' probe-free bound eps 2^-64, 2^-40: %.1f %.1f' % ((64 + v) / 8, (40 + v) / 8),
        ' first q where the probe-free bound wins',
        [
            (
                L,
                le,
                next(q for q in range(1, 64) if (lambda f: (1 - f) * L - log2(f) - 1)(probe_loss(k, 256, q, 64)) <= le),
            )
            for L in (108, 122)
            for le in (64, 40)
        ],
    )
    for le in (64, 40):
        f = (256 / 64 + 1) / le
        print(
            ' payer entropy 256 bits, eps 2^-%d f=%.3f' % (le, f),
            ['%.1f' % (((1 - f) * L + v - log2(f) - 1) / 8) for L in (108, 122)],
        )
    f = probe_loss(k, 512, 4, 64, m=k + 2)
    print(
        ' two lookups by tag, 4k cells of 512 bits, q=4: f=%.3f' % f,
        ['%.1f' % (((1 - f) * L + v - log2(f) - 1) / 8) for L in (108, 122)],
    )
    print(' n=8,q=2: f=%.2f, payer entropy 256 bits f=%.2f' % (probe_loss(k, 256, 2, 8), 33 / 64))
print(
    ' seed bits for 64 of 2^32:',
    64 * 26,
    ' largest n at 256 bits:',
    max(n for n in range(1, 64) if n * (32 - log2(n)) <= 256),
    ' f at k=2^11,q=1:',
    probe_loss(11, 256, 1, 64),
)
for m in (0, 1, 2, 3, 5):
    gg = m + 1
    a0 = (122 + log2(comb(64, gg))) / gg
    print(
        'm',
        m,
        'withholding T=64 W=T: V=2^40 after transfer %.1f, in supply %.1f %.1f; W=2^20 T %.1f'
        % ((a0 - 3 / gg + 40) / 8, (a0 + cap - 29) / 8, (a0 + cap - 38) / 8, (a0 - 23 / gg + 40) / 8),
        '| b classical',
        [ceil((128 + log2(comb(T - 1, m))) / gg) for T in (64, 1024)],
        'b indexed quantum 2^64',
        [ceil((133 + log2(comb(T, gg))) / gg) for T in (64, 1024)],
        '2^128',
        [ceil((261 + log2(comb(T, gg))) / gg) for T in (64, 1024)],
    )
print(
    'two tables, b=67 T=64: fixed group',
    [67 + n - 6 + 1 for n in (29, 38)],
    'free groups',
    [67 + 1 + (n - 6) / 2 for n in (29, 38)],
)
print(
    'resampling periods: log k, log work',
    [(k, k + 20 + 69) for k in (29, 38)],
    'share %.4f' % ((1 - 1 / 2.718281828) / 69),
)


def two_periods(beta, k):
    # least log(work / success probability) for evidence from two periods, with its alpha and number of periods
    best = (1e9, 0, 0)
    for i in range(1, 2000):
        al = i / 10000
        s = (1 - 1 / 2.718281828) * al / (1 + al)
        tau = ceil(2 / s)
        best = min(best, ((1 + al) * (beta + 1) + k + 20 + log2(tau * 2 / s), al, tau))
    return best


for k in (29, 38):
    print(
        ' two periods k=2^%d beta=67: log(work/success) %.1f at alpha %.3f, %d periods;' % (k, *two_periods(67, k)),
        'largest beta ruled out %.1f, for one period %d'
        % (max(x / 10 for x in range(400, 800) if two_periods(x / 10, k)[0] <= 128), 128 - k - 20 - 1),
    )
print('names, statistical: log M >=', [(n, n + 40 - 2) for n in (32, 41)])
chi = 2.0**-40
for lp, pw in ((256, 1), (216, 1), (256, 2), (128, 1)):
    for n in (32, 41):
        c = log2(400) + 32 + n
        Q = c + 80
        best = max(
            (n + log2((0.5 - dl(2.0 ** (x / 8), lp, pw) - chi) / (chi + 2 ** ((c - x / 8) / 2))), x / 8)
            for x in range(int(8 * c) + 16, 8 * 170)
            if dl(2.0 ** (x / 8), lp, pw) < 0.49 and x / 8 <= Q
        )
        print('names, oracle', lp, pw, n, 'log M >= %.1f at log Q = %.1f' % best)
for G, B in ((64, 2**23), (1024, 2**28)):
    print('swap', [round(sqrt(G / (B * s)), 3) for s in (1e-2, 1e-4)])


# skew set pairs: exhaustive maximum on small ground sets
def mx(a, b, n):
    P = [
        (sum(1 << i for i in A), sum(1 << i for i in B))
        for A in itertools.combinations(range(n), a)
        for B in itertools.combinations(range(n), b)
        if not set(A) & set(B)
    ]

    def go(c):
        return 1 + max((go([p for p in c if p[0] & x[1]]) for x in c), default=-1) if c else 0

    return go(P)


print(
    'skew',
    [(a, b, n, mx(a, b, n), comb(a + b, a)) for a, b, n in ((1, 1, 4), (1, 2, 5), (2, 1, 5), (1, 3, 5), (2, 2, 5))],
)


# switch tree written in order reads back its state
def tr(a, b):
    return None if a == 0 or b == 0 else (tr(a, b - 1), tr(a - 1, b))


def sz(t):
    return 1 if t is None else sz(t[0]) + sz(t[1])


def cells(t, p=''):
    return [] if t is None else cells(t[0], p + 'l') + [p] + cells(t[1], p + 'r')


def dn(t, T, p=''):
    return 0 if t is None else (sz(t[0]) + dn(t[1], T, p + 'r') if p in T else dn(t[0], T, p + 'l'))


def rd(t, i):
    return dn(t, set(cells(t)[:i]))


print(
    'tree',
    all(
        rd(tr(a, b), i) == i and sz(tr(a, b)) == comb(a + b, a)
        for a in range(5)
        for b in range(5)
        for i in range(comb(a + b, a))
    ),
)
# Theorem 14(a) on random distributions; Lemma 2 on a grid
random.seed(1)
w = 1
for _ in range(20000):
    N, M = random.randint(2, 6), random.randint(2, 12)
    mu = []
    for u in range(N):
        p = [random.random() ** random.randint(1, 20) + 1e-12 for _ in range(M)]
        s = sum(p)
        mu.append([x / s for x in p])
    W = [sum(m[j] for m in mu) for j in range(M)]
    c = [max(0, W[j] ** 2 - sum(m[j] ** 2 for m in mu)) for j in range(M)]
    w = min(w, sqrt(sum(c) / N * M / N) - sum(c[j] / W[j] for j in range(M)) / N)
print('name bound min slack %.2e' % w)
print(
    'truncation', all(1 - (1 - x / 1000) ** R >= min(1, R * x / 1000) / 2 for x in range(1001) for R in range(1, 200))
)
# swap game (Theorem 18): optimal adaptive stopping after the name is shown, two rounds, exact
from functools import lru_cache


def swap(c0, c1, hh):
    tot = 0
    for y in range(len(c0)):

        @lru_cache(None)
        def V(a, A, b, B):
            v = abs(Fr(a, A) - Fr(b, B))
            if A > hh:
                v = max(
                    v,
                    Fr(a, A) * (V(a - 1, A - 1, b, B) if a else 0) + Fr(A - a, A) * (V(a, A - 1, b, B) if A > a else 0),
                )
            if B > hh:
                v = max(
                    v,
                    Fr(b, B) * (V(a, A, b - 1, B - 1) if b else 0) + Fr(B - b, B) * (V(a, A, b, B - 1) if B > b else 0),
                )
            return v

        tot += V(c0[y], sum(c0), c1[y], sum(c1))
    return float(tot / 2)


for hh in (8, 16, 24):
    print(
        'swap exact G=4 B=32 shift 1 h',
        hh,
        '%.3f bound %.3f' % (swap((8, 8, 8, 8, 0), (0, 8, 8, 8, 8), hh), 0.25 + sqrt(4 / hh)),
    )
