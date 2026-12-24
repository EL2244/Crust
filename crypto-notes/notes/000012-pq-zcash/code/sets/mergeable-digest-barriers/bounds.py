# Lower bounds for mergeable digests and addable commitments built from a random oracle alone.
# A length is ruled out at lam bits if an attacker with unlimited computation has queries / advantage < 2^lam.
from math import *
import numpy as np, random, hashlib
from scipy.stats import binom


def lC(n, r):
    return (lgamma(n + 1) - lgamma(r + 1) - lgamma(n - r + 1)) / log(2)


def lbig(lm, k):
    return k * lm - lgamma(k + 1) / log(2)  # log2 C(2^lm,k), 2^lm >> k^2


def th(B, r, d):
    a = 1 / r + d
    if a >= 1:
        return 0
    a0 = B ** (a - 1)
    k = (1 - a0**r) / (1 - a0)
    x = k * (a * (B - 1) - B**a + 1) / (B ** (r * a) - 1 - r * a * (B - 1))
    return x / (1 + x) if x > 0 else 0


RS = [1 + i / 100 for i in range(5, 150)] + [2.5 + i / 10 for i in range(0, 60)]
from functools import lru_cache


@lru_cache(None)
def bt(B, d):
    t, r = max((th(B, r, d), r) for r in RS)
    return floor(t * 1e4) / 1e4, round(r, 2)


def e1(n, t, B, l):
    m = np.arange(n + 1)
    return float(np.sum(binom.pmf(m, n, t) * 2.0 ** np.minimum(0, l - m * log2(B))))


def two(B, r, d):
    s = 1 / (1 / r + d)
    v = np.exp(np.linspace(-12, 30, 4201))
    v = v[abs(v - 1) > 1e-3]
    best = 1
    for j in {1, 2, 3, B // 2, B - 1}:
        if 1 <= j < B:
            f = j / B
            Er = f * v**r + 1 - f
            a = (f * v + 1 - f) ** r
            S = (f * v**s + 1 - f) ** (r / s)
            best = min(best, np.min((S - a) / (Er - a)))
    return best


n = 8190
print(
    "bytes of the list: 255-bit",
    lbig(255, n) / 8,
    "384-bit",
    lbig(384, n) / 8,
    "256-bit hashes",
    lbig(256, n) / 8,
    "universe 2^128",
    lbig(128, n) / 8,
)
k = 2 * (127 - log2(17 * n * n))
print(
    "query-free merge, Q=2^127: kappa",
    k,
    "bytes",
    (k * n - 3) / 8,
    "log universe",
    k + 6 + log2(n),
    "c",
    16 / 7 * 64 / 63,
    1 / (1 + 16 / 7 * 64 / 63 * (exp(0.25) - 1)),
)
k = 2 * (191 - log2(17 * n * n))
print("query-free merge, Q=2^191: kappa", k, "bytes", (k * n - 3) / 8, "log universe", k + 6 + log2(n))
for l in (256, 384):
    print("query-free sums, logQ", l, [(k, round((l + lgamma(k + 1) / log(2)) / k + 1, 2)) for k in (2, 3, 4, 5, 16)])
print("query-free sums, k=5 q=256 Q=2^116.9 bits", lbig(115.9, 5), lbig(115.9, 5) / 8)
print("union forgery", lC(n, n // 2), log2(70) + 28, 0.65 - 2 ** (8182 - lC(n, n // 2)))
print(
    "perfect merging",
    1 - (1 / 8 + 2 ** (256 - 261) + 4 * 8 * 256 / (910 * 37) + 2**-48.5 * (8 * 8190 * 2**29 + 4 * e * 9 * 2**37)),
    log2(144) + 48.5,
)
print("disjoint sets, asymptotic form: max logN at 128", 128 / 9 - 2)


# collision on disjoint sets: g=1-eps1, last term h=g/(1+d), three small terms each x=g*d/50
def cost_disjoint(n, N, l, B, d, t, N0=0, extra=0):
    g = 1 - e1(n, t, B, l)
    if g < 1e-9:
        return None
    h = g / (1 + d)
    x = g * d / 50
    lM2 = log2(d / e) + log2(N / h) / d
    if lM2 > 600:
        return None
    M2 = 2**lM2 + 1
    M1 = (N0 + N) / (e * x) + 1
    tt = x / (2 * N)
    T = (M1 + M2 + 1) * N + (N0 + N) / (tt * x) + extra
    p = g - h - 3 * x - N0 / (e * M2)
    if p <= 0:
        return None
    return log2(T / p), log2(T), p, g


Bs = sorted(set(int(1.12**i) for i in range(7, 260)))


def maxl(n, N, L, q=0):
    # L bounds log2(T/p)
    best = (0,)
    d0 = next(i for i in range(30, 9900) if log2(N) * (1 + 1e4 / i) + log2(i / 1e4 / e) <= L)
    for di in range(d0, min(9900, int(d0 * 1.12) + 3), max(1, d0 // 250)):
        d = di / 1e4
        c = sorted(
            (
                (bt(B, d)[0] * log2(B), B)
                for B in (Bs if n > 1000 else Bs[::3])
                if q == 0 or log2(n * B * q * N) + 24 < L
            ),
            reverse=True,
        )
        for _, B in (c[:2] if n > 1000 else c[:22:3]):
            t, r = bt(B, d)
            if t <= 0:
                continue
            ok = lambda l: (lambda z: z is not None and z[0] < L)(
                cost_disjoint(n, N, l, B, d, t, n * B * q, n * B * q + 2 * N if q else 0)
            )
            if not ok(best[0] + 1):
                continue
            lo, hi = best[0] + 1, int(n * log2(B)) + 2
            while hi - lo > 1:
                m = (lo + hi) // 2
                if ok(m):
                    lo = m
                else:
                    hi = m
            z = cost_disjoint(n, N, lo, B, d, t, n * B * q, n * B * q + 2 * N if q else 0)
            best = (lo, lo // 8, B, r, d, t, round(z[1], 2), round(z[2], 4), round(z[3], 3))
    return best


for L in (128, 192):
    for lN in (14, 15, 16, 20, 24, 28, 32, 40, 46, 47):
        print("disjoint sets, longest state", L, lN, maxl(n, 2**lN, L), flush=True)
for B, r, d, t, l in ((2, 3.4, 0.57, 0.0346, 256), (3, 3, 0.53, 0.033, 384)):
    N = 2**14
    T = (37 * N + ceil(d / e * (2 * N) ** (1 / d)) + 1) * N + N * 200 * N * 100
    print("disjoint sets, short digest", l, th(B, r, d), log2(T), 1 - 1 / (37 * e) - 0.02 - 0.5 - e1(n, t, B, l))


# sum-checked commitments
def agree(n, t, B, l):
    tot = 0
    for m in range(n + 1):
        p = binom.pmf(m, n, t)
        if m == 0 or p < 1e-14:
            tot += p
            continue
        j = np.arange(m + 1)
        tail = np.logaddexp.accumulate(binom.logpmf(j, m, 1 / B)[::-1])[::-1]
        tot += p * np.exp(np.minimum(0, tail[1:] + l * log(2))).sum() / m
    return tot


for l, B, r, d, t in ((256, 32, 1.9, 0.341, 0.0462), (384, 64, 1.78, 0.302, 0.053)):
    nn = 4095
    N = 2**13
    N0 = nn * B * 256
    M2 = ceil(d / e * (10 * N) ** (1 / d))
    T = (37 * (N0 + N) + M2 + 1) * N + (N0 + N) * 2e4 * N + N0 + 2 * N
    print(
        "sums, agreement bound",
        l,
        th(B, r, d),
        log2(T),
        (1 - 1 / (37 * e) - N0 / (e * M2) - 0.02 - 0.1 - agree(nn, t, B, l)) / 2,
    )


def longest_sum(nn, c, q=256):
    if nn > 1000:
        return maxl(nn, c * nn, 128 - log2(4 * nn), q)
    N = c * nn
    L = 128 - log2(4 * nn)
    best = (0,)
    d0 = next(i for i in range(30, 9900, 5) if log2(N) * (1 + 1e4 / i) + log2(i / 1e4 / e) <= L)
    for di in range(d0, min(9900, int(d0 * 2.2)), 5):
        d = di / 1e4
        for B in [2**j for j in range(2, 60)] + [3 * 2**j for j in range(1, 12)]:
            t, r = bt(B, d)
            if t <= 0:
                continue
            cs = lambda l: cost_disjoint(nn, N, l, B, d, t, nn * B * q, nn * B * q + 2 * N)
            ok = lambda l: (lambda z: z is not None and z[0] < L)(cs(l))
            l = best[0]
            while ok(l + 1):
                l += 1
            if l > best[0]:
                z = cs(l)
                best = (l, l // 8, B, r, d, t, round(z[1], 2), round(z[2], 4), round(z[3], 3))
    return best


for nn in (5, 16, 46, 47, 48, 49, 128, 4095):
    z = longest_sum(nn, 2)
    print("sums, collision bound", nn, z, "log adv sum", round(log2(z[7] / (2 * nn)), 1), flush=True)


def thr(c, l):
    lo, hi = 16, 784
    while hi - lo > 1:
        m = (lo + hi) // 2
        if longest_sum(m, c)[0] >= l:
            hi = m
        else:
            lo = m
    return hi, longest_sum(hi, c)


for c, l in ((2, 256), (16, 256), (256, 256), (4096, 256), (65536, 256), (2, 384)):
    print("sums, least terms", c, l, thr(c, l), flush=True)


# one-shot additive openings
def lK(q, s):
    a = [lC(q, i) for i in range(min(s, q) + 1)]
    m = max(a)
    return m + log2(sum(2 ** (x - m) for x in a))


def cost_oneshot(n, q, s):
    qv = (n + 1) * q
    z = n * q + qv
    g = 1 - (q // (s + 1)) / n
    k = lK(q, s)
    if g <= 0 or k > 200 or s > q:
        return None
    xi = g / 6
    Kp = 2**k * log(1 / xi) / xi + 1
    M = 3 * (q + Kp * (q + qv)) / (e * g) + 1
    ze = g / 1000
    t = g / (2000 * (n + 1) * z)
    T = (n + 1 + 2 * M) * q + 2 * q / (t * ze) + Kp * (q + qv)
    su = (g - 2 * n * z * t - g / 3 - 2 * xi - ze) / 2 - z * t
    return log2(T / (su / 2)), log2(T), su


for nn in (1, 3, 4, 15, 63, 511, 4094):
    best = (0,)
    for s in range(0, 140):
        ok = lambda q: (lambda z: z is not None and z[0] < 128)(cost_oneshot(nn, q, s))
        lo, hi = max(s, 1), 10**6
        if not ok(lo):
            continue
        while hi - lo > 1:
            m = (lo + hi) // 2
            if ok(m):
                lo = m
            else:
                hi = m
        if lo > best[0]:
            best = (lo, s, cost_oneshot(nn, lo, s))
    print("one-shot openings", nn + 1, best, flush=True)
# numerical tests of the hypercontractive inequality for erasure
rg = np.random.default_rng(1)
for B, r, d in (
    (2, 3.4, 0.57),
    (3, 3, 0.53),
    (32, 1.9, 0.341),
    (55, 2, 0.125),
    (83, 1.56, 0.1871),
    (801, 1.4, 0.1301),
    (1125, 1.39, 0.1238),
):
    t = th(B, r, d)
    s = 1 / (1 / r + d)
    m = 0
    for _ in range(20000):
        g = np.exp(rg.normal(0, rg.uniform(0.01, 4), B)) * (rg.random(B) < rg.random())
        if g.sum() > 0:
            m = max(m, (t * np.mean(g**r) + (1 - t) * g.mean() ** r) / np.mean(g**s) ** (r / s))
    print("erasure", B, r, d, round(t, 4), "two-valued ceiling", round(two(B, r, d), 4), "max ratio", m)
# additive opening with one more message: sizes and a toy run
print("two-message opening", lC(133, 66), 2 ** (128 - lC(133, 66)), 66 * 48 + 67 * 32, 67 * 16)
P = 2**127 - 1
H = lambda *a: hashlib.sha256(repr(a).encode()).digest()


def ev(f, x):
    y = 0
    for c in reversed(f):
        y = (y * x + c) % P
    return y


def com(i, v, m, t):
    f = [v] + [random.randrange(P) for _ in range(t)]
    sa = [random.getrandbits(256) for _ in range(m)]
    lv = [H(1, i, a, ev(f, a + 1), sa[a]) for a in range(m)]
    return H(2, i, lv), f, sa, lv


ch = lambda cvs, U, m, t: sorted(random.Random(H(3, cvs, U)).sample(range(m), t))


def V(cvs, v, U, ops, m, t):
    A = ch(cvs, U, m, t)
    if len(U) != t + 1 or U[0] != v % P or len(ops) != len(cvs):
        return False
    for i, (cv, (rest, o)) in enumerate(zip(cvs, ops)):
        if H(2, i, [H(1, i, a, *o[a]) if a in A else rest[a] for a in range(m)]) != cv:
            return False
    return all(sum(o[a][0] for _, o in ops) % P == ev(U, a + 1) for a in A)


def run(k, m, t, cheat):
    ps = [com(i, random.randrange(2), m, t) for i in range(k)]
    cvs = [p[0] for p in ps]
    U = [sum(p[1][i] for p in ps) % P for i in range(t + 1)]
    if cheat:
        z = [random.randrange(1, P)]
        for a in random.sample(range(m), t):
            z = [((z[i - 1] if i else 0) - (a + 1) * (z[i] if i < len(z) else 0)) % P for i in range(len(z) + 1)]
        U = [(u + w) % P for u, w in zip(U, z)]
    A = ch(cvs, U, m, t)
    ops = [({a: p[3][a] for a in range(m) if a not in A}, {a: (ev(p[1], a + 1), p[2][a]) for a in A}) for p in ps]
    return V(cvs, U[0], U, ops, m, t)


def left_out(m, t):
    """A prover that opens one party of two, and claims that party's value as the sum."""
    (c0, f, sa, lv), (c1, *_) = com(0, 0, m, t), com(1, 1, m, t)
    A = ch([c0, c1], f, m, t)
    return V([c0, c1], 0, f, [(lv, {a: (ev(f, a + 1), sa[a]) for a in A})], m, t)


assert not left_out(8, 4)
random.seed(1)
print("two-message opening, honest 300 parties", run(300, 133, 66, 0), "cheat", run(16, 133, 66, 1))
for k in (2, 16, 64):
    print("two-message opening, cheat rate m=8 t=4", k, sum(run(k, 8, 4, 1) for _ in range(7000)) / 7000, 1 / 70)
