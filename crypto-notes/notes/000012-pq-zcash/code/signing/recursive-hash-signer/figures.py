# Figures for the signer with 192-bit values. Bits are log2 of the work at which a bound reaches 1.
# A() evaluates Theorem A' (fixed functions, classical); B() evaluates Theorem B' (random functions, classical and
# quantum).
from mpmath import mp, mpf, log, sqrt, floor
import random

mp.prec = 600
lg = lambda x: float(log(x, 2))
P = lambda e: mpf(2) ** e
L = lambda x: log(x, 2)
v, d, t, k, z, h = 77, 84, 256, 26, 11, 64
hs = [5, 5, 6] * 4
base = [min(max(v * (2 * j + 1) // (2 * d) - 7, 0), v - 15) for j in range(d)]


def count(win, cap=None):
    f = {0: 1}
    for i in range(v):
        g = {}
        for s, c in f.items():
            for a in range((3 if cap is None else cap[i]) + 1):
                if s + a > d:
                    break
                if win and a and not 0 <= i - base[s + a - 1] < 15:
                    continue
                g[s + a] = g.get(s + a, 0) + c
        f = g
    return f.get(d, 0)


D = mpf(count(0)) / P(152)
W = mpf(count(1)) / P(152)
print('density D', lg(D), 'W', lg(W), '1 in', float(1 / W), 'window cost', lg(D / W), 'max base', max(base))
print(
    'no counter',
    lg((1 - W) ** (2**24)),
    'no try, R distinct',
    lg((1 - P(-11)) ** (2**24)),
    'half',
    lg((1 - P(-11)) ** (2**23)),
)
p = 1 - (1 - P(-11)) ** 256
print('R tries', float(1 / p))
keys = sum(P(sum(hs[: l + 1])) for l in range(12))
trees = sum(P(sum(hs[:l])) for l in range(12))
ad = keys * (3 * v + 2 + 1) + (keys - 2 * trees + 1) + P(64) * (k * (256 + 254) + 2)
ev = ad + keys * (1 / W - 1)
calls = ev + keys * 28 + P(64) * 18
print('addresses', lg(ad), 'evaluations', lg(ev), 'calls', lg(calls), 'bytes', lg(ad * 24))
print(
    'table calls with Lambda',
    lg(calls + keys * 30 + P(64) * k * 97),
    'bytes with secrets',
    lg((ad + keys * v + P(64) * k * 256) * 24),
)
calls += keys * 30 + P(64) * k * 97
print(
    'Vf evals',
    1 + k * 8 + 2 + 12 * (1 + d + 2) + sum(hs) - 12 + 1,
    'calls',
    2 + k * 8 + 20 + 12 * (1 + d + 30) + sum(hs) - 12 + 1,
    'unrouted',
    1663 + 12 * (3 * v - d),
    'bytes',
    32 + 24 + 4 + k * 9 * 24 + 12 * (4 + v * 24) + 64 * 24,
)
sg = 1 + 2048 + 1 / p + 1 + k * (97 + 256 + 254) + 20 + sum(2**x * (30 + 3 * v + 30) + 2**x - 2 for x in hs) + 12 / W
print('sign calls', float(sg), lg(sg))


def XX(Q):
    X = X2 = mpf(0)
    b = (1 - P(-h)) ** Q
    for g in range(0, 4000):
        e1 = 1 - (1 - mpf(1) / t) ** g
        e2 = 1 - 2 * (1 - mpf(1) / t) ** g + (1 - mpf(2) / t) ** g
        X += b * e1**k
        X2 += b * (e1 / t + (1 - mpf(1) / t) * e2) ** k
        b = b * (Q - g) / (g + 1) / (P(h) - 1)
    return X, X2


def e2(N, Q):
    X, X2 = XX(Q)
    V = N * P(-h) * X2
    th = max(P(-141), X + sqrt(V) / 2)
    return P(-z) * (th + V / (4 * (th - X)))


fl = lambda x, n=2: int(floor(x * 10**n)) / 10**n


def B(N, Q, es, phi):
    e = [e2(N, Q)] + es
    return fl(L((1 - phi) / sum(e))), fl(L((1 - sqrt(P(20) * sum(e) + phi)) / (2 * sum(sqrt(x) for x in e))))


X, X2 = XX(P(64))
print('X', lg(X), 'X2', lg(X2), 'excess at 2^30', lg(e2(P(30), P(64)) - P(-152)))
for N in (0, 30, 40):
    print('random, N=2^%d' % N, [(q, B(P(N), P(q), [P(-176)], 5 * P(2 * N - 257))) for q in (64, 65, 66, 68, 70)])
print('random, N = Q = 2^40', B(P(40), P(40), [P(-176)], 5 * P(80 - 257)))
print(
    'random, 2^46 host keys', B(P(30), P(64), [P(-176)], 5 * P(92 - 257)), 'cap 32:', lg(P(-64) * (mpf(32) / 256) ** 26)
)
for kap in (256, 192, 160, 128):
    print(
        'random, derived seeds, kappa',
        kap,
        [
            (
                N,
                B(P(N), P(64), [P(-176), P(N - kap)], 5 * P(2 * N - 257) + P(2 * N) * (P(-kap) + P(-256))),
                lg(P(2 * N) * P(-kap)),
            )
            for N in (0, 30)
        ],
    )


def A(N, br):
    a = P(-257)
    b = P(N) * br
    return fl(lg((-b + sqrt(b * b + 4 * a)) / (2 * a)), 2)


w = P(-152) + P(-z) * X + 7 * P(-192)
print('ITSR*', lg(P(-z) * X), 'bracket without PRF', lg(w))
x = XX(mpf('8.52') * p * P(64))[0]
y = XX(mpf('8.52') * P(53))[0]
w = P(-152) + P(-z) * x + y + P(-176) + 7 * P(-192)
print(
    'q0 = 8.52 Q: ITSR*',
    lg(P(-z) * x + y + P(-176)),
    'other indices',
    lg(y),
    'bracket',
    lg(w),
    'lg of Chernoff exponent',
    lg((8.52 * p - 1) ** 2 / (2 * 8.52 * p) * P(64)),
    'five single games',
    A(0, 16 * P(-128)),
    A(30, 16 * P(-128)),
)
print(
    'count 0.1175: lg of Chernoff exponent in bits',
    lg((mpf('8.52') * mpf('0.1175') - 1) ** 2 / (2 * mpf('8.52') * mpf('0.1175')) * P(64) / log(2)),
    'Map* at 0',
    lg(p * x),
    'free coin',
    64 + 16 - 192,
)
# Theorem A' with 3 PRF terms, or 6 with derived seeds. The strength of the PRF is a hypothesis of the calculation:
# 128 bits is BLAKE3's target, and 165 is enough for the term not to matter. Generic key search costs 256 bits.
for n in (3, 6):
    print(
        n,
        'PRF: all at 128',
        A(0, (n + 9) * P(-128)),
        A(30, (n + 9) * P(-128)),
        '| PRF 128',
        A(0, w + n * P(-128)),
        A(30, w + n * P(-128)),
        '| PRF 165',
        A(0, w + n * P(-165)),
        A(30, w + n * P(-165)),
    )
print(
    'vacuous past',
    [fl(b - lg(sg), 1) for b in (94.4, 96.4, 121.7)],
    'floor at full load',
    94 + lg(sg) - 121.73,
    'first stage as time, a key',
    lg(calls * w),
    lg(calls * 12 * P(-128)),
)
# Theorem A' against quantum attackers, with the 17 kB signer's values at these widths: N (a q^2 + b q) = 1.
qa = 32 * P(-152) + P(-z) * x + 224 * P(-192)
qb = 24 * P(-96) + 36 * P(mpf(-187) / 2)
qbits = [lg((-qb + sqrt(qb * qb + 4 * qa / P(N))) / (2 * qa)) for N in (0, 30)]
print('fixed, quantum', [fl(b) for b in qbits], 'vacuous past', [fl(b - lg(sg)) for b in qbits])
print('eight proofs of two slots, bytes', 8 * 79326)
for q in (65, 66, 68, 70):
    x = XX(mpf('8.52') * p * P(q))[0]
    ww = P(-152) + P(-z) * x + P(-170) + 3 * P(-165)
    print('fixed, Q', q, A(0, ww), A(30, ww))
# two digests under one one-time key
random.seed(1)
f = [{0: 1}]
for i in range(v):
    g = {}
    for s, c in f[-1].items():
        for a in range(4):
            if s + a <= d and not (a and not 0 <= i - base[s + a - 1] < 15):
                g[s + a] = g.get(s + a, 0) + c
    f.append(g)


def draw():
    s = d
    o = []
    for i in range(v - 1, -1, -1):
        ws = [f[i].get(s - a, 0) if not (a and (s < 1 or not 0 <= i - base[s - 1] < 15)) else 0 for a in range(4)]
        r = random.randrange(sum(ws))
        a = 0
        while r >= ws[a]:
            r -= ws[a]
            a += 1
        o.append(a)
        s -= a
    return o[::-1]


import math

n = 4096
b = [152 - math.log2(count(0, [max(x, y) for x, y in zip(draw(), draw())])) for _ in range(n)]
s = sorted(b)
print(
    'two uses: median',
    s[n // 2],
    '1%',
    s[n // 100],
    '99%',
    s[-n // 100],
    'min',
    s[0],
    'mean chance',
    -math.log2(sum(2**-x for x in b) / n),
)
