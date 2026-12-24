# pooling.py [shape..] : parameters of the pooling bound for untagged terminals with 5-ary trees (theta = 64, at most
# 256 long messages a layer, W = 2^126.6, T = Q).
# Prints the best j and m a hidden layer, lg x_0 and lg sum y where the bound reaches 1, and lg Q where it reaches 1 and
# 2^-20; last, the ranges.
# A two-level node layer pools k + 2 R delta columns at the query fork of its first tree. Without arguments: three
# sample shapes.
import sys, itertools
from math import log2, lgamma, log, ceil

lst = lambda s: [int(t.partition('x')[0]) for t in s.split(',') for _ in range(int(t.partition('x')[2] or 1))]
lc = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def ms(a, j, th):
    s = ceil(a / j)
    p = 1 - 1 / th
    m = ceil(s / p)
    while True:
        x = (s - 1) / m
        if x < p and m * (x * log2(x / p) + (1 - x) * log2((1 - x) / (1 - p))) >= 100:
            return m
        m += 1 + m // 2000


Ga = lambda n, a, q, j: sum(2 ** (lc(a - 1, q - i) + lc(n - a + 1, i) - lc(n, q)) for i in range(j))
g = lambda p, k: 64 - log2(int(p[k])) if int(p[k]) else 0
N = lambda s: sum(5**h for h in lst(s))


def layer(p):  # n, a, q, g, cells a call at the root, all columns
    n = N(p['dep'])
    w = n * 2 ** -g(p, 'thrpin')
    if 'jdep' not in p:
        return n, int(p['a']), int(p['q']), g(p, 'thrq'), w, n
    n0 = N(p['jdep'])
    return (
        n0,
        int(p['jk']) + 2 * len(lst(p['ja'])) * int(p['jd']),
        int(p['jq']),
        g(p, 'thrjq'),
        max(w, n0 * 2 ** -g(p, 'thrjp')),
        n + n0,
    )


def bits(P, tg):
    best = (0,)
    for js in itertools.product(*[range(2, x[2]) for x in P]):
        m = [ms(x[1], j, 64) for x, j in zip(P, js)]
        b = sum(64 * Ga(*x[:3], j) * 2 ** -x[3] for x, j in zip(P, js))
        x = [0] * (len(P) + 1)
        for d in range(len(P))[::-1]:
            x[d] = m[d] * 2 ** -P[d][3] + (m[d] + 1) * x[d + 1]
        y = sum(x[d] + (m[d] + 1) * (P[d][4] + (P[d][5] + 256) * x[d + 1]) for d in range(len(P)))
        c = y / 2**126.6 + x[0] / 2**124
        best = max(
            best, (log2(2 * tg / (b + (b * b + 4 * c * tg) ** 0.5)), js, m, round(log2(x[0]), 1), round(log2(y), 1))
        )
    return best


S = lambda n, q, a, gq, r=17: (n, a, q, gq, n * 2.0**-r, n)
C = [
    (
        f.split('/')[-1][:-4],
        [layer(dict(x.split('=') for x in l.split()[1:])) for l in [l for l in open(f) if l.startswith('layer')][:-1]],
    )
    for f in sys.argv[1:]
] or [
    ('two layers', [S(3 * 5**8, 13, 3537, 23.3)]),
    ('three layers', [S(9 * 5**7, 16, 5870, 21.6), S(5**9, 11, 1663, 19.9)]),
    ('two levels', [S(4 * 5**9, 31, 64929, 22.4, 19)]),
]
R = []
for nm, P in C:
    b = bits(P, 1)
    R.append((b[0], bits(P, 2**-20)[0]))
    print(nm, '| j %s m %s lg x0 %s lg y %s' % b[1:], '| lg Q at 1: %.2f, at 2^-20: %.2f' % R[-1], flush=True)
print('lg Q at 1: %.2f to %.2f, at 2^-20: %.2f to %.2f' % tuple(f(x) for x in zip(*R) for f in (min, max)))
