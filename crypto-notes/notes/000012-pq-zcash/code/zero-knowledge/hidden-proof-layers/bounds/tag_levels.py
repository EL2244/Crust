# tag_levels.py shape.. : tag levels (error at beta = 1/B, junk term at Q = 2^126, tries, bytes); the binomial constant
# in the bound for Get
import sys, math
from math import log2, lgamma, comb, exp, ceil

lf = lambda x: lgamma(x + 1) / math.log(2)
for m in (10, 17):
    print(
        'sup',
        m,
        max(
            p * sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(3)) * (m - 3) / (1 - p)
            for p in [i / 20000 for i in range(1, 20000)]
        ),
    )
print(
    'sup all',
    max(
        max(
            p * sum(comb(m, i) * p**i * (1 - p) ** (m - i) for i in range(3)) * (m - 3) / (1 - p)
            for p in [i / 2000 for i in range(1, 2000)]
        )
        for m in range(4, 65)
    ),
)
for f in sys.argv[1:]:
    t = open(f).read()
    kl = [x for x in t.split() if x.startswith('kl=')][0][3:]
    S = [tuple(map(int, l.split(','))) for l in kl.split('/')]
    by = 0
    for A, k, tt, j, e, N, B, lg in S:
        by += tt * (16 * A + ceil(log2(N)) / 8) + 3
        print(
            f.split('/')[-1][:-4],
            A,
            k,
            tt,
            j,
            e,
            N,
            B,
            'err',
            round(-tt * log2((k + e - 1) / B), 2),
            'J126',
            round(tt * log2(N / B) + 126 - log2(j + 1) - 2 * j + lf(e + 1 - j) - lf(e + 1), 1),
            'tries',
            round(-tt * log2(1 - exp(-N / B)), 1),
        )
    print(
        ' bytes',
        by,
        'calls 2^',
        round(log2(sum(s[5] for s in S)), 1),
        'with tries 2^',
        round(log2(sum(s[5] + (1 - exp(-s[5] / s[6])) ** -s[2] for s in S)), 1),
        'last',
        S[-1][1],
    )
