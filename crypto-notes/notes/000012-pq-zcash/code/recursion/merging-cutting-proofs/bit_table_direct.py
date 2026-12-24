# The bit table from rounded round errors at given read parameters, with no optimiser; log bytes a payment after cuts.
from math import ceil

K = 2.0**128
wf = lambda j: min(2.0 ** (j / 2), 2.0**255.5) / 2**0.5
W = wf(512)
N, H = 8190, 64
e = [167.0, 126.4, 119.7, 119.1, 116.1, 106.8]
# cbar, j, l, t, -lg eps, last b
six = [
    (2, 23, 20480, 32, e, 15),
    (2, 24, 20480, 32, e[:3] + [119.0] + e[4:], 15),
    (2, 28, 20480, 32, e[:3] + [118.8] + e[4:], 15),
    (1, 28, 65536, 21, [131.2, 126.4, 119.7, 118.8, 115.8, 102.9], 18),
]
four = [(4, 28, 65536, 29, [116.7, 126.4, 119.7, 118.8, 119.4, 124.4, 114.4, 105.1], 17)]
leaf = [
    (65536, 16, [165.41, 116.70, 115.23, 99.89], [16, 16, 16, 20], 866, 79),
    (6400, 25, [145.45, 119.59, 117.37, 109.66], [6, 6, 9, 10], 307, 54),
]
pay = leaf
own = [(20480, 32, six[1][4], [10, 18, 10, 10, 10, 15], 2026, 67)]


def error(T, B, nodes, a0, de, x, sh, use, sizes=False, leaf=pay):
    nl, vs = (3, 1480) if leaf is pay else (1, 2026)
    Wp = wf(8 * B)
    iu = {0: 0, 1: 1 / W, 2: 1 / Wp}[use]
    wh = [1 + v / (r + 1) for *_, v, r in leaf]
    ch = []
    for (l, t, ep, b, v, _), w in zip(leaf, wh):
        ch += [
            2.0 ** -b[i] * (2 ** -ep[i] + T / Wp + (i == 0) * w * l * T / W + (i == len(b) - 1) * v * T * iu)
            for i in range(len(b))
        ]
    XL = max((len(L[3]) + 1) / Wp + (L[1] + 2) * w / W for L, w in zip(leaf, wh))
    XN = max((len(n[4]) + 1) / Wp + (n[3] + 2) / W for n in nodes)
    F = max(n[0] for n in nodes)
    wb = max(wh)
    for cb, j, l, t, ep, bl in nodes:

        def slot(P, low):
            w = 1 + a0 + (1 + de) * P
            al = w / (1 + P) - 1
            n = z = 0
            for k, y, s in zip((64, 13 * j, 832 * j), x, sh):
                p = y * k / (y * k - k + 1)
                nu = ceil(0.84 * p / (s * al)) + 3
                n += y * k * nu
                z += p * nu * nu / 2 / K
            return (
                w * (2 ** -ep[1] + T / Wp)
                + (1 + P) * z
                + n * T * (1 / Wp + iu + (nl * XL + vs * iu if low else (F + P) * XN))
            )

        ps = (lambda s: (1 + a0) ** s - 1) if sizes else (lambda s: a0 * s * (1 + de) ** H)
        S = N - cb
        g = [max(slot(ps(s), 0), slot(0, 1)) for s in range(0, S + 1, S // 63)] + [slot(ps(S), 0)]
        m = [max(g[: i + 1]) for i in range(len(g))]
        best = m[:]
        for _ in range(cb - 1):
            best = [max(best[i] + m[min(len(m) - 1, u - i + 1)] for i in range(u + 1)) for u in range(len(m))]
        sw = cb * (1 + a0) + (1 + de) * ps(S)
        wb = max(wb, sw)
        b = [10, 18] + [10] * (len(ep) - 3) + [bl]
        ch += [
            2.0 ** -b[i] * (best[-1] if i == 1 else sw * (2 ** -ep[i] + T / Wp + (i == 0) * l * T / W))
            for i in range(len(ep))
        ]
    return (
        (use > 0) * (T * 2.0**-120 + T * T * (2.0**-249 + 2.0**-255))
        + 1.5 * T * T / 2.0**256
        + T / Wp
        + T * T * wb * (1 / Wp + 1 / W)
        + 2 * T * iu
        + T * max(ch)
    )


def bits(goal, *a, **k):
    lo, hi = 40, 125
    while hi - lo > 0.005:
        m = (lo + hi) / 2
        if error(2**m, *a, **k) <= goal:
            lo = m
        else:
            hi = m
    return lo


A, Bq, C, D = (
    ((8, 4, 2), (0.08, 0.12, 0.8)),
    ((8, 4, 2), (0.12, 0.16, 0.72)),
    ((16, 8, 2), (0.16, 0.2, 0.64)),
    ((16, 8, 3), (0.22, 0.24, 0.54)),
)
E, G = ((32, 16, 4), (0.28, 0.29, 0.43)), ((128, 64, 32), (0.33, 0.33, 0.34))
print(
    'one type, no seal',
    [
        '%.2f' % bits(0.5, B, six[1:2], 2**-a, 2**-d, *s, 0, leaf=own)
        for B, (a, d, s) in zip((56, 60, 62), [(9.5, 6, A), (9.5, 6, A), (9.5, 7, Bq)])
    ],
)
rows = {
    'payments, no seal': (six, 0, 0.5, [(9.5, 6, A), (9.5, 6, A), (10, 7, C)]),
    'seal': (six, 1, 0.5, [(9.5, 6, A), (9.5, 6, A), (9.5, 8, Bq)]),
    'seal, truncated': (six, 2, 0.5, [(6, 6, A), (6, 6, A), (8, 8, A)]),
    'seal, truncated, error 2^-20': (six, 2, 2.0**-20, [(6.5, 7, A), (11, 8, E), (11.5, 8, G)]),
    'seal, truncated, with four slots': (six + four, 2, 0.5, [(6, 6, A), (6, 6, A), (7.5, 8, Bq)]),
}
for r, (nd, use, goal, ps) in rows.items():
    print(r, ['%.2f' % bits(goal, B, nd, 2**-a, 2**-d, *s, use) for B, (a, d, s) in zip((56, 60, 62), ps)])
print(
    'seal, truncated, sizes only',
    ['%.2f' % bits(0.5, B, six, y / N, y / N, *s, 2, sizes=True) for B, y, s in ((56, 5, A), (60, 5, C), (62, 3.5, D))],
)
for p in (0.5, 0.1):
    print(
        'live',
        p,
        'bytes a payment %.0f'
        % (
            sum(
                4096 / 2**h * ((1 - (1 - p) ** 2**h) * 421 + 2 * ((1 - p) ** 2 ** (h - 1) - (1 - p) ** 2**h) * 51)
                for h in range(1, 13)
            )
            / (4096 * p)
        ),
    )
