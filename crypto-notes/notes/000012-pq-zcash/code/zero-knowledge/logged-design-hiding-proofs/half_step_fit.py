# half steps: L lanes of k rows with L k >= e; four age laws; share of payments that do not fit (independent / common
# ages), at the END of a step and on its mean
import numpy as np, math

rng = np.random.default_rng(7)
YR = 365.25 * 86400
E = 32768


def draw(law, n, Y):
    out = np.empty(0)
    while len(out) < n:
        a = {
            'LG': lambda: np.exp(rng.gamma(19.28, 1 / 1.61, n)),
            'LN': lambda: 600 * np.exp(rng.normal(3.0, 3.61, n)),
            'PA': lambda: 600 * (rng.random(n) ** (-1 / 0.172) - 1),
            'LU': lambda: np.exp(rng.uniform(math.log(4 * 3600), math.log(Y * YR), n)),
        }[law]()
        out = np.concatenate([out, a[a < Y * YR]])
    return out[:n]


n = 300000
rnd_ = round
round = lambda x, k=None: rnd_(float(x), k)


def over(law, e, L, k):
    Y = e * E * 75 / YR
    u = rng.random(n)
    o = lambda: np.minimum(e, np.floor(draw(law, n, Y) / (E * 75.0) + u)).astype(np.int64)
    a = o()
    two = rng.random(n) < 0.5
    return [100 * ((-(-a // k) + -(-b // k)) > L).mean() for b in (o() * two, a * two)]


for e, L, k in (
    (128, 2, 64), (256, 2, 128), (256, 4, 64), (256, 5, 64), (512, 2, 256), (512, 4, 128), (512, 5, 128),
    (1022, 2, 512), (1022, 4, 256), (1022, 8, 128),
):
    lap = math.ceil(math.log2(math.ceil(e / k)))
    g = 14 + L * k * (23 + lap) / 16
    kb = 92.5 + 0.0836 * g
    ck = 40 * math.ceil((144 + 2 * g) / 136) + 905 + 0.045 * L * k + 357
    print(
        'e',
        e,
        'lanes',
        L,
        'x',
        k,
        'height',
        19 + lap,
        'upload',
        round(kb + 31.2),
        'Check',
        round(ck),
        'rows',
        round(64 * g),
        {
            l: (
                [round(x, 2) for x in over(l, e, L, k)],
                round(np.mean([over(l, int(e * f), L, k)[0] for f in (0.55, 0.7, 0.85, 1)]), 2),
            )
            for l in ('LN', 'LG', 'PA', 'LU')
        },
        flush=True,
    )
