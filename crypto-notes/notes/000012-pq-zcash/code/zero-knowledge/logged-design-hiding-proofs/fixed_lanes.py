# lanes of fixed length K: % of payments over two lanes and % of extra bundles, on four laws of note ages, independent
# and common ages; and short epochs
import numpy as np, math

rng = np.random.default_rng(5)
YR = 365.25 * 86400


def draw(law, n, Y):
    out = np.empty(0)
    while len(out) < n:
        if law == 'LG':
            a = np.exp(rng.gamma(19.28, 1 / 1.61, n))
        if law == 'LN':
            a = 600 * np.exp(rng.normal(3.0, 3.61, n))
        if law == 'PA':
            a = 600 * (rng.random(n) ** (-1 / 0.172) - 1)
        if law == 'LU':
            a = np.exp(rng.uniform(math.log(4 * 3600), math.log(Y * YR), n))
        out = np.concatenate([out, a[a < Y * YR]])
    return out[:n]


n = 600000
for E, K in ((32768, 64), (32768, 128), (32768, 256), (8192, 128), (4096, 256)):
    for law in ('LN', 'LG', 'PA', 'LU'):
        row = []
        for Y in (10, 20, 40, 80):
            Yc = min(Y, 79.7)
            u = rng.random(n)
            o = lambda: np.floor(draw(law, n, Yc) / (E * 75.0) + u).astype(np.int64)
            a = o()
            two = rng.random(n) < 0.5
            r = []
            for b in (o() * two, a * two):
                ln = -(-a // K) + -(-b // K)
                over = ln > 2
                car = np.where(over, -(-(ln - 2) // 2), 0)
                r.append((100 * over.mean(), 100 * (car + over).mean(), 100 * (ln > 6).mean()))
            row.append('%d: over %.2f/%.2f extra %.1f/%.1f >6 %.2f' % (Y, r[0][0], r[1][0], r[0][1], r[1][1], r[0][2]))
        print('E', E, 'K', K, law, ' | '.join(row), flush=True)
print('2K years', 256 * 32768 * 75 / YR, '6K', 768 * 32768 * 75 / YR)
