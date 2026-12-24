# Bits from the rounded parameter table alone (L level, C success bound, M multi-collisions), their loss when steps
# other than queries replay five times slower, and the gap between the lower bound on digest length and the length that
# Theorem 2 asks for.
from math import log2
from mpmath import mp, mpf

mp.prec = 200
P = lambda e: mpf(2) ** e
S = {
    100: dict(
        S=(
            2**16,
            [16, 16, 16, 20],
            [143.64, 117.20, 115.30, 86.82],
            [47, 47, 47, 46],
            [42, 42, 42, 41],
            [26, 25, 25, 26],
        ),
        A=(5888, [0, 0, 0, 8], [122.71, 119.66, 117.43, 98.23], [51, 51, 51, 49], [41, 41, 41, 39], [27, 27, 27, 26]),
    ),
    112: dict(
        S=(
            2**16,
            [16, 16, 16, 20],
            [143.64, 117.20, 115.30, 100.02],
            [53, 53, 53, 52],
            [46, 46, 46, 46],
            [29, 28, 28, 29],
        ),
        A=(6400, [6, 6, 9, 10], [145.45, 119.59, 117.37, 109.66], [55, 55, 55, 54], [44, 44, 44, 44], [30, 30, 29, 29]),
    ),
    120: dict(
        S=(
            2**16,
            [16, 16, 16, 20],
            [143.64, 117.20, 115.30, 105.76],
            [57, 57, 57, 56],
            [49, 49, 49, 49],
            [31, 31, 31, 31],
        ),
        A=(6656, [6, 6, 8, 10], [134.02, 119.59, 117.37, 115.51], [59, 59, 59, 58], [47, 47, 47, 47], [32, 32, 32, 32]),
    ),
}


def Wlevel(n):
    return min(P(mpf(n) / 2), P(255.5)) / mp.sqrt(2)


cache = {}


def Wmulti(s, K):
    if (s, K) in cache:
        return cache[(s, K)]
    a = P(-512)
    c = P(-s * K) / mp.factorial(K + 1)
    lo, hi = mpf(0), mpf(300)
    for _ in range(200):
        m = (lo + hi) / 2
        n = P(m)
        if a * n * n + c * n ** (K + 1) > 1:
            hi = m
        else:
            lo = m
    n = P(lo)
    W = n - a * n**3 / 3 - c * n ** (K + 2) / (K + 2)
    cache[(s, K)] = W
    return W


def bound(lam, tb, mode, qt=1, c=1, detail=False, kinds='SA', cut=512):
    T = P(lam)
    Om = T * T * P(-256)
    col = {'L': 3, 'C': 4, 'M': 5}[mode]
    d = S[tb]
    sg = {t: [8 * x for x in d[t][col]] for t in 'SA'}
    tot = T * P(-128) + 4 * Om + 2.25 * Om
    if kinds == 'SA':
        tot += Om + T * T * P(-sg['A'][0] - 2) + P(-372)
    cuts = [256, sg['S'][0], sg['S'][3], sg['A'][0], sg['A'][3]] if kinds == 'SA' else []
    Tc = c * T
    if mode == 'L':
        Ws = Wlevel(cut)
        tot += sum(Tc / Wlevel(n) for n in cuts)
    else:
        Ws = P(255.4)
        tot += sum(Tc * Tc * (P(-n - 1) + P(-512)) for n in cuts)
    tot += 2 * Tc / Ws
    mx = 0
    rp = 0
    info = []
    for t in kinds:
        l, b, e = d[t][:3]
        for i in range(4):
            chi = 0
            if i == 0:
                chi = ((3 if kinds == 'SA' else 1) * (l + 1) if t == 'S' else l + 3) / Ws
            s = sg[t][i]
            if mode == 'L':
                W = Wlevel(s)
                v = T * P(-b[i]) * (P(-e[i]) + qt * (T / W + chi * T))
                tot += Tc / W
                K = 1
            elif mode == 'C':
                v = T * P(-b[i]) * (P(-e[i]) + qt * chi * T)
                K = 1
                rp += P(-b[i]) * P(38 if t == 'S' else 13) * 4 * Tc * Tc * (P(-s - 1) + P(-513))
            else:
                v, K = min((T * K * P(-b[i]) * (P(-e[i]) + qt * (T / Wmulti(s, K) + chi * T)), K) for K in range(1, 16))
                tot += Tc / Wmulti(s, K)
            info.append((t, i + 1, K, round(float(mp.log(v, 2)), 2)))
            mx = max(mx, v)
    if mode == 'C':
        tot += mp.sqrt(T * rp)
    if detail:
        return info
    return tot + mx


def bits(tb, mode, p=0.5, **k):
    lo, hi = 40, 130
    for _ in range(60):
        m = (lo + hi) / 2
        if bound(m, tb, mode, **k) > p:
            hi = m
        else:
            lo = m
    return lo


for mode, col in (('L', 3), ('C', 4), ('M', 5)):
    for tb in S:
        by = sum(S[tb]['S'][col]) + 2 * sum(S[tb]['A'][col])
        x = bits(tb, mode)
        print(
            mode,
            tb,
            'bytes',
            by,
            'bits %.3f' % x,
            'at 2^-20 %.3f' % bits(tb, mode, 2**-20),
            '| c=5, charge 2T-n %.2f' % bits(tb, mode, qt=25 / 16, c=5),
            'plain charge %.2f' % bits(tb, mode, qt=5, c=5),
            bound(x, tb, mode, detail=True),
        )
for cut in (56, 57, 32):
    print('supply alone 112, cut', cut, '%.2f' % bits(112, 'L', kinds='S', cut=8 * cut))
# generic sponge term at capacity 512, and W* from the success bound
n = P(255.5)
print(
    'sponge term at 2^255.5',
    float(2 * (1 - mp.exp(-n * n / P(513)))),
    'W* from the success bound',
    float(mp.log(P(256) * 2 / 3, 2)),
)
print('gap in bits for a level at c times 2^(sigma/2): c, margin below 1/2, lower bound, asked, gap')
for c in (1, 1.05, 1.1, 1.12, 1.15, 1.17):
    g = 0.5 - (1 - mp.exp(-c * c / 2))
    need = -4 + 2 * float(mp.log(g / c, 2))
    ask = 3 - 2 * log2(c)
    print(c, float(g), need, ask, ask - need)
