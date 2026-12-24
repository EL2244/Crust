# table shapes and wire bytes of the box (n = 2048, lg q = 53, 31-bit masks) as a function of counts and pass size
from math import sqrt, ceil, log2, exp, log, lgamma
from functools import lru_cache

# blocks a mask, packing key, a ring key, upload half-bits
n = 2048
P = dict(k=8, K1=5 * 2048 * 38 // 8, KR=19456, U=37)
SL = {24: 32, 56: 64, 120: 128, 240: 256, 496: 512, 1000: 1024}  # sparse code: pass size -> slots, 8 bands
keys = lambda k: P['K1'] + P['KR'] * (2 * k - 1)


@lru_cache(None)
# a Poisson count of mean mu exceeds this with chance 2^-lam (above mean 200: about 2^-30, whatever lam)
def tail(mu, lam=30):
    if mu > 200:
        return ceil(mu + 6.1 * sqrt(mu) + 7)
    k = int(mu)
    t = lambda k: sum(
        exp(-mu + j * log(max(mu, 1e-300)) - lgamma(j + 1)) for j in range(k + 1, k + 60 + int(4 * sqrt(mu)))
    )
    while t(k) > 2**-lam:
        k += max(1, int(sqrt(mu) / 8))
    return k


# R rows of L bytes, Q a pass; sparse code: L holds whole groups of k blocks (g: a coarser grain)
def cost(R, L, Q, clear=0, k=None, big=0, g=0, **a):
    k = k or P['k']
    g = max(g, 64, k * 2048 // SL[Q]) if Q in SL else 1
    L = -(-L // g) * g
    if Q in SL:
        B, L, rs = SL[Q], -(-L // 64) * 64, max(256, 1 << (R - 1).bit_length()) * 8 / SL[Q]
    else:
        l = max(2048, 1 << (-(-R // 16) - 1).bit_length())
        B, L, rs = Q, -(-L // l) * l, R
    u = ceil(max(P['U'], 37 + big) + log2(rs)) / 2
    K = B * L // n
    x = dict(
        a,
        Q=Q,
        R=R,
        L=L,
        u=u,
        K=K,
        up=ceil(R * u / 8),
        mask=-(-K // k) * n * 31 // 8,
        body=B * L * 9 // 8,
        clear=ceil(clear),
    )
    x['sum'] = x['up'] + x['mask'] + x['body'] + x['clear']
    return x


S = lambda y, f='sum': sum(x.get(f, 0) for x in y)
best = lambda c: min(c, key=lambda x: x['sum'] if 'sum' in x else S(x))
whole = lambda b, **a: dict(a, sum=ceil(b), clear=ceil(b))


def rows(R, w, Q, np=1, clear=0, **a):  # R rows of w bytes, np own trees, best cap
    d = (R - 1).bit_length()
    return best(
        [
            cost(R, w + 32 * np * max(0, d - lc), Q, clear + 32 * np * (((R - 1) >> max(0, d - lc)) + 1), lc=lc, **a)
            for lc in range(3, 13)
        ]
    )


ranked = lambda N, e, Q, top=0, ov=0, **a: best(
    [
        rows(ceil(N / (s - ov)), s * e, Q, 1, top * ceil(N / s), s=s, **a)
        for s in sorted({16 * ceil(2 ** (i / 4)) for i in range(ov > 0, 44)})
    ]
)


def file_private(w, Q):  # a file of w words with a private router
    c = [[whole(30 * w, v='all')]]
    for h in range(1, 9):
        for m in (1, 2, 3, 6):
            R = (w // 3 >> 2 * h) // m + 1
            hc = h
            while (w // 3 >> 2 * hc) + 1 > 256:
                hc += 1
            if R < 2**25:
                c.append(
                    [
                        best([ranked(R, 6, Q, 3, v='Fr', big=1), whole(6 * R)]),
                        cost(
                            R,
                            96 * m * 4**h
                            + 32
                            + (96 * (hc - h) - 32 * (m - 1) if m < 3 else max(0, 192 * (hc - h) - 96)),
                            Q,
                            32 * ((w // 3 >> 2 * hc) + 1) + 164,
                            big=1,
                            v='F',
                            m=m,
                            h=h,
                        ),
                    ]
                )
    return best(c)


def words(N, Q):  # word table and its second view
    c = []
    for i in range(8, 26):
        m = N / 2**i
        s = 16 * ceil((m + 3 * sqrt(m)) / 16)
        if 8 < m < 4000:
            for lc in range(3, 13):
                x = cost(
                    2**i,
                    9 * s + 32 * max(0, i - lc),
                    Q,
                    32 * 2 ** min(i, lc) + 2**i * sqrt(m) * 4e-4 * 13,
                    g=64 * P['k'],
                    v='W',
                    s=s,
                    lc=lc,
                )
                c.append([x, cost(2**i, x['L'], 24, v='Wc')])
    return best(c)


def bodies(r, bl, per):
    return [
        best(
            [
                cost(R, L, 4, 36 * bl + 32 * 2**lc, v='Bd', lc=lc)
                for L in sorted([2**i for i in range(14, 21)] + [3 * 2**i for i in range(13, 20)])
                for lc in (4, 5, 6, 7)
                for R in [ceil(r * 75 * bl * per / (L - 32 * (log2(r * 435) + 1 + 16 - lc) - 750))]
            ]
        )
    ]


def file(w, Q):  # clear 32-bit router up to 50 tx/s, private router also tried above
    u = P['U']
    P['U'] = 38
    c = [file_private(w, Q)] if w > 7.4e7 else []
    for h in range(2, 7):
        for m in (1, 2):
            R = (w // 3 >> 2 * h) // m + 1
            hc = h
            while (w // 3 >> 2 * hc) + 1 > 256:
                hc += 1
            c.append(
                [
                    whole(R * (32.2 - log2(w) + log2(4.2 * sqrt(3 * m * 4**h))) / 8, v='router'),
                    cost(
                        R,
                        96 * m * 4**h + 32 + 96 * (hc - h) - 32 * (m - 1),
                        Q,
                        32 * ((w // 3 >> 2 * hc) + 1) + 164,
                        v='F',
                        m=m,
                        h=h,
                    ),
                ]
            )
    P['U'] = u
    return best(c)
