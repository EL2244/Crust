# log T at which the bound of the ledger theorem reaches s0, with Q = T. The IOP error formulas, kappa and the time-T
# terms are assumptions (Section 7, Appendix C).
# Readings of collision resistance: L = level, C = success bound with one replay, M = multi-collisions.
# ext = round whose challenge the extractor rewinds to: 1 (the first) or 4 (the last).
from math import comb, log2, lgamma, log, sqrt
from functools import lru_cache

lC = lambda n, k: log2(comb(n, k))


@lru_cache(None)
def W(s, K, rd, loss=0.5):
    "log2 work factor. L: level 2^(s/2) (2^255.5 at 512 bits). M: success bound n^2/2^512 + n^(K+1)/((K+1)! 2^(sK)), capped at 2^(s-1)"
    if rd == 'L':
        return min(s / 2, 255.5) - loss
    k = K + 1
    l0 = None if s >= 512 else lgamma(k + 1) / log(2) / k + s * K / k
    m = 256 if l0 is None else min(256, l0)
    G = 400
    z = (
        sum(
            max(0, 1 - ((i + 1) / G * 2 ** (m - 256)) ** 2 - (0 if l0 is None else ((i + 1) / G * 2 ** (m - l0)) ** k))
            for i in range(G)
        )
        / G
    )
    return min(m + log2(z), s - 1)


def cell(t):
    w, rho, m1, n, k = 576, 94, 252, 65536, 512
    r = rho - 1
    a = max(k + 3 * r, 768 + r)
    tl = t.bit_length() - 1
    nd = 2 * t - (2 << tl)
    return dict(
        e=[
            rho * (log2(w) - 64) + lC(n, k + 2 * r + 1) - lC(a - rho, k + r),
            log2(max(16 * r + m1 + 33, 2 * m1 + 18 + 256 + 2 * r + 2)) - 128,
            log2(66 * r + 514) - 128,
            t * log2((a - 1) / t) - (t * (16 - tl) - nd),
        ],
        l=n,
        t=t,
        a=a,
        d=k + 2 * r,
    )


def key(t, d, rho):
    w, m1 = 92, 24
    m = (max(160, 4 * t, 131 + t) + 7) // 8 * 8
    n = t << d
    r = rho - 1
    a = max(m + 3 * r, m + 128 + r)
    return dict(
        e=[
            rho * (log2(w) - 64) + lC(n, m + 2 * r + 1) - lC(a - rho, m + r),
            log2(max(16 * r + m1 + 11, 2 * m1 + 2 + m + 2 * r + 1)) - 128,
            log2(66 * r + 2 * m + 2) - 128,
            t * log2((a - 1) / n),
        ],
        l=n,
        t=t,
        a=a,
        d=m + 2 * r,
    )


def last(I):
    "a* and omega of the last-challenge extractor"
    return I['a'], 1 + I['a'] / ((I['a'] - I['d']) // 2 + 1)


def kappa(T, short, rd):
    "the knowledge error of the long aggregate; end-to-end-theorem/margins.py puts in that of the short one"
    return T * 2.0**-128 + 4 * T * T * 2.0**-256


# Sets 100, 112 and 120 are those of Appendix C; set 124 is that of Appendix C of end-to-end-theorem.
g = [16, 16, 16, 20]
SET = {
    100: (14, g, (23, 8, 19), [0, 0, 0, 8]),
    112: (16, g, (25, 8, 20), [6, 6, 9, 10]),
    120: (17, g, (26, 8, 20), [6, 6, 8, 10]),
    124: (18, [19, 17, 17, 21], (27, 8, 20), [13] * 4),
}
DL = {
    100: ([47, 47, 47, 46], [51, 51, 51, 49]),
    112: ([53, 53, 53, 52], [55, 55, 55, 54]),
    120: ([57, 57, 57, 56], [59, 59, 59, 58]),
    124: ([59] * 4, [60] * 4),
}
DM = {
    100: ([26, 25, 25, 26], [27, 27, 27, 26]),
    112: ([29, 28, 28, 29], [30, 30, 29, 29]),
    120: ([31] * 4, [32] * 4),
    124: ([32] * 4, [34, 32, 32, 32]),
}
DC = {
    100: ([42, 42, 42, 41], [41, 41, 41, 39]),
    112: ([46] * 4, [44] * 4),
    120: ([49] * 4, [47] * 4),
    124: ([50, 51, 51, 50], [48] * 4),
}


def tot(x, S, D, rd, ext=1, types='ck', w=512, f=1.0, loss=0.5, R=2, short=None, cap=38):
    "R = approvals tied to one spend (0 = static keys); types c = spend only (supply); short = a slow reader, as in Lemma 10 of ledger-theorem-extractor.md"
    T = 2.0**x
    t, bc, kp, bk = S
    P = [(cell(t), bc, D[0])] + [(key(*kp), bk, D[1])] * ('k' in types)
    R = R * ('k' in types)
    u = 2 if short else 1
    p = 2.0 ** -W(512, 1, rd, loss)
    pw = 2.0 ** -W(w, 1, rd, loss)
    m = 0
    v = 0
    y = 0
    for n, (I, b, s) in enumerate(P):
        M, om = last(I)
        for i in range(4):
            c = 0
            if ext == 1 and i == 0:
                c = ((I['l'] + 1) * (1 + R) if n == 0 else I['l'] + 3) * pw
            if ext == 4 and i == 0:
                c = om * I['l'] * p
            if ext == 4 and i == 3:
                c = om * M * p + (M + 1) * pw
            z = min(
                (
                    K
                    * 2.0 ** -b[i]
                    * T
                    * (2.0 ** I['e'][i] + f * T * ((rd != 'C') * 2.0 ** -W(8 * s[i], K, rd, loss) + c)),
                    K,
                )
                for K in (range(1, 16) if rd == 'M' else (1,))
            )
            m = max(m, z[0])
            v += (rd != 'C') * u * T * 2.0 ** -W(8 * s[i], z[1], rd, loss)
            y += 2.0 ** ((cap, 13)[n] - b[i] + 300) * (2.0 ** -(8 * s[i] + 1) + 2.0**-513)
    cr = (
        (lambda s: u * T * 2.0 ** -W(s, 1, rd, loss))
        if rd == 'L'
        else (lambda s: u * u * T * T * (2.0 ** -(s + 1) + 2.0**-512))
    )
    v += (
        m
        + 30 * u * T * pw
        + kappa(T, short, rd)
        + 2.25 * T * T * 2.0**-256
        + cr(256)
        + sum(cr(8 * s[0]) + cr(8 * s[3]) for _, _, s in P)
    )
    if rd == 'C':
        v += sqrt(T * (2 * u * T) ** 2 * 2.0**-300 * y)  # one replay, n = 2^cap spends, 2^13 approvals
    if 'k' in types:
        v += T * T * (2.0 ** -(8 * D[1][0] + 2) + u * 2.0**-256)
    return v


def lam(*a, s0=0.5, **k):
    lo, hi = 30, 135
    for _ in range(22):
        m = (lo + hi) / 2
        if tot(m, *a, **k) > s0:
            hi = m
        else:
            lo = m
    return int(lo * 100) / 100


def fit(x, rd):
    v = [min(64, z + 2) for z in sum(dict(L=DL, M=DM, C=DC)[rd][x], [])]
    F = lambda v: lam(SET[x], (v[:4], v[4:]), rd)
    if F(v) < x:
        return None
    while 1:
        c = [(F(v[:i] + [v[i] - 1] + v[i + 1 :]), i > 3, i) for i in range(8)]
        c = [z for z in c if z[0] >= x]
        if not c:
            return v, sum(v[:4]) + 2 * sum(v[4:]), F(v)
        v[max(c)[2]] -= 1


if __name__ == '__main__':
    for x in SET:
        I, J = cell(SET[x][0]), key(*SET[x][2])
        print(
            x,
            'eps',
            [int(-e * 100) / 100 for e in I['e'] + J['e']],
            'l',
            I['l'],
            J['l'],
            'a*,d',
            I['a'],
            I['d'],
            J['a'],
            J['d'],
            'a*,omega',
            last(I),
            last(J),
        )
    for rd, D in (('L', DL), ('C', DC), ('M', DM)):
        for x in SET:
            a = (SET[x], D[x], rd)
            print(
                rd,
                x,
                'stub',
                sum(D[x][0]) + 2 * sum(D[x][1]),
                'long',
                lam(*a),
                'static',
                lam(*a, R=0),
                'supply',
                lam(*a, types='c'),
                '2^-20',
                lam(*a, s0=2**-20),
                'bound1',
                lam(*a, s0=1),
                'W=L/2',
                lam(*a, loss=1),
                'supply, last-challenge extractor',
                lam(*a, ext=4, types='c'),
                'least digests',
                fit(x, rd),
                flush=True,
            )
    for x in SET:
        print(
            'least width, bytes, supply, L',
            x,
            [
                (ex, min([w for w in range(30, 65) if lam(SET[x], DL[x], 'L', ext=ex, types='c', w=8 * w) >= x] or [0]))
                for ex in (1, 4)
            ],
        )
    print('64 B digests', [(x, rd, lam(SET[x], ([64] * 4, [64] * 4), rd)) for x in SET for rd in 'LM'])
    print(
        '32 B ledger strings, supply',
        [(ex, lam(SET[112], DL[112], 'L', ext=ex, types='c', w=256)) for ex in (1, 4)],
        '32 B digests under L',
        lam(SET[112], ([32] * 4, [32] * 4), 'L', types='c'),
    )
    # Section 3(f) of ledger-theorem-extractor.md: a counter in the first nonce adds one more collision of an approval's
    # first digest, charged as in Short
    for rd, D in (('L', DL), ('C', DC), ('M', DM)):
        for x in (100, 112, 120):
            y = lam(SET[x], D[x], rd)
            s = 8 * D[x][1][0]
            print(
                'counter nonce',
                rd,
                x,
                'log2 of the added term %.1f'
                % (y - W(s, 1, rd) if rd == 'L' else 2 * y + log2(2.0 ** -(s + 1) + 2.0**-512)),
            )
    # lower bounds on digest length (Section 6): least sigma with 2^(b+2) n / T^2 >= 0.1 at the largest useful n
    la, b = 112, 16
    print(
        'digest floors, bits: K=1',
        2 * (2 * la - b - 2 + log2(0.1)),
        'asked by the ledger theorem',
        2 * (2 * la - b + 1.5),
        'K=15',
        (2 * la - b - 2 + log2(0.1) - lgamma(17) / log(2) / 16) * 16 / 15,
        'any K at 15',
        2 * la - b - 2 + log2(0.1) - log2(15),
    )
    print(
        'birthday product at n=2^(s/2)',
        [
            (s, round(1 - 2.718281828 ** sum(log(1 - j / (2**s - 1)) for j in range(2 ** (s // 2))), 4))
            for s in (8, 12, 16, 24, 32)
        ],
    )
