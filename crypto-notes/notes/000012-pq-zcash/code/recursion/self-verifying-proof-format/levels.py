# Agreement thresholds, list sizes, bits of each round (uniform challenges) and proof words of the four shapes.
# A shape is: b, rows R, hiding bit, last dimension k, then (bits folded, tree height, queries, grinding bits) per level
# / seed pairs r+1, threshold A, log2 mu.
from math import comb, log2, isqrt, floor
from fractions import Fraction as Fr

q = 2**192
SH = {
    'Pool': "12,52,1,496,6,13,48,21,5,13,16,16/102,862,4",
    'Seal': "11,52,0,496,6,14,36,21,4,14,14,20/113,895,4",
    'Big': "17,106,0,960,7,11,237,16,4,10,91,14,4,9,32,14/98,1252,5",
    'Mid': "14,106,0,640,7,12,63,17,5,11,21,16/99,935,5",
}


def lg(x):
    x = Fr(x)
    return log2(x.numerator) - log2(x.denominator)


def bits(x):
    return -lg(x)


def fold_count(n, k, a):  # least count of bad coins of a row fold over multiplicity w and degrees d1, d2
    d0 = k - 1
    best = None
    w0 = 1
    while Fr(a * a) < Fr(n * d0) * (1 + Fr(1, 2 * w0)) ** 2:
        w0 += 1
    for w in range(max(1, w0 // 2), w0 + 3):
        dm = (w * a - 1) // d0
        for d1 in range(max(1, dm * 7 // 10), dm + 1, max(1, dm // 400)):
            S0 = (d1 + 1) * w * a - d0 * d1 * (d1 + 1) // 2 - n * w * (w + 1) // 2
            if S0 <= 0:
                continue
            S1 = (
                w * a * d1 * (d1 + 1) // 2
                - d0 * d1 * (d1 + 1) * (2 * d1 + 1) // 6
                - n * (w * (w - 1) * w // 2 - (w - 1) * w * (2 * w - 1) // 6)
            )
            d2 = max(S1 // S0, d1, w - 1)
            N = 2 * d1 * d2 + Fr(d1 * (1 + 4 * d0 * d2) * (n - d0), a - d0) + d1 * (1 + n - a)
            if best is None or N < best[0]:
                best = (N, w, d1, d2)
    N, w, d1, d2 = best
    assert w * a > d0 * d1 and sum((w * a - d0 * i) * (d2 + 1 - i) for i in range(d1 + 1)) > n * sum(
        (w - i) * (d2 + 1 - i) for i in range(w)
    )
    return best, w0


J0 = {}
for nm, s in SH.items():
    s, p = s.split('/')
    a = list(map(int, s.split(',')))
    rho, A, mm = map(int, p.split(','))
    nb, R, zk, kf = a[:4]
    lv = [a[i : i + 4] for i in range(4, len(a), 4)]
    J = len(lv) - 1
    m = [nb + 8 - sum(x[0] for x in lv[: l + 1]) for l in range(J + 1)]
    Ls = {}
    for l in range(J - 1, -1, -1):
        k_, d, t, g = lv[l]
        n = t << d
        k = kf << (m[l] - m[J])
        Lp = Ls.get(l + 1, 1)
        mdeg = t + (1 if l + 1 < J else 0)
        # largest a with points >= 132 bits
        f = lambda x: Fr(1, 2**g) * (Fr(x - 1, n) ** t + Fr(Lp * mdeg, q))
        lo, hi = isqrt(n * (k - 1)) + 1, n
        while lo < hi:
            mid = (lo + hi + 1) // 2
            if f(mid) <= Fr(1, 2**132):
                lo = mid
            else:
                hi = mid - 1
        aa = lo
        L = n * (aa - k + 1) // (aa * aa - n * (k - 1))
        Ls[l] = L
        (N, w, d1, d2), w0 = fold_count(n, k, aa)
        # closed form after 2026/2056
        closed = Fr(8, 3) * n * n * (max(w0, 3) + Fr(1, 2)) ** 3 / (k - 1)
        print(
            nm,
            'level',
            l,
            'n',
            n,
            'k',
            k,
            't',
            t,
            'g',
            g,
            'a',
            aa,
            'J',
            L,
            'w,d1,d2',
            w,
            d1,
            d2,
            'fold bits %.3f' % bits((N + 2 * L) / q),
            'closed form(w=%d) %.3f' % (w0, bits((closed + 2 * L) / q)),
            'points %.4f' % bits(f(aa)),
            (
                'front: first %.2f ring %.2f'
                % (
                    bits(
                        Fr(
                            L
                            * (
                                max(2 ** (3 * (nb - 5)) + 2**13, 3 * 2 ** (nb + 2))
                                if lv[0][0] == 7
                                else 3 * 2 ** (nb + 2)
                            ),
                            q,
                        )
                    ),
                    bits(Fr(L * 2**31, q)),
                )
                if l == 0
                else 'zeta %.2f' % bits(Fr(comb(L, 2) * ((kf << (m[l - 1] - m[J])) - 1), q))
            ),
        )
    J0[nm] = Ls[0]
    k_, d, t, g = lv[J]
    n = t << d
    k = kf
    r = rho - 1
    w = 3 << k_
    mu = 1 << mm
    k2 = k + 3 * mu - 1
    e1 = Fr(w, 2**64) ** rho * Fr(comb(n, k + 2 * r + 1), comb(A - rho, k + r))
    print(
        nm,
        'last n',
        n,
        'k',
        k,
        'w',
        w,
        'r',
        r,
        'A',
        A,
        'k+3r',
        k + 3 * r,
        'mu',
        mu,
        'k2',
        k2,
        't',
        t,
        'g',
        g,
        'seeds %.3f zeta %.2f points %.3f'
        % (bits(e1), bits(Fr(k // mu + r - 1, q)), bits(Fr(1, 2**g) * (Fr(max(A, k2 + r) - 1, n) ** t + Fr(t, q)))),
    )
    mp = max(m[J], (max(k + rho - 1, k2) - 1).bit_length())
    lw = (w - 1).bit_length()
    if lv[0][0] == 7:
        fr = 6 * (nb + 5) + 21 + 3 * 765 + 9 * (nb + 4) + 21
    else:
        fr = 189 + 6 * (nb + 8) + 6 * zk + 18
    W = 4 + zk * (R + 10) + fr + 48 + 3 * zk + 192 + 6 * lv[0][0] + 6 * zk
    for l in range(J):
        W += (
            4
            + (k + rho - 1 if l + 1 == J else 3)
            + 1
            + lv[l][2] * ((R + 11 * zk if l == 0 else 3 << lv[l][0]) + 4 * lv[l][1])
            + 6 * lv[l + 1][0]
        )
    W += 6 * mm + 3 * (k // mu) + k2 + 1 + t * (w + 4 * d) + 6 * (lw + mp - mm)
    print(nm, 'm', m, 'mp', mp, 'proof words', W, 'bytes', 8 * W, 'with acc 55', 8 * (W + 165), 'acc 43', 8 * (W + 129))
print('rounds (Pool, Seal, Big, Mid): bits = -log2(list size * degree / q), rounded down')
b = {'Pool': 12, 'Seal': 11, 'Big': 17, 'Mid': 14}
NARROW = ('Pool', 'Seal')
fl = lambda x: '%.1f' % (floor(10 * x) / 10)
for nm, f in (
    ('first', lambda s: 3 * 2 ** (b[s] + 2) if s in NARROW else 2 ** (3 * (b[s] - 5)) + 2**13),
    ('skip', lambda s: 126 if s in NARROW else 765),
    ('deg2', lambda s: 2),
    ('gamma', lambda s: 7),
    ('cubic', lambda s: 3),
    ('alpha', lambda s: 8 if s in NARROW else 9),
    ('l2', lambda s: 1),
    ('ring', lambda s: 2**31),
):
    print(nm, [fl(192 - log2(J0[s] * f(s))) for s in SH])
print(
    'fold F0',
    [fl(192 - log2(3 * n - 1)) for n in (1, 2, 8, 64)],
    'F1 first round, points of 64 children barred',
    fl(192 - log2(66)),
    'tries',
    [fl(log2(x)) for x in (2**21 + 2**16, 2**21 + 2**20, 2**16 + 2**15, 2**17 + 2**16)],
)
for nm, s in SH.items():  # the last test by unique decoding, and the count of Proposition 1
    s, p = s.split('/')
    a = list(map(int, s.split(',')))
    r = int(p.split(',')[0]) - 1
    R, zk, k = a[1:4]
    lv = [a[i : i + 4] for i in range(4, len(a), 4)]
    J = len(lv) - 1
    n = [x[2] << x[1] for x in lv]
    kl = [k << sum(x[0] for x in lv[l + 1 :]) for l in range(J)]
    w = [R + 3 * zk] + [3 << x[0] for x in lv[1:]]
    T = (
        n[J] * (3 * (k + r) + w[J] * (r + 3))
        + 2 * w[J] * (k + 2 * r + 1) ** 3
        + sum(n[l] * (5 * kl[l] + 12 * w[l]) + 2 * w[l] * kl[l] ** 2 for l in range(J))
    )
    print(
        nm,
        'last test by unique decoding %.2f' % (lv[J][3] + lv[J][2] * log2(2 * n[J] / (n[J] + k + r))),
        'log2 of extractor products %.2f' % log2(T),
    )
