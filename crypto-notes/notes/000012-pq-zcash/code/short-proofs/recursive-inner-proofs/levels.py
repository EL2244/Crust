# Exact count of round errors: opening levels of the history proofs H and Sv by interpolation with multiplicities,
# rounds of Pi, calls and tags, and the leaves V and S
from fractions import Fraction as Fr
from math import comb, log2, floor

lg = (
    lambda x: floor(
        1000
        * (
            log2(x.denominator >> max(0, x.denominator.bit_length() - 900))
            + max(0, x.denominator.bit_length() - 900)
            - log2(x.numerator >> max(0, x.numerator.bit_length() - 900))
            - max(0, x.numerator.bit_length() - 900)
        )
    )
    / 1000
)
WIDE = 0
q = 2**192
J = lambda n, k, a: n * (a - k + 1) // (a * a - n * (k - 1))


def fold_count(n, k, a):  # least N0 + d1 c over multiplicity w and degrees d1, d2
    d0 = k - 1
    best = None
    for w in range(1, 60) if not WIDE else list(range(1, 60)) + list(range(60, 400, 6)):
        for d1 in range(1 if not WIDE else max(1, int(w * (n / d0) ** 0.5) - 3), (w * a - 1) // d0 + 1):
            s = sum(w * a - d0 * i for i in (0, d1)) * (d1 + 1) // 2 - n * w * (w + 1) // 2
            if s <= 0:
                continue
            t = w * a * d1 * (d1 + 1) // 2 - d0 * d1 * (d1 + 1) * (2 * d1 + 1) // 6 - n * (w**3 - w) // 6
            d2 = max(d1, w - 1, t // s)
            N = 2 * d1 * d2 + d1 * (1 + 4 * d0 * d2) * (n - d0) // (a - d0) + d1 * (1 + n - a)
            if best is None or N < best[0]:
                best = N, w, d1, d2
    N, w, d1, d2 = best
    assert sum((w * a - d0 * i) * (d2 + 1 - i) for i in range(d1 + 1)) > n * sum(
        (w - i) * (d2 + 1 - i) for i in range(w)
    )
    return best


def hist(nm, X, nb, gr, LV):
    a = []
    Lp = 1
    for k, t, d, g in LV[::-1]:
        n = t << d
        lo, hi = k, n
        while lo < hi:
            m = (lo + hi + 1) // 2
            if (Fr(m - 1, n) ** t + Fr(Lp * (t + 1), q)) * Fr(2 ** (X % 1)) * 2 ** int(X) <= 2**g:
                lo = m
            else:
                hi = m - 1
        a.insert(0, lo)
        Lp = J(n, k, a[0])
    L = [J(t << d, k, x) for x, (k, t, d, g) in zip(a, LV)] + [1]
    e = {'first': Fr(3 * L[0] << nb, q), 'deg6': Fr(6 * L[0], q), 'ring': Fr(L[0] << 31, q << gr), 'tail': Fr(2, q)}
    o = []
    for i, (k, t, d, g) in enumerate(LV):
        n = t << d
        c = fold_count(n, k, a[i])
        e['fold%d' % i] = Fr(c[0] + 2 * L[i], q << gr)
        e['pts%d' % i] = (Fr(a[i] - 1, n) ** t + Fr(L[i + 1] * (t + 1), q)) / 2**g
        if i < 2:
            e['zeta%d' % i] = Fr(comb(L[i + 1], 2) * (k - 1), q)
        o.append((n, k, a[i], L[i], c, round(a[i] / (n * k) ** 0.5, 4)))
    if nm:
        print(
            nm, o, {x: lg(y) for x, y in e.items()}, 'all <= 2^-%s:' % X, all(y * 2 ** int(X) <= 1 for y in e.values())
        )
    return min(map(lg, e.values()))


H = ((106496, 56, 16, 19), (8192, 36, 16, 16), (512, 25, 16, 17))
S = ((30720, 45, 15, 20), (2048, 32, 14, 16), (128, 24, 13, 18))
print('H, least bits at targets 160.01, 160.02:', hist(0, 160.01, 22, 8, H), hist(0, 160.02, 22, 8, H))
hist('H', 160, 22, 8, H)
hist('Sv', 140, 21, 0, S)
hist('Sv tuned', 143, 21, 0, S)
print('Sv at 143.5:', hist(0, 143.5, 21, 0, S))
print(
    'H unground ring and folds, least bits at targets 154, 155, 156:', [hist(0, x, 22, 0, H) for x in (154, 155, 156)]
)
for nm, LV, o, p, gr, W in (('H', H, 14, 8, 8, (64, 39, 48)), ('Sv', S, 12, 9, 0, (64, 45, 48))):
    c = lambda w: -(-w // 8)
    m = o - 5
    rt = [4 * t << (d % 3 > 0) for _, t, d, _ in LV]
    pi = 1 + o + p + 6 + 1 + 12 * (o + 4 + 9) + 15 + 1 + 7
    st = (
        7
        + c(rt[0])
        + o
        + p
        + 7
        + 12 * (o + 4 + 14 + 3 + 2)
        + 15
        + c(96 + (gr > 0))
        + 7
        + sum(c(r) + 5 for r in rt[1:])
        + c((3 << m) + 1)
        + m
    )
    sq = sum(-(-t // 32) for _, t, _, _ in LV)
    co = [(w + 3) // 8 for w in W]
    nd = [2 * (d // 3) + (d % 3 == 2) for _, _, d, _ in LV]
    tags = (
        st
        + sq
        + sum(
            (t << d) * x + t * (sum(4 << h for h in range(d - 3, -1, -3)) + 2 * (d % 3 == 2))
            for (_, t, d, _), x in zip(LV, co)
        )
    )
    print(
        nm,
        'rounds of Pi',
        pi,
        'all',
        pi + 2 * 6 + 1 + m,
        'steps',
        st,
        'first coin at step',
        6 + c(rt[0]),
        'squeezes',
        sq,
        'calls',
        st + sq + sum(t * (x + y) for (_, t, _, _), x, y in zip(LV, co, nd)),
        'blocks',
        co,
        'nodes',
        nd,
        'lg tags',
        round(log2(tags), 2),
        'mean grinding',
        sum(2**g for *_, g in LV) + 16 * 2**gr * (gr > 0),
    )
for nm, w, k, r, n1, t, g in (('V', 644, 1584, 208, 2225, 26, 17), ('S', 596, 1712, 218, 2441, 27, 15)):
    n = t << 11
    assert n1 >= k + 3 * r and n1 >= k + 127 + r
    print(
        nm,
        n,
        'seeds',
        lg(Fr(w, 2**64) ** (r + 1) * Fr(comb(n, k + 2 * r + 1), comb(n1 - r - 1, k + r))),
        'zeta',
        k // 16 + r - 1,
        lg(Fr(k // 16 + r - 1, 2 ** (128 + 17))),
        'points',
        lg((Fr(n1 - 1, n) ** t + Fr(t, 2**128)) / 2**g),
        'slack',
        n1 - k - 3 * r,
        'johnson',
        round((n * k) ** 0.5),
    )
# Sv with larger multiplicities and a narrower search for d1
WIDE = 1
print('Sv, least bits at targets', [(x, hist(0, x, 21, 0, S)) for x in (143.8, 143.87, 143.9)])


# the same rounds with the closed bound of 2026/2056 for the bad coins of a fold, (8/3)(m+1/2)^3 n^2/(k-1), one count
# for all rows (2026/891), best a
def fold_count(n, k, a):
    m = 3
    while (2 * m * a) ** 2 < (2 * m + 1) ** 2 * n * (k - 1):
        m += 1
    return (2 * m + 1) ** 3 * n * n // (3 * (k - 1)) + 1, m


print(
    'closed form, best least bits: H',
    max(hist(0, x / 20, 22, 8, H) for x in range(3160, 3201)),
    'Sv',
    max(hist(0, x / 20, 21, 0, S) for x in range(2800, 2878)),
)
print(
    'plain interpolation, lg products in K:',
    [
        round(log2(sum(4 * (t << d) * k + 6 * (t << d) * w + 2 * (w + 2) * k * k for (k, t, d, _), w in zip(LV, W))), 2)
        for LV, W in ((H, (64, 39, 48)), (S, (64, 45, 48)))
    ],
    'columns',
    -(-(640793 - 106495) // 256),
    -(-(232229 - 30719) // 64),
    'worked cell',
    19 - 56 * log2(640792 / 3670016),
)
