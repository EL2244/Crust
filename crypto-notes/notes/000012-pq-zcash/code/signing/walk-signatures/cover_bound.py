"""Walk signatures: exact rational cover bound, node and work counts, brute-force check of the cover bound on small cases."""

from fractions import Fraction as Fr
from math import log2, ceil
from itertools import product


def P(r, a, w, l):
    return min(Fr(1), r * Fr(1, a**w) * (Fr(1, a) + (1 - Fr(1, a)) * (r - 1) * Fr(1, a**w)) ** (l - w))


def lg(x):
    return (x.numerator.bit_length() - x.denominator.bit_length()) + log2(
        Fr(x.numerator << x.denominator.bit_length(), x.denominator << x.numerator.bit_length())
    )


def pbar(q, a, h, w, L, g):
    M = a**h
    l = L - 1 - h
    if M == 1:
        return P(q, a, w, l) / 2**g
    s = Fr(0)
    mass = (M - 1) ** q
    t = mass
    for r in range(1, q + 1):
        t = t * (q - r + 1) // (r * (M - 1))
        p = P(r, a, w, l)
        if p == 1:
            return (s + M**q - mass) / M**q / 2**g
        s += t * p
        mass += t
    return s / M**q / 2**g


def nodes(a, h, w, L):
    I = sum(a ** min(j, w) for j in range(L - h))
    return I, a**h * I + (a**h - 1) // (a - 1)


def work(h, w, L):
    c = sum(4 ** min(j, w) + ceil(4 ** min(j, w) / 3) for j in range(L - h))
    return c, 4**h * c + (4**h - 1) // 3 + 1


def minL(q, a, h, w, g, lam):
    L = h + w + 1
    while -lg(pbar(q, a, h, w, L, g)) < lam:
        L += 1
    return L


print('(a, h, w, L, g), nodes (one walk graph, all), log2 of all, work (the same, for a = 4), [(log2 q, bits)]')
for a, h, w, L, g, qs in [
    (4, 4, 4, 96, 12, range(10, 16)),
    (4, 2, 4, 96, 12, (8, 10, 11)),
    (4, 6, 4, 96, 12, (16,)),
    (3, 6, 5, 184, 0, (12, 13)),
    (3, 5, 6, 192, 0, (12, 13)),
]:
    print(
        (a, h, w, L, g),
        nodes(a, h, w, L),
        'lgN %.2f' % log2(nodes(a, h, w, L)[1]),
        work(h, w, L) if a == 4 else '',
        [(e, round(-lg(pbar(2**e, a, h, w, L, g)), 2)) for e in qs],
        flush=True,
    )
print('(0,1,0) L=96', [(r, round(-lg(P(r, 4, 1, 95)), 1)) for r in (1, 2, 4, 6, 8)])
print('(0,1,0) L=96 exact', [(r, round(-95 * log2(1 - 0.75**r), 1)) for r in (1, 2, 4, 6, 8)])
for h in (4, 5, 6):
    for g in (0, 12):
        L = minL(4096, 4, h, 4, g, 128)
        print('minL h', h, 'g', g, L, 'lgN %.2f' % log2(nodes(4, h, 4, L)[1]), flush=True)
for e in (12, 13):
    pb = pbar(2**e, 4, 4, 4, 96, 12)
    print('union bound over keys, lg q', e, [(u, round(-lg(2**u * pb), 2)) for u in (0, 20, 30, 31)])


def exact(a, w, l, r):
    S = list(product(range(a), repeat=l))
    m = [sum(1 << j for j in range(l + 1) if not any(s[max(0, j - w) : j])) for s in S]
    d = {0: 1}
    for _ in range(r):
        n = {}
        for k, v in d.items():
            for x in m:
                n[k | x] = n.get(k | x, 0) + v
        d = n
    return Fr(d.get(2 ** (l + 1) - 1, 0), len(S) ** r)


bad = c = 0
for a, l in ((2, 8), (3, 6), (4, 5)):
    for ll in range(1, l + 1):
        for w in range(1, ll + 1):
            for r in range(1, 7):
                c += 1
                bad += exact(a, w, ll, r) > P(r, a, w, ll)
print('exact configurations', c, 'violations', bad)
