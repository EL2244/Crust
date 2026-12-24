"""The bounds of Theorems 3 and 7, and the cost of redrawing the challenges in Proposition 6, at the page's values."""

import os
from math import e, log2, sqrt

p, p2 = 2.0**-256, 2.0**-448
m, u = 2.0**31, 2.0**10  # attempts, secrets


def eps_h(Q0, Q, c):
    return 9 * sqrt(2 * m * Q0 * p2) + 2 * Q * sqrt(m * p2) + c * m * p2


def part_a(Q0, Q, c):
    return 2 * eps_h(Q0, Q, c)


def part_b(Q0, Q, c):
    return 2 * eps_h(Q0, Q, c) + 4 * sqrt(2 * m * Q0 * p)


def collision(Q0):
    """Theorem 5.29 of Chung, Fehr, Huang and Liao (ePrint 2020/1305), leading term."""
    return 40 * e * e * Q0**3 * p


def part_d(T, col):
    """Part (b) with the growth of part (d), at Q0 = Q = c = T."""
    return part_b(T, T, T) + 2 * (eps_h(T, T, T) + 2 * T * sqrt(u * p) + T * u * p + col)


def reaches_one(f):
    lo, hi = 0.0, 250.0
    while hi - lo > 1e-6:
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if f(2**mid) < 1 else (lo, mid)
    return lo


def show(name, x):
    print('%-58s 2^%.3f' % (name, log2(x)))


T = 2.0**128
show('(a), Q0 = Q = c = 2^128', part_a(T, T, T))
print('(a) reaches 1 at 2^%.3f' % reaches_one(lambda x: part_a(x, x, x)))
show('(b), Q0 = 2^64, Q = c = 2^128', part_b(2.0**64, T, T))
show('(b), Q0 = Q = c = 2^128', part_b(T, T, T))
show('(b), Q0 = 2^129, Q = c = 2^128', part_b(2 * T, T, T))
T = 2.0**64
show('(d), 2^64 queries and calls, no repeats', part_d(T, 0))
print('(d), no repeats, reaches 1 at 2^%.3f' % reaches_one(lambda x: part_d(x, 0)))
show('(d), 2^64 queries and calls, with collisions of G', part_d(T, collision(T)))
print('(d), with collisions, reaches 1 at 2^%.3f' % reaches_one(lambda x: part_d(x, collision(x))))
print('the collision term alone reaches 1 at 2^%.3f' % reaches_one(collision))
show('redrawing the challenges, Q0 = 2^64', eps_h(T, T, T) + 1340 * sqrt(2 * m * T * p))
T = 2.0**128
show('redrawing the challenges, Q0 = 2^129, Q = c = 2^128', eps_h(2 * T, T, T) + 1340 * sqrt(2 * m * 2 * T * p))


def quantum(q, c, n=2.0**40, eps=2.0**-132):
    """The loss in Theorem 1 of short-proof-tower.md for the mode G, where delta_0 = nu = 0."""
    eta, v = (q + c) * p, n * p
    d1 = 4 * q * sqrt(eta) + 4.3 * sqrt((q + 1) * c * eta)
    d2 = 4 * q * sqrt(v) + 2.9 * sqrt((q + 1) * c * v)
    gamma = 1 + 2 * (d1 + sqrt(eta)) + 4 * d2 + 4 * sqrt(v)
    return 2 * d2 + d1 + gamma * (2 * q + sqrt(c)) * sqrt(eps)


for c in 80, 100:
    print(
        'Theorem 3, quantum bound beside 2^%d calls reaches 1 at 2^%.4f'
        % (c, reaches_one(lambda q: quantum(q, 2.0**c)))
    )
print('Theorem 3, classical bound reaches 1 at 2^%.3f' % reaches_one(lambda c: c * 2.0**-132 + c * c * 2.0**-257))

# Theorem 3: the quantum bound is on a square root, so an excluded event has probability at most its square.
c = 2.0**80
for q in 64, 60:
    show('Theorem 3, excluded event, 2^%d queries beside 2^80 calls' % q, quantum(2.0**q, c) ** 2)
costs = os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'extractor_cost.out')
largest = float(open(costs).read().split()[-1])
print('decoding 2^40 lists of the largest format: 2^%.1f field products' % (40 + largest))


def index(Q):
    """The term 6 Q sqrt(eta) that the index for walks adds, by Lemma 5(b) of short-proof-tower.md."""
    return 6 * Q * sqrt(Q * p)


show('index for walks, 2^64 queries beside 2^80 calls', index(2.0**64 + c))
print('index for walks reaches 1 at 2^%.3f steps' % reaches_one(index))


def repeat(q, c):
    """A class repeats a digest: delta_1 squared, by Lemmas 3(a) and 4(b) of short-proof-tower.md."""
    eta = (q + c) * p
    return (4 * q * sqrt(eta) + 4.3 * sqrt((q + 1) * c * eta)) ** 2


print('(c), classical bound reaches 1 at 2^%.3f' % reaches_one(lambda c: c * 2.0**-132 + 2 * c * c * 2.0**-257))
show('(c), collision term, 2^64 queries beside 2^80 calls', repeat(2.0**64, c))
for e2 in 80, 100:
    print(
        '(c), quantum bound beside 2^%d calls reaches 1 at 2^%.4f'
        % (e2, reaches_one(lambda q: quantum(q, 2.0**e2) ** 2 + repeat(q, 2.0**e2)))
    )
