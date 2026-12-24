#!/usr/bin/env python3
"""Whole key files in proofs/adaptive-moulin-unaided.md, section 7: the added terms, and a toy run of the choice of survivors against C9.

Run: python3 adaptive-moulin-unaided-whole.py
The toys have one dealt value and one test over a small prime. Four controls must fail. The exit code is 1 if a check fails or a control passes.
"""
import itertools
import random
from math import comb, log2, pi, sqrt

wrong = []


def mark(holds, wanted=True):
    wrong.append(holds != wanted)
    return 'PASS' if holds else 'FAIL'


P = 16476570255361
lp = log2(P)
add = lambda *e: log2(sum(2.0 ** x for x in e))
w = [1, 6]
while len(w) < 13: w.append(7 * w[-1] - w[-2])
width = 13.2 * sqrt(sum(a * a for a in w))
near = log2((2 * 128 * 4 * 1280 + 1) / (sqrt(2 * pi) * width))
c11_of = lambda near: 21 * (log2(1 + 2 ** near) - 8)
c11 = c11_of(near)
print('P^-6 = 2^%.2f; early reads 2^-505 Q_h and 2^%.1f Q_h' % (-6 * lp, -12 * lp))
print('a wide blind of width 2^%.2f lies within 655360 of a given point with chance 2^%.2f; 21 rows give 2^%.4f' % (log2(width), near, c11), mark(near < -17.8 and c11 < -167.9))
print('control, a blind that the adversary knows: 21 rows give 2^%.0f' % c11_of(0), mark(c11_of(0) < -167.9, False))
print('T, N, g, log2 of: sets, C9, C11; C9 with three values, the same over 2^22 runs, runs to one success, steps with one table')
for T, N in [(3, 5), (7, 10), (17, 25), (67, 100), (85, 127), (65, 128)]:
    g = min(N - T, T - 1)
    k = log2(comb(N, g))
    A = min(k, 1.5 * lp)
    print('%d %d %d %.1f %.1f %.1f; %.1f %.1f %.1f %.1f' % (T, N, g, k, k - 6 * lp, k - 167.9, k - 3 * lp, min(0, k - 3 * lp + 22), 3 * lp - k, add(A, 3 * lp - A)))

p, T, N = 10007, 7, 10
inv = lambda a: pow(a % p, p - 2, p)


def lag(xs, at):
    out = []
    for x in xs:
        c = 1
        for y in xs:
            if y != x: c = c * (at - y) * inv(x - y) % p
        out.append(c)
    return out


rng = random.Random(5)
poly = lambda c0: [c0] + [rng.randrange(p) for _ in range(T - 1)]
ev = lambda c, x: sum(a * pow(x, i, p) for i, a in enumerate(c)) % p
R, bl = rng.randrange(p), rng.randrange(p)
f, fb = poly(R), poly(bl)
pts = range(1, N + 1)
got = {j: ((ev(f, j) + rng.randrange(1, p)) % p, (ev(fb, j) + rng.randrange(1, p)) % p) for j in pts}     # the coordinator adds errors to all strings


def fits(values):                       # check C9: the points at 0, 1, ..., N lie on a polynomial of degree below T
    base = list(range(T))
    return all(sum(values[x] * c for x, c in zip(base, lag(base, y))) % p == values[y] for y in range(T, N + 1))


def run(cv, survivors, late=False):     # all list; once the weight is known the coordinator replaces the lists of the others
    values = {0: (bl + cv * R) % p, **{j: (got[j][1] + cv * got[j][0]) % p for j in pts}}
    base = [0] + list(survivors)[:T - 1]
    if not late:
        for j in pts:
            if j not in survivors: values[j] = sum(values[x] * c for x, c in zip(base, lag(base, j))) % p
    false = sum(got[j][0] * c for j, c in zip(survivors, lag(list(survivors), 0))) % p != R
    return fits(values) and false


sets = list(itertools.combinations(pts, T))
good = {}
for U in sets:                          # the one weight on which U passes
    w = lag(list(U), 0)
    a = (sum(got[j][0] * c for j, c in zip(U, w)) - R) % p
    b = (sum(got[j][1] * c for j, c in zip(U, w)) - bl) % p
    if a: good.setdefault(-b * inv(a) % p, U)
wins = sum(run(cv, U) for cv, U in good.items())
print('toy, 7 of 10 over F_%d: %d sets; false shares pass on %d weights' % (p, len(sets), wins), mark(0.9 * len(sets) < wins <= len(sets)))
k = sum(run(cv, sets[0]) for cv in range(p))
print('control, the set fixed ahead: %d weights' % k, mark(k > 0.9 * len(sets), False))
k = sum(run(cv, U, late=True) for cv, U in good.items())
print('control, no list is replaced: %d weights' % k, mark(k > 0.9 * len(sets), False))

# Errors j/(j - a0) on the value and j/(j - a1) on the blind: the weight that passes on U is minus the product of (j - a0)/(j - a1) over U.
p, T, N = 2 ** 31 - 1, 13, 20
pts = range(1, N + 1)
a0, a1 = rng.randrange(N + 1, p), rng.randrange(N + 1, p)
ratio = {j: (j - a0) * inv(j - a1) % p for j in pts}


def weight(U, e, eb):
    w = lag(list(U), 0)
    return -sum(eb[j] * c for j, c in zip(U, w)) * inv(sum(e[j] * c for j, c in zip(U, w))) % p


def product(U):
    x = 1
    for j in U: x = x * ratio[j] % p
    return x


halves = [[U for k in range(11) for U in itertools.combinations(h, k)] for h in (range(1, 11), range(11, 21))]
left = {(len(U), product(U)): U for U in halves[0]}


def search(cv):                         # 2^10 entries in a table and 2^10 look-ups, for 77,520 sets
    for V in halves[1]:
        U = left.get((T - len(V), -cv * inv(product(V)) % p))
        if U is not None: return U + V


for name, e, eb in [('errors of this form', {j: j * inv(j - a0) % p for j in pts}, {j: j * inv(j - a1) % p for j in pts}),
                    ('control, random errors', {j: rng.randrange(1, p) for j in pts}, {j: rng.randrange(1, p) for j in pts})]:
    tries = [tuple(sorted(rng.sample(list(pts), T))) for _ in range(50)]
    k = sum(search(weight(U, e, eb)) == U for U in tries)
    print('toy, 13 of 20, %s: the search finds %d of 50 sets from their weights' % (name, k), mark(k == 50, 'control' not in name))
raise SystemExit(any(wrong))
