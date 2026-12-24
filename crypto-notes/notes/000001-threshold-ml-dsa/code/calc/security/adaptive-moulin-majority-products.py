#!/usr/bin/env python3
"""The search for the survivors in majority Moulin's first check (security/adaptive-attacks-majority.md, section 2).

Run: python3 adaptive-moulin-majority-products.py
A toy with the coin in F_{p^4} for p = 41: errors on the forwarded entries shift three coordinates of the coin by a product over the
survivors, so two tables meet in the middle. It plays one dealing (Algorithm 1, with drawn values for streams) and the search, and a
run counts if the shares of the survivors put the coin on a root and leave the earlier masks clean. The check itself runs in
adaptive-moulin-majority-survivors.py. The control takes random errors and must fail. The last block counts steps at real sizes,
and takes the products of distinct sets as uniform.
"""
import itertools
import random
from math import comb, exp, log2
p, f, A0 = 41, 8, 2          # A0 earlier masks of the dealing stay clean; the coin takes outputs A0..A0+3
n, width = 2 * f + 1, f + 1
rng = random.Random(3)
inv = lambda a: pow(a % p, p - 2, p)
def irreducible(d):
    while True:
        c = [rng.randrange(p) for _ in range(d)]
        # x^d = c; test by order of x: x^(p^d) = x and no smaller field
        def mul(u, v):
            w = [0] * (2 * d - 1)
            for i, a in enumerate(u):
                for j, b in enumerate(v): w[i + j] = (w[i + j] + a * b) % p
            for k in range(2 * d - 2, d - 1, -1):
                t = w[k]
                for i in range(d): w[k - d + i] = (w[k - d + i] + t * c[i]) % p
            return tuple(w[:d])
        def pw(u, e):
            r = tuple([1] + [0] * (d - 1))
            while e:
                if e & 1: r = mul(r, u)
                u = mul(u, u); e >>= 1
            return r
        one = tuple([1] + [0] * (d - 1))
        order = p ** d - 1
        primes = [r for r in range(2, 4000) if order % r == 0 and all(r % s for s in range(2, r))]
        x = tuple([0, 1] + [0] * (d - 2))
        rest = order
        for r in primes:
            while rest % r == 0: rest //= r
        if rest > 1: primes.append(rest)
        if pw(x, order) == one and all(pw(x, order // r) != one for r in primes): return mul, pw, x, one
m3, p3, x3, one3 = irreducible(3)
m4, p4, x4, one4 = irreducible(4)
M = 58
zeta = p4(x4, (p ** 4 - 1) // M)
roots, r = [], one4
for _ in range(M): roots.append(r); r = m4(r, zeta)
by4 = {}
for z in roots: by4.setdefault(z[3], []).append(z)
parties = list(range(1, n + 1))
def lag(xs, at):
    out = []
    for x in xs:
        c = 1
        for y in xs:
            if y != x: c = c * (at - y) * inv(x - y) % p
        out.append(c)
    return out
i3 = lambda u: p3(u, p ** 3 - 2)
a = p3(x3, rng.randrange(5, p ** 3 - 1))
E = {j: m3((j, 0, 0), i3(((j - a[0]) % p, -a[1] % p, -a[2] % p))) for j in parties}      # j / (j - a)
SEEDED = {i: [parties[(k + 1 + t) % n] for t in range(width)] for k, i in enumerate(parties)}
FWD = {j: [i for i in parties if j not in SEEDED[i] and i != j] for j in parties}
assert all(len(v) == f - 1 for v in FWD.values())
def solve(rows, rhs):
    m = [list(r) + [b] for r, b in zip(rows, rhs)]; k = len(rows)
    for c in range(k):
        piv = next(r for r in range(c, k) if m[r][c] % p); m[c], m[piv] = m[piv], m[c]
        t = inv(m[c][c]); m[c] = [v * t % p for v in m[c]]
        for r in range(k):
            if r != c and m[r][c]: t = m[r][c]; m[r] = [(v - t * w) % p for v, w in zip(m[r], m[c])]
    return [row[-1] for row in m]
def errors(target):
    out = {}
    for j in parties:
        use = FWD[j][:A0 + 4]
        out[j] = dict(zip(use, solve([[pow(i, h, p) for i in use] for h in range(A0 + 4)], [0] * A0 + list(target[j]) + [0])))
    return out
def prod(U):
    x = one3
    for j in U: x = m3(x, E[j])
    return x
left = {}
for k in range(9):
    for U in itertools.combinations(parties[:8], k): left.setdefault((k, prod(U)), U)
right = [(V, i3(prod(V))) for k in range(1, 10) for V in itertools.combinations(parties[8:], k)]
SPREAD = {i: {j: lag(SEEDED[i], j) for j in [0] + parties} for i in parties}
AT0 = lag(parties[:width], 0)
def run(target):
    err = errors(target) if target is not ERRT else ERR
    vals = {i: [rng.randrange(p) for _ in range(width)] for i in parties}
    share = {j: [sum(pow(i, h, p) * (sum(x * y for x, y in zip(SPREAD[i][j], vals[i])) + err[j].get(i, 0)) for i in parties) % p for h in range(width)] for j in parties}
    true = [sum(pow(i, h, p) * sum(x * y for x, y in zip(SPREAD[i][0], vals[i])) for i in parties) % p for h in range(width)]
    listed = {j: share[j][A0:A0 + 4] for j in parties}      # all that the search reads, beside its own errors
    g0 = [sum(c * (listed[j][k] - (*target[j], 0)[k]) for j, c in zip(parties[:width], AT0)) % p for k in range(4)]
    steps = 1
    for z in by4.get(g0[3], []):
        t = tuple((z[k] - g0[k]) % p for k in range(3))
        for V, iv in right:
            steps += 1
            U = left.get((width - len(V), m3(t, iv)))
            if U is not None:
                H = list(U + V); w = lag(H, 0)              # the judge: the coin and the earlier masks that the shares of H fix
                coin = tuple(sum(share[j][A0 + k] * c for j, c in zip(H, w)) % p for k in range(4))
                clean = all(sum(share[j][k] * c for j, c in zip(H, w)) % p == true[k] for k in range(A0))
                return int(p4(coin, M) == one4 and clean), steps
    return 0, steps
ERRT = E; ERR = errors(E)
R = 600
res = [run(E) for _ in range(R)]
C = comb(n, f)
print('p %d, f %d, sets %d, roots %d, table %d, list %d' % (p, f, C, M, len(left), len(right)))
print('product errors: %d of %d runs put the coin on a root; predicted %.1f; mean steps %.0f against %d sets' % (sum(x for x, _ in res), R, R * sum(1 - exp(-C * len(by4.get(c, [])) / p ** 3) for c in range(p)) / p, sum(s for _, s in res) / R, C), 'PASS' if sum(x for x, _ in res) > R / 4 else 'FAIL')
rnd = {j: tuple(rng.randrange(p) for _ in range(3)) for j in parties}
res = [run(rnd) for _ in range(100)]
print('control, random errors with the same search: %d of 100' % sum(x for x, _ in res), 'PASS' if sum(x for x, _ in res) > 25 else 'FAIL')
lp, roots = log2(16476570255361), log2(2236416)
def price(table, listed, sets):     # log2 of runs and of all steps: each run, the table once, and the list in each search
    runs, searches = 4 * lp - roots - log2(sets), 3 * lp - log2(sets)
    return runs, log2(2 ** runs + table + 2 ** searches * listed)
print('one table of at most 2^66 entries. f; log2 of sets; of runs and steps over all sets; of runs and steps with one size of subset on each side')
for f in (8, 33, 42, 63):
    n = 2 * f + 1
    whole = min((price(2 ** m, 2 ** (n - m), comb(n, f)) for m in range(1, min(n, 67))), key=lambda x: x[1])
    sizes = [(comb(m, k), comb(n - m, f + 1 - k)) for m in range(1, n) for k in range(min(m, f + 1) + 1)]
    part = [price(a, b, a * b) for a, b in sizes if b and a <= 2 ** 66]
    part = min(x for x in part if x[1] < min(y[1] for y in part) + 0.1)
    print('%d; %.1f; %.1f %.1f; %.1f %.1f' % (f, log2(comb(n, f)), *whole, *part))
