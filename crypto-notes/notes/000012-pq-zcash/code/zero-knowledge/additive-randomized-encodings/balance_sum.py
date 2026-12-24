#!/usr/bin/env python3
"""The k-party sum test: correctness, an exact check of the theorem on packing for many parties in a small case, and Proposition 11."""

import itertools
import random
import sys
import time
from collections import Counter
from fractions import Fraction
from math import comb, sqrt

R = random.Random(1)


def value(poly, x, p):
    out = 0
    for c in reversed(poly):
        out = (out * x + c) % p
    return out


def block(roots, D, p):
    """g_A, and noise on A."""
    g, U = [1], [0] * (D + 1)
    for e in roots:
        g = [(a - e * b) % p for a, b in zip(g + [0], [0] + g)]
        w = R.randrange(p)
        for j in range(D + 1):
            U[j] += w
            w = w * e % p
    return g + [0] * (D - len(roots)), [u % p for u in U]


def first(X, G, p, k, n, t, s):
    N, D = t + s + 1, k * n
    Xh, Gh, out = [X] + [R.randrange(p) for _ in range(N - 1)], [G] + [R.randrange(p) for _ in range(t)], []
    for x in range(1, N + 1):
        g, U = block([R.randrange(p) for _ in range(n)], D, p)
        c = value(Gh, x, p)
        U[D - 1] = (U[D - 1] + c) % p
        U[D] = (U[D] + value(Xh, x, p) - g[1] * c) % p
        out.append((g, U))
    return out


def other(beta, p, k, n, t, s):
    bh, out = [beta % p] + [R.randrange(p) for _ in range(s)], []
    for x in range(1, t + s + 2):
        B = [R.randrange(p) for _ in range(n - 1)]
        out.append(block(B + [(-value(bh, x, p) - sum(B)) % p], k * n, p))
    return out


def total(uploads, p):
    out = uploads[0]
    for y in uploads[1:]:
        D = len(y[0][0]) - 1
        out = [
            (
                [sum(g[i] * h[j - i] for i in range(max(0, j - top), j + 1)) % p for j in range(D + 1)],
                [(a + b) % p for a, b in zip(U, W)],
            )
            for (g, U), (h, W) in zip(out, y)
            for top in [max(i for i, c in enumerate(h) if c)]
        ]
    return out


def at_zero(points, values, p):
    out = 0
    for x, y in zip(points, values):
        for z in points:
            if z != x:
                y = y * z * pow(z - x, -1, p) % p
        out += y
    return out % p


def decode(y, p):
    return at_zero(range(1, len(y) + 1), [sum(a * b for a, b in zip(reversed(g), U)) % p for g, U in y], p)


def session(v, V, p, k, n, t, s, G=None):
    G = R.randrange(1, p) if G is None else G
    return [first(G * (v[0] - V) % p, G, p, k, n, t, s)] + [other(x, p, k, n, t, s) for x in v[1:]]


def gcd(a, b, p):
    a, b = a[:], b[:]
    while any(b):
        while not b[-1]:
            b.pop()
        c = pow(b[-1], -1, p)
        b = [u * c % p for u in b]
        while len(a) >= len(b):
            lead = a.pop()
            for j in range(len(b) - 1):
                a[len(a) - len(b) + 1 + j] = (a[len(a) - len(b) + 1 + j] - lead * b[j]) % p
        a, b = b, a
    return a


def prime_below(bits):
    p = 2**bits - 1
    while not all(pow(a, p - 1, p) == 1 for a in (2, 3, 5, 7, 11, 13)):
        p -= 2
    return p


def small_fields():
    ok = count = 0
    for p, k, n, t, s in ((5, 2, 1, 1, 1), (5, 3, 2, 0, 2), (7, 4, 3, 2, 2), (11, 5, 2, 1, 3)):
        for _ in range(500):
            v = [R.randrange(p) for _ in range(k)]
            V = R.choice([sum(v), R.randrange(p)])
            ok += (decode(total(session(v, V, p, k, n, t, s), p), p) == 0) == ((sum(v) - V) % p == 0)
            count += 1
    print('small fields, collisions in most blocks: correct', ok, 'of', count)


def merge(p, a, b, N, s):
    """Two parties other than the first, with a and b roots in each of N blocks: the largest exact distance from the merged law, and the bound."""

    def law(size, w):
        return Counter(tuple(sorted(c + ((w - sum(c)) % p,))) for c in itertools.product(range(p), repeat=size - 1))

    la, lb, lab = ({w: law(size, w) for w in range(p)} for size in (a, b, a + b))
    union = {}
    for u, w in itertools.product(range(p), repeat=2):
        union[u, w] = Counter()
        for (A, x), (B, y) in itertools.product(la[u].items(), lb[w].items()):
            union[u, w][tuple(sorted(A + B))] += x * y
    share = lambda beta, r: [value([beta, *r], x, p) for x in range(1, N + 1)]
    worst = 0
    for alpha, beta in itertools.product(range(2), range(p)):
        real, ideal = Counter(), Counter()
        for r, r2 in itertools.product(itertools.product(range(p), repeat=s), repeat=2):
            u, w = share(alpha, r), share(beta, r2)
            for laws, out, scale in (
                ([union[x, y] for x, y in zip(u, w)], real, p**N),
                ([lab[(x + y) % p] for x, y in zip(u, w)], ideal, 1),
            ):
                for parts in itertools.product(*(l.items() for l in laws)):
                    weight = scale
                    for _, c in parts:
                        weight *= c
                    out[tuple(c for c, _ in parts)] += weight
        worst = max(
            worst, Fraction(sum(abs(real[x] - ideal[x]) for x in real.keys() | ideal.keys()), 2 * sum(real.values()))
        )
    M = Fraction(comb(a + b, b), 2 if a == b else 1)
    bound = sqrt(sum(comb(N, w) * (p - 1) ** (w - s) / M**w for w in range(s + 1, N + 1))) / 2
    print(f'one merge, p {p}, sizes {a} and {b}, N {N}, s {s}: distance {float(worst):.4f}, bound {bound:.4f}')


def full_size():
    for k, bits, t, s, n, runs in (
        (3, 57, 2, 5, 29, 20),
        (8, 59, 2, 9, 20, 10),
        (3, 54, 6, 11, 27, 20),
        (8, 56, 6, 10, 29, 10),
    ):
        p = prime_below(bits)
        assert p > k * 2**52
        ok = forced = replay = early = 0
        encode = rest = 0
        for it in range(runs):
            v = [R.randrange(-(2**51) + 1, 2**51) for _ in range(k)]
            V = sum(v) + it % 2
            a = time.process_time()
            ys = session(v, V, p, k, n, t, s)
            b = time.process_time()
            y = total(ys, p)
            z = decode(y, p)
            c = time.process_time()
            encode, rest = encode + b - a, rest + c - b
            ok += (z == 0) == (it % 2 == 0)
            forced += decode(total(session(v, V + 7, p, k, n, t, s, G=0)[:1] + ys[1:], p), p) == 0
            again = session(v, V, p, k, n, t, s)
            again[1] = ys[1]
            common = [gcd(g[::-1], h[::-1], p) for (g, _), (h, _) in zip(y, total(again, p))]
            good = [x for x in range(t + s + 1) if len(common[x]) == n + 1][: s + 1]
            replay += at_zero([x + 1 for x in good], [common[x][n - 1] for x in good], p) == v[1] % p
            early += at_zero(range(1, s + 2), [g[1] for g, _ in total(ys[1:], p)[: s + 1]], p) == sum(v[1:]) % p
        print(
            f'k {k}, p 2^{bits} - {2**bits - p}, t {t}, s {s}, n {n}: bytes {(t + s + 1) * (2 * k * n + 1) * bits / 8}, correct {ok}, '
            f'forced acceptance {forced}, replay {replay}, early release {early}, of {runs}',
            flush=True,
        )
        print(
            f'sum test, k {k}, kappa {bits}: encode {1e3 * encode / runs / k:.0f} ms a party, sum and decode {1e3 * rest / runs:.0f} ms',
            file=sys.stderr,
        )


if __name__ == '__main__':
    small_fields()
    for case in ((3, 2, 2, 2, 1), (3, 3, 3, 2, 1), (3, 4, 2, 2, 1), (5, 2, 2, 2, 1), (5, 1, 2, 3, 1), (5, 1, 1, 3, 2)):
        merge(*case)
    full_size()
