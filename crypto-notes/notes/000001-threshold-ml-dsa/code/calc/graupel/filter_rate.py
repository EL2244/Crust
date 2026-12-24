#!/usr/bin/env python3
"""A proved lower bound on the chance that a challenge passes Graupel's filters.

Run: python3 code/calc/graupel/filter_rate.py
The challenge c is uniform among the polynomials with 49 coefficients in {1, -1} and 207 zeros.
It fails if (1) the sum S of (cc*)_k^2 over 0 < k < 128 exceeds 1250, (2) some |(cc*)_k| exceeds 12,
or (3) |c|^2 exceeds 392 at a root of X^256 + 1. Each chance is bounded in exact rational arithmetic:
(1) by Cantelli's inequality on the exact mean and variance of S, (2) by the exact distribution of each
(cc*)_k, (3) by exact moments of |c|^2 and a polynomial that lies above the indicator of the tail.
Each routine is first compared with a count over all challenges of a small ring.
"""
from fractions import Fraction as Fr
from itertools import combinations, product
from math import comb, factorial, gcd, log2
import cmath, random


def inside(n, w, m):  # chance that m given places are all nonzero
    return Fr(comb(n - m, w - m), comb(n, w)) if m <= w else Fr(0)


def edge(n, l, p, q):  # the sign of the term c_p c_q in (cc*)_l, or 0 if it is no term
    for i, j in ((p, q), (q, p)):
        if (j - i) % n == l:
            return -1 if i + l >= n else 1
    return 0


def moments_of_S(n, w):
    h = n // 2
    mean = (h - 1) * n * inside(n, w, 2)
    count = {2: 0, 3: 0, 4: 0}  # signed counts of tuples of four terms, by their number of places
    for k in range(1, h):
        e1 = {0, k}
        for i in range(n):
            e2 = {i, (i + k) % n}
            s = edge(n, k, 0, k) * edge(n, k, *e2)
            odd = sorted(e1 ^ e2)
            for l in range(1, h):
                if not odd:  # equal terms: the other two are equal as well
                    near = {x for v in e1 for x in (v, (v - l) % n)}
                    for j in near:
                        count[len(e1 | {j, (j + l) % n})] += 1
                    count[4] += n - len(near)
                elif len(odd) == 2:
                    p, q = odd
                    for x in {(p + l) % n, (p - l) % n}:
                        t = edge(n, l, p, x) * edge(n, l, x, q) if x != q else 0
                        if t:
                            count[len(e1 | e2 | {x})] += 2 * s * t
                else:
                    p, q, r, u = odd
                    for a, b, c, d in ((p, q, r, u), (p, r, q, u), (p, u, q, r)):
                        count[4] += 2 * s * edge(n, l, a, b) * edge(n, l, c, d)
    second = n * sum(c * inside(n, w, m) for m, c in count.items())
    return mean, second - mean * mean


def tail_of_coefficient(n, w, k, bound):  # chance that |(cc*)_k| > bound
    g = gcd(k, n); L = n // g; slot = n + w + 8; off = w  # x^a is kept at slot a + off
    def signs(m):  # sum over m free signs, as a polynomial in x
        return {m - 2 * j: comb(m, j) for j in range(m + 1)}
    cyc = [{0: 1}] + [{} for _ in range(w)]  # by places taken: counts of (set, signs) by the cycle's part
    for t in range(1, min(w, L) + 1):
        if t == L:  # a whole cycle: the product of its terms is -1, since k/g is odd
            for j in range(1, L + 1, 2):
                cyc[t][L - 2 * j] = 2 * comb(L, j)
            continue
        for r in range(1, min(t, L - t) + 1):
            sets = L * comb(t - 1, r - 1) * comb(L - t - 1, r - 1) // r
            for a, c in signs(t - r).items():
                cyc[t][a] = cyc[t].get(a, 0) + sets * c * 2 ** r
    # a part on t places has size at most t, so x^a on t places is kept at a + t >= 0
    pack = [sum(c << (slot * (a + t)) for a, c in cyc[t].items()) for t in range(w + 1)]
    while g > 1:
        pack = [sum(pack[i] * pack[t - i] for i in range(t + 1)) for t in range(w + 1)]
        g //= 2
    top, mask = pack[w], (1 << slot) - 1
    law = {j - off: (top >> (slot * j)) & mask for j in range(2 * w + 1)}
    assert sum(law.values()) == comb(n, w) * 2 ** w
    return Fr(sum(c for a, c in law.items() if abs(a) > bound), comb(n, w) * 2 ** w)


def moments_at_root(n, w, top):  # E |c(zeta)|^(2a) for a <= top < n
    def mul(a, b):
        return [sum(a[i] * b[j - i] for i in range(j + 1)) for j in range(top + 1)]
    power = [None] + [[Fr(n * sum(comb(r, j) * (r - 2 * j) ** (2 * a) for j in range(r + 1)), 2 ** r * factorial(a) ** 2)
                       for a in range(top + 1)] for r in range(1, w + 1)]
    e = [[Fr(1)] + [Fr(0)] * top]
    for k in range(1, w + 1):  # Newton's identities
        acc = [Fr(0)] * (top + 1)
        for r in range(1, k + 1):
            acc = [x + (-1) ** (r - 1) * y for x, y in zip(acc, mul(e[k - r], power[r]))]
        e.append([x / k for x in acc])
    return [e[w][a] * factorial(a) ** 2 / comb(n, w) for a in range(top + 1)]


def above_indicator(low, x0, high):
    """The polynomial with double zeros at low, the value 1 at x0, and 1 with slope 0 at high.
    By Rolle's theorem it is at least 0 everywhere and at least 1 from x0 on (Chebyshev, Markov, Stieltjes)."""
    rows = []
    d = 2 * (len(low) + len(high)) + 1
    for t, v in [(t, 0) for t in low] + [(x0, 1)] + [(t, 1) for t in high]:
        rows.append([t ** j for j in range(d)] + [Fr(v)])
        if t != x0:
            rows.append([j * t ** (j - 1) if j else Fr(0) for j in range(d)] + [Fr(0)])
    for c in range(d):
        p = next(r for r in range(c, d) if rows[r][c]); rows[c], rows[p] = rows[p], rows[c]
        rows[c] = [x / rows[c][c] for x in rows[c]]
        for r in range(d):
            if r != c and rows[r][c]:
                rows[r] = [x - rows[r][c] * y for x, y in zip(rows[r], rows[c])]
    return [r[d] for r in rows]


def best_nodes(mom, x0, k):
    """Whole numbers near the nodes of the quadrature on k points through x0. Any nodes give a valid bound."""
    dot = lambda a, b: sum(x * y * mom[i + j] for i, x in enumerate(a) for j, y in enumerate(b))
    at = lambda a, t: sum(c * t ** j for j, c in enumerate(a))
    basis, kernel = [], [Fr(0)] * k
    for d in range(k):
        p = [Fr(0)] * d + [Fr(1)]
        for b, h in basis:
            f = dot(p, b) / h
            p = [x - f * (b[i] if i < len(b) else 0) for i, x in enumerate(p)]
        basis.append((p, dot(p, p)))
        f = at(p, x0) / basis[-1][1]
        kernel = [x + f * (p[i] if i <= d else 0) for i, x in enumerate(kernel)]
    sign = [at(kernel, Fr(t)) > 0 for t in range(-50, 2402)]
    return [Fr(t - 50) for t in range(1, len(sign)) if sign[t] != sign[t - 1]]


def auto(c, n):
    return [sum(c[i] * c[(i + k) % n] * (-1 if i + k >= n else 1) for i in range(n)) for k in range(n // 2)]


def control(n=16, w=5):
    tot = s1 = s2 = 0; tails = {k: 0 for k in range(1, n // 2)}; mom = [0.0] * 5
    z = cmath.exp(1j * cmath.pi * 3 / n)
    for pos in combinations(range(n), w):
        for sg in product((1, -1), repeat=w):
            c = [0] * n
            for p, s in zip(pos, sg): c[p] = s
            a = auto(c, n); S = sum(x * x for x in a[1:]); tot += 1; s1 += S; s2 += S * S
            for k in tails: tails[k] += abs(a[k]) > 1
            x = abs(sum(s * z ** p for p, s in zip(pos, sg))) ** 2
            for j in range(5): mom[j] += x ** j
    m, v = moments_of_S(n, w)
    assert m == Fr(s1, tot) and v == Fr(s2, tot) - m * m
    assert all(tail_of_coefficient(n, w, k, 1) == Fr(tails[k], tot) for k in tails)
    assert all(abs(float(y) - x / tot) < 1e-9 * float(y) for x, y in zip(mom, moments_at_root(n, w, 4)))
    m2, v2 = moments_of_S(n, w + 1)
    assert (m2, v2) != (m, v)  # the comparison can fail: another weight gives other moments
    print("control: all three routines meet a count over the %d challenges of degree %d and weight %d" % (tot, n, w))


if __name__ == "__main__":
    control()
    n, w = 256, 49
    mean, var = moments_of_S(n, w)
    gap = 1251 - mean
    p1 = var / (var + gap * gap)
    print("S: mean %.3f, deviation %.2f; chance of S > 1250 at most %.4f" % (mean, float(var) ** 0.5, p1))
    cls = {g: tail_of_coefficient(n, w, g, 12) for g in (1, 2, 4, 8, 16, 32, 64)}
    p2 = sum(cls[gcd(k, n)] for k in range(1, 128))
    print("chance of some |(cc*)_k| > 12 at most %.5f" % p2)
    # The integer test rounds each cosine by at most 1/2 in 2^24, so a failure has |c| > sqrt(392) - 35/2^24.
    x0 = Fr(39199, 100)
    assert float(x0) < (392 ** 0.5 - 35 / 2 ** 24) ** 2
    mom = moments_at_root(n, w, 40)
    nodes = best_nodes(mom, x0, 21)
    g = above_indicator([t for t in nodes if t < x0], x0, [t for t in nodes if t > x0])
    val = lambda t: sum(c * t ** j for j, c in enumerate(g))
    assert all(val(Fr(t)) >= (t >= x0) for t in range(0, 2402))
    assert len(g) <= len(mom)
    one = sum(c * m for c, m in zip(g, mom))
    p3 = 128 * one
    print("chance of |c|^2 > 391.99 at one root at most %.6f, at some root at most %.4f" % (one, p3))
    left = [Fr(1)] + [Fr(0)] * w  # SampleInBall keeps a byte for place i with chance (i + 1)/256; it has 248 bytes
    for _ in range(248):
        left = [left[j] * (1 - Fr(208 + j, 256) if j < w else 1) + (left[j - 1] * Fr(207 + j, 256) if j else 0) for j in range(w + 1)]
    short = 1 - left[w]
    print("256 bytes do not suffice for SampleInBall with chance 2^%.1f" % (log2(short.numerator) - log2(short.denominator)))
    pf = 1 - p1 - p2 - p3 - short
    print("a commitment hash passes the filters with chance at least %.4f" % pf)
    share = Fr(1, 25)
    assert pf > share + Fr(1, 100) and 1 - (1 - share) ** 16 > 1 - Fr(5675, 10000)
    print("a table with a share under 1/25 of passing values has chance under 2^%.1f (Chebyshev)"
          % (log2(Fr(1, 4) / (pf - share) ** 2) - 384))
    print("at the share 1/25, 16 values hold a pick with chance %.4f, above 1 - 0.5675" % (1 - (1 - share) ** 16))
    rnd = random.Random(1); roots = [[cmath.exp(1j * cmath.pi * (2 * j + 1) * i / n) for i in range(n)] for j in range(128)]
    ok = 0; trials = 4000
    for _ in range(trials):
        pos = rnd.sample(range(n), w); sg = {p: rnd.choice((1, -1)) for p in pos}; a = [0] * 128
        for p in pos:
            for q in pos:
                k = (q - p) % n
                if 0 < k < 128: a[k] += sg[p] * sg[q] * (-1 if p + k >= n else 1)
        ok += (sum(x * x for x in a) <= 1250 and max(map(abs, a)) <= 12
               and all(abs(sum(sg[p] * r[p] for p in pos)) ** 2 <= 392 for r in roots))
    print("sampled: %d of %d challenges pass (%.3f)" % (ok, trials, ok / trials))
