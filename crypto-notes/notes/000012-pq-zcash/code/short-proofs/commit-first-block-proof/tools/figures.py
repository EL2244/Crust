#!/usr/bin/env python3
"""Figures of the page that follow from the shapes alone.

Usage: figures.py [shapes.txt]. Floating point, with numpy and scipy.
"""
import sys
from math import ceil, comb, exp, log, log2, sqrt
from pathlib import Path

import numpy as np
from scipy.special import gammaln, logsumexp

LN2 = log(2)
LQ, LK, D = 32 * LN2, 128 * LN2, 4  # |F| = 2^32, |K| = 2^128
U = 12                              # misses allowed in the first table
ALPHA, MU = -128 * LN2, -126 * LN2  # error shares of Theorem 1, as logarithms


def read_shapes(path):
    for line in open(path):
        name, text, rows = line.split()
        v = [int(x) for x in text.split(":")[0].split(",")]
        if not v[15]:
            continue  # the shape with one tree has no second table
        s = dict(name=name, w=int(rows), J=v[0], q=v[1], b=v[2] % 32, cap=v[2] // 32, h=v[3],
                 l=v[4], a=v[5], gq=v[6], kappa=1 << v[8], g2=v[9],
                 J2=v[15], kappa2=1 << v[16], q2=v[17], b2=v[18] % 32, cap2=v[18] // 32, h2=v[19],
                 lA=v[20], lB=v[21], a2=v[22], gq2=v[23])
        s["n"], s["n2"] = s["b"] << s["h"], s["b2"] << s["h2"]
        s["H"], s["H2"] = ceil(log2(s["n"])), ceil(log2(s["n2"]))
        s["k"] = 4 * s["kappa"] * s["J"] + 1
        s["kp"] = s["k"] + 4 * s["kappa"]
        per_row = s["kappa2"] * s["J2"]  # symbols in a row of the second table
        s["k2"] = 4 * per_row
        s["rowsA"], s["rowsB"] = ceil(s["l"] / per_row), ceil((s["kp"] - 1) / 4 / per_row)
        s["g"] = 15
        yield s


def lchoose(n, r):
    return gammaln(n + 1.0) - gammaln(r + 1.0) - gammaln(n - r + 1.0)


def bits(x):
    return -x / LN2


class Test:
    """The errors of Theorem 1, as natural logarithms."""

    def __init__(self, n, k, a, eta, s0, exponents, samples, cap):
        self.n, self.d, self.a, self.eta = n, k - 1, a, eta
        self.m, self.l, self.wp = a - k + 1, samples, exponents
        self.e = n / 2.0 ** (32 * eta)  # logarithm of the page's e
        self.cap = self.e if cap is None else cap
        t = np.arange(1, self.m + 1)
        first = -eta * t * LQ + lchoose(n, self.d + t) - lchoose(a - t, self.d)
        self.t0 = int(t[np.argmax(first < ALPHA)])  # least cut-off whose term is below alpha
        self.eps2 = logsumexp([first[self.t0 - 1], ALPHA, MU, self.e - eta * min(s0 + 1, D) * LQ])

    def lam(self, s, u):
        # the quotient falls as j grows, since n < Q, so the largest j is the best
        j = np.minimum(2 * s + 1, self.m - u)
        x = 2 * s + 2 - j
        lines = np.where(x == 1, 0.0, (x - 1) * LQ + 2.0 ** -31)
        return lines + lchoose(self.n, self.d + j) - lchoose(self.a - u, self.d + j)

    def w0(self, j):
        return self.e - self.eta * j * LQ + j * log(self.n) - gammaln(j + 1.0)

    def miss(self, j, c):
        i = D * np.arange(self.l)
        return np.array([np.log((x + i) / 2.0 ** 128 + c).sum() for x in j])

    def eps1(self):
        t0, d, m = self.t0, self.d, self.m
        weight = np.empty(t0)
        for s in range(t0):
            u = np.arange(t0 - s)
            w = self.e - self.eta * (s + u) * LQ + u * log(self.n) - gammaln(u + 1.0)
            weight[s] = logsumexp(self.lam(s, u) + np.minimum(self.cap, w))
        o = exp(-self.eta * D * LQ + self.e - self.cap)
        far = self.miss(d + np.arange(2 * t0 - 1), (self.wp - 1) / 2.0 ** 128 + o)
        pairs = logsumexp([logsumexp(weight[s] + weight + far[s:s + t0]) for s in range(t0)]) - 2 * MU
        near = self.miss(np.arange(m + 1), self.wp / 2.0 ** 128)
        split = []
        for r in range(min(t0, m - 1)):
            j = np.arange(r + 2, m + 1)
            power = np.maximum(r, 3 * r - j + 2 * D * D - 2 * D + 1) - self.eta * r
            term = power * LQ + near[j] + lchoose(self.n, d + j) - lchoose(self.a - r - 2, m - j)
            split.append(term.min() + log((self.l + 1) * (r + 2)) + (self.l + 2) * 2.0 ** -31)
        return logsumexp([pairs, logsumexp(split) - ALPHA])


def round_errors(s):
    """The unmarked rounds of Theorem 3, in bits after grinding, and the two cut-offs."""
    wp, wA = ceil(s["w"] / 4), ceil(s["l"] / 128)
    one = Test(s["n"], s["kp"], s["a"], 1, 3, wp, s["l"], None)
    two = Test(s["n2"], s["k2"], s["a2"], 2, 2, wA + ceil(s["rowsB"] / 4), s["lB"], MU)
    assert one.t0 >= U + 4 and two.t0 >= 3
    few = logsumexp([one.lam(x, np.arange(U + 1)) for x in range(4)])
    samples = logsumexp([LK + one.eps1(),
                         2 * (LK + few) + s["l"] * (log(s["kp"] + 4 * s["kappa"] + 4 + wp) - LK)])
    few2 = logsumexp([two.lam(x, np.array([u]))[0] for x in range(3) for u in range(3 - x)])
    samples_a = 2 * few2 + s["lA"] * (log(s["k2"] - 1 + 3 + wA) - LK)
    fold = logsumexp([log(8 * s["J"] + 4 * s["kappa"] + 5) - LK, one.eps2, one.w0(U + 1),
                      one.e - 4 * LQ, log(4 * s["l"]) - 2 * LK])
    last = lambda q, a, H, g: q * (H - log2(a - 1)) + g
    return ([bits(samples), bits(samples_a), bits(fold) + s["g"], bits(two.eps1()),
             last(s["q"], s["a"], s["H"], s["gq"]), bits(logsumexp([two.eps2, two.w0(3)])) + s["g2"],
             last(s["q2"], s["a2"], s["H2"], s["gq2"])], one.t0, two.t0)


def siblings(q, b, h):
    """Distribution of the number of digests sent for q uniform leaves of b trees of height h:
    the siblings along the paths, and the roots that no path reaches."""
    size = q * h + b + 1
    shift = lambda p: np.concatenate(([0.0], p[:-1]))
    both = lambda p, r: np.convolve(p, r)[:size]
    unit = np.eye(1, size)[0]
    level = [unit] * (q + 1)
    for _ in range(h):
        level = [unit] + [2.0 ** (1 - j) * shift(level[j])
                          + sum(comb(j, i) * 2.0 ** -j * both(level[i], level[j - i]) for i in range(1, j))
                          for j in range(1, q + 1)]
    level[0] = shift(unit)
    forest = level
    for trees in range(2, b + 1):
        forest = [sum(comb(j, i) * (trees - 1) ** (j - i) / trees ** j * both(level[i], forest[j - i])
                      for i in range(j + 1)) for j in range(q + 1)]
    return forest[q]


def search(q, b, h, H, cap, g):
    """log2 of the mean number of nonces tried for the positions."""
    return g + q * (H - log2(b << h)) - log2(siblings(q, b, h)[:cap + 1].sum())


def column_calls(rows):
    words = 2 * ceil(rows / 4)
    return ceil((words - 4) / 8)


def extraction_cost(s):
    """Multiplications in F to extract one proof's table by direct methods, counting 16 for one in K."""

    def table(n, rows, samples, kappa, a, k, eta):
        width, m = 4 * (samples + kappa), a - k + 1  # dimension of both claims over F; unknowns
        agree = eta * n * (rows * width + 5 * 16 * samples + k)  # quotients, batched inverses, test polynomial
        return agree + a * m * width + m ** 3 + rows * a * a  # the system, elimination, interpolation

    return (table(s["n"], s["w"], s["l"], s["kappa"], s["a"], s["kp"], 1)
            + table(s["n2"], s["rowsA"] + s["rowsB"], s["lA"] + s["lB"], s["kappa2"], s["a2"], s["k2"], 2))


shapes = list(read_shapes(sys.argv[1] if sys.argv[1:] else Path(__file__).parent.parent / "shapes.txt"))
for s in shapes:
    print(s["name"])
    rows2 = s["rowsA"] + s["rowsB"]
    front = 2 + 2 * 11 + 2 * 12 + 3 + 2 * 8 + 2 * ceil(log2(2 * s["kappa"] * s["J"])) + 7
    paths = 32 * s["cap"] + 64 * s["cap2"]
    columns = 4 * s["q"] * (s["w"] - 4) + s["q2"] * (4 * rows2 - 8)
    size = (1396 + 16 * (s["lA"] + s["lB"] + front + 9)
            + 4 * (8 * s["J"] + 8 * s["J2"] + 2 * s["k2"] - 12) + columns + paths)
    print("  bytes %d: paths %d, columns %d; front %d elements; second table %d rows"
          % (size, paths, columns, front, rows2))
    johnson = sqrt(s["n"] * s["k"])
    print("  k %d, n %d; bits an opening %.2f; at the Johnson radius, a = %d, %.2f"
          % (s["k"], s["n"], log2(s["n"] / s["a"]), johnson, log2(s["n"] / johnson)))
    print("  the answers and the test polynomial in the clear: %d bytes" % (16 * s["l"] + 4 * s["k"]))
    d0 = s["k"] + 5
    for slack in (1.01, 1.0001):
        A = ceil(slack * sqrt(s["n"] * d0))
        print("  Lemma 9 at A = %.4f sqrt(n D0): list 2^%.1f, extra set %.1f bits"
              % (slack, log2(s["n"] * (A - d0) / (A * A - s["n"] * d0)),
                 s["gq"] + s["q"] * (s["H"] - log2(A + U))))
    errors, t0, t02 = round_errors(s)
    print("  Theorem 3 from Theorem 1, bits: " + " ".join("%.2f" % x for x in errors)
          + "; cut-offs %d, %d" % (t0, t02))
    one = Test(s["n"], s["kp"], s["a"], 1, 3, 1, 1, None)
    print("  fractions of norm at most 3 with at most %d misses: 2^%d"
          % (U, logsumexp([one.lam(x, np.arange(U + 1)) for x in range(4)]) / LN2))
    s1 = search(s["q"], s["b"], s["h"], s["H"], s["cap"], s["gq"])
    s2 = search(s["q2"], s["b2"], s["h2"], s["H2"], s["cap2"], s["gq2"])
    trees = (s["n"] * (column_calls(s["w"]) + 1)
             + s["n2"] * (column_calls(s["rowsA"]) + column_calls(s["rowsB"]) + 2))
    print("  searches for positions %.2f and %.2f bits; trees 2^%.2f compressions; both 2^%.2f"
          % (s1, s2, log2(trees), log2(trees + 2 ** s1 + 2 ** s2)))
    print("  extraction in Theorem 10: %d unknowns, 2^%.1f multiplications in F"
          % (s["a"] - s["kp"] + 1, log2(extraction_cost(s))))
    j2 = sqrt(s["n2"] * s["k2"])
    print("  published bounds: positions at the Johnson radius %.0f and %.0f bits; first projection at most %d"
          % (s["q"] * (s["H"] - log2(johnson)) + s["gq"], s["q2"] * (s["H2"] - log2(j2)) + s["gq2"], 32 + s["g"]))

x = (sqrt(1 / 256 + 1) - 1 / 16)  # x / 16 + x^2 / 2 = 1 / 2
print("Theorem 10 reaches 1/2 at 2^%.2f queries" % (128 + log2(x)))
