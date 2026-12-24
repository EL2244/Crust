"""Frazil on two nonces (ideas/test-hidden/one-round-on-seeds.md): how wide the second nonce must be to stay hidden.

Run:  python3 one_round_widths.py   (under a minute)

An answer shows z = g + d y, for Gaussian noise g of the first nonce, a ternary factor d of weight U and the second nonce y. Given z, y is
Gaussian with the precision matrix P = 1 / s^2 + D'D / g^2, where D multiplies by d. Its diagonal is 1 / t^2 = 1 / s^2 + U / g^2. By Hadamard's
inequality each principal minor of P is at most that of the sphere of deviation t, so the sum over ideals of proofs/moulin-signing.md
(Lemma 2) holds at the widths sqrt(2) t. It bounds the mean over A of the squared characters of the commitment to y given z.
"""
import sys
from itertools import combinations, product
from math import e, lgamma, log, log2, pi, sqrt

import numpy as np

Q, bad = 8380417, []
ROWS = {"2": (86 * Q / 2 ** 17, 8, (2.6, 1.7)), "2s": (44 * Q / 2 ** 16, 6.8, (3.1, 1.72))}      # narrow step, its variance, hidden variances


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def lse(xs):
    m = max(xs)
    return m + log2(sum(2 ** (x - m) for x in xs))


def dual(wide, narrow, n=256, q=Q):
    """log2 of the mean over A of the sum over nonzero characters, at these deviations of the two parts."""
    def sums(dev):
        s, L, small = q / (sqrt(2 * pi) * dev), [0.0] * (n + 1), [None] * (n + 1)
        for j in range(n, -1, -1):
            best, C = (n - j) * log2(s) + 1e-9, q ** (j / n) / (s * sqrt(n)) * (1 - 1e-12)
            if C > 1 / sqrt(2 * pi):
                k = n * (log2(C * sqrt(2 * pi * e)) - pi * C * C * log2(e))
                if k < -1:
                    small[j] = k + 1
                    best = min(best, log2(1 + 2 ** max(small[j], -1000)))
            L[j] = min(best, log2(q) + L[j + 1]) if j < n else best
        return L, small
    (L1, _), (L2, s2) = sums(wide), sums(narrow)
    two = lambda j: min(6 * L2[j], s2[j] + log2(6.1)) if s2[j] is not None and s2[j] < -10 else 6 * L2[j]
    return lse([(lgamma(n + 1) - lgamma(j + 1) - lgamma(n - j + 1)) / log(2) + two(j) + 5 * (L1[j] - (n - j) * log2(q)) for j in range(n)])


def noise(row, more=(1, 1)):
    """The least honest noise of the first nonce, less the variance 18 that the proof keeps for a rounding."""
    step, _, s = ROWS[row]
    return sqrt(more[0] * s[0] * 36 * step ** 2 + 32 * 1183 ** 2 - 18), sqrt(more[1] * s[1] * step ** 2 + 1200 ** 2 - 18)


after = lambda s, g, x: (s ** -2 + x * g ** -2) ** -0.5
hidden = lambda s, g, U: dual(*(sqrt(2) * after(a, b, U) for a, b in zip(s, g)))


def least(a, g, U, aim=-520):
    return next((b for b in range(500, 4001, 10) if hidden((a, b), g, U) <= aim), None)


def turn(d):
    n = len(d)
    i = np.arange(n)[:, None] - np.arange(n)[None, :]
    return np.where(i >= 0, d[i % n], -d[i % n])


def factor(rng, n, U):
    d = np.zeros(n)
    d[rng.choice(n, U, replace=False)] = rng.choice([-1, 1], U)
    return d


if __name__ == "__main__":
    rng = np.random.default_rng(3)
    print("1. Controls on the sum over ideals")
    x = dual(10058.1, 1196.1), dual(9728.5, 1050.4)
    check("with no factor it gives %.1f and %.1f, printed -744.3 and -455.4" % x, abs(x[0] + 744.3) < 0.2 and abs(x[1] + 455.4) < 0.2)
    print("2. The posterior, at degree 8 and weight 3")
    D, s, g = turn(factor(rng, 8, 3)), 5.0, 4.0
    y = rng.normal(0, s, (400000, 8))
    z = y @ D.T + rng.normal(0, g, y.shape)
    rest = y - z @ np.linalg.lstsq(z, y, rcond=None)[0]
    gap = lambda m: abs(np.cov(rest.T) - m).max()
    P = np.eye(8) / s ** 2 + D.T @ D / g ** 2
    check(f"what z leaves of y has the covariance 1 / P within {gap(np.linalg.inv(P)):.3f}; control, the sphere of the diagonal is off by {gap(np.eye(8) * after(s, g, 3) ** 2):.2f}",
          gap(np.linalg.inv(P)) < 0.06 < 0.3 < gap(np.eye(8) * after(s, g, 3) ** 2))
    print("3. The two inequalities at degree 256, weight 31, on the narrow part (1,000 beside 7,269)")
    worst, least_gain, wrong = -1e9, 1e9, 0
    for _ in range(40):
        D = turn(factor(rng, 256, 31))
        P = np.eye(256) / 1000 ** 2 + D.T @ D / 7269 ** 2
        for j in (0, 40, 80, 160, 250):
            ld = np.linalg.slogdet(P[j:, j:])[1]
            worst, wrong = max(worst, ld + (256 - j) * 2 * log(after(1000, 7269, 31))), wrong + (ld > -(256 - j) * 2 * log(1000))
        least_gain = min(least_gain, -(np.linalg.slogdet(P)[1] + 512 * log(after(1000, 7269, 31))) / log(2))
    check(f"each minor lies under the sphere's (largest ln ratio {worst:.3f}; the whole one by {least_gain:.0f} bits or more); control, the width with no leak fails {wrong} of 200", worst <= 1e-9 and wrong == 200)
    print("4. All steps on Z_17[X] / (X^4 + 1), one row and one column, weight 2")
    q, n, U = 17, 4, 2
    roots = [r for r in range(q) if pow(r, 4, q) == q - 1]
    grid = np.array(list(product(range(q), repeat=n)))
    at = grid @ np.array([[pow(r, i, q) for r in roots] for i in range(n)]) % q
    cen, lifts = (grid + q // 2) % q - q // 2, np.array(list(product((-q, 0, q), repeat=n)))
    for s, g in (((3.0, 3.0), (5.0, 5.0)), ((3.0, 3.0), (1.5, 1.5))):
        D = turn(np.array([1.0, 0, 1, 0]) if g[0] > 2 else np.array([1.0, 1, 0, 0]))
        cov = [np.linalg.inv(np.eye(n) / a ** 2 + D.T @ D / b ** 2) for a, b in zip(s, g)]
        form = [np.array([np.einsum("ij,jk,ik->i", cen + l, c, cen + l) for l in lifts]) * (2 * pi * pi / q ** 2) for c in cov]
        hat, twice = [np.exp(-f).sum(0) / np.exp(-f[:, 0]).sum() for f in form], [np.exp(-2 * f).sum(0) for f in form]
        exact = bound = 0
        one = two = True
        for j in range(n):
            for J in combinations(range(n), j):
                inside = (at[:, list(J)] == 0).all(1)
                own = inside & (at[:, [i for i in range(n) if i not in J]] != 0).all(1)
                exact += (hat[1][own] ** 2).sum() * (hat[0][inside] ** 2).mean()
                T = [t[inside].sum() for t in twice]
                bound += (T[1] - 1) * T[0] / q ** (n - j)
                for t, f, a, b in zip(T, form, s, g):
                    dev = sqrt(2) * after(a, b, U)
                    one &= t <= (q / (sqrt(2 * pi) * dev)) ** (n - j) * 1.35 or j == 0 and t <= (q / (sqrt(2 * pi) * dev)) ** n * 1.35
                    short = np.where(f[:, inside] > 0, f[:, inside], np.inf).min()
                    two &= 2 * short >= (2 * pi * dev / q) ** 2 / 2 * q ** (2 * j / n) * (1 - 1e-9)
        tv = []
        for a in grid[rng.choice(len(grid), 60)]:
            u = grid @ turn(a) % q      # the character chi reads a y1 + y2 through (a' chi, chi)
            law = np.fft.ifftn((hat[1] * hat[0][u @ q ** np.arange(n - 1, -1, -1)]).reshape((q,) * n)).real
            tv.append(abs(law - q ** -n).sum() / 2)
        far = g[0] < 2
        check(f"noise {g[0]}: mean of the squared characters {exact:.3g}, sum over ideals {bound:.3g}, half its root {sqrt(bound) / 2:.3g}, mean distance {np.mean(tv):.3g}; "
              f"volumes {'hold' if one else 'fail'}, least lengths {'hold' if two else 'fail'}" + (" (control: narrow noise shows the nonce)" if far else ""),
              two and np.mean(tv) <= sqrt(exact) / 2 and (np.mean(tv) > 0.1 if far else one and exact <= 1.01 * bound and np.mean(tv) < 0.02))
    print("5. The least narrow deviation for a sum of at most 2^-520, by the wide one. Row; noise of the first nonce; weight and bits of d | 8,000, 10,000, 12,000, 14,000")
    bits = lambda U: (lgamma(257) - lgamma(U + 1) - lgamma(257 - U)) / log(2) + U
    for row in ROWS:
        for more in ((1, 1), (1.2, 1), (1, 1.3)):
            g = noise(row, more)
            for U in (31, 39):
                print(f"   {row}; {g[0]:,.0f}, {g[1]:,.0f}; {U}, {bits(U):.1f} | " + ", ".join(str(least(a, g, U) or "-") for a in (8000, 10000, 12000, 14000)))
    g = noise("2")
    print("   on row 2 at weight 31 and 10,000, for 2^-400, 2^-460, 2^-520, 2^-582 and 2^-650:", ", ".join(str(least(10000, g, 31, -x)) for x in (400, 460, 520, 582, 650)))
    check("controls: 600 beside 10,000 gives 2^%.0f, and a dense factor of weight 170 gives 2^%.0f at any width" % (hidden((10000, 600), g, 31), hidden((1e6, 1e6), g, 170)),
          hidden((10000, 600), g, 31) > 0 and hidden((1e6, 1e6), g, 170) > 0)
    sys.exit(1 if bad else 0)
