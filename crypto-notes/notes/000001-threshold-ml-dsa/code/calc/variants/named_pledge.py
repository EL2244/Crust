#!/usr/bin/env python3
"""The pledges, the test of integrality and the table of radii of Glaze with proofs on demand.

Run: python3 named_pledge.py   (needs numpy, scipy and mpmath; about two minutes)
Part 1 runs the bound of Rime's Lemma 3 on the shape of a pledge, and gives the norms at which pledges bind. Part 2 evaluates Lemmas J1 and J2 of the lean statement
at d_max = 1 with widths by class. Part 3 fits the cubics of the radius. Each part has a control.
"""
import importlib
import sys
from math import exp, lgamma, log, log2, pi, sqrt
from pathlib import Path

import mpmath
import numpy as np
from scipy.stats import chi, chi2, norm

sys.path.insert(0, str(Path(__file__).absolute().parents[1] / "rime"))
_renyi = importlib.import_module("_renyi")

Q, P = 8380417, 2 ** 64 - 2 ** 32 + 1
WIDTH, CELL, M, G, BIG, LEAST = 20000, 32736, 131, 12.4, 4, 16


def dual(k, l, w1, w2):
    s1, s2, terms = Q / (sqrt(2 * pi) * w1), Q / (sqrt(2 * pi) * w2), []
    for j in range(256):
        r2 = k * _renyi.ln_ideal(s2, j)
        lr = r2 + log(-np.expm1(-r2)) if r2 > 0 else -np.inf
        terms.append(lgamma(257) - lgamma(j + 1) - lgamma(257 - j) + l * (_renyi.ln_ideal(s1, j) - (256 - j) * log(Q)) + lr)
    top = max(terms)
    return (top + log(sum(exp(x - top) for x in terms))) / log(2)


def random_norm(fail=150):
    """A bound on the length of the randomness of a pledge, with the rounding to cells on its last four polynomials."""
    lam = np.linspace(0.001, 0.49, 2000) / (WIDTH ** 2 + CELL ** 2 / 12)
    return sqrt(((fail * log(2) - 256 * np.log1p(-2 * lam * WIDTH ** 2) - 512 * np.log1p(-2 * lam * (WIDTH ** 2 + CELL ** 2 / 12))) / lam).min())


def row_error(x, g=G, least=LEAST, share=2.0 ** -21):
    """The two values of Lemma J1 for one row at d_max = 1, where a vector counts as short below x times R, and sigma = g R = share * P."""
    w = 1.05 * g * np.exp(np.linspace(-0.5, 9, 3000))
    e, c, best = np.exp((1.05 * g) ** 2 / (2 * w * w)), w / g * share * sqrt(2 * pi), (9, 0, 0)
    for t in np.arange(3, 9, 0.1):
        q, tau = 1 - t / (pi * least), (exp(-t * t / 2) + 2.0 ** -100) * (1 + c)
        first, xs = (e * (0.5 + c + tau)).min(), np.exp(np.linspace(log(x), log(t * g / share / pi), 200))
        second = max((e * (c + w / a + (b * share / g + 1 / sqrt(2 * pi)) / (q * least) + tau)).min() for a, b in zip(xs[:-1], xs[1:]))
        best = min(best, (max(first, second), first, second))
    return best


def clip(m, g, big):
    x = 2 * g * g * log(big)
    return -(x - m - m * log(x / m)) / 2 / log(2)


def lack(s, bits):
    """What the masses of a discrete Gaussian of width s lack of 2^bits when each is rounded down."""
    with mpmath.workdps(60):
        mass = [mpmath.exp(-mpmath.mpf(x) ** 2 / (2 * s * s)) for x in range(20 * s + 1)]
        scale = 2 ** bits / (2 * sum(mass) - 1)
        return 2 ** bits - sum((2 - (x == 0)) * int(mpmath.floor(v * scale)) for x, v in enumerate(mass))


def cells(dim, run, upper, bits):
    """The ends of the cells of one class, from the lesser tail."""
    j = np.arange(2 ** bits + 1) / 2 ** bits
    return chi.isf(2.0 ** -run * (1 - j / 2), dim) if upper else chi.ppf(2.0 ** (-run - 1) * (1 + j), dim)


def table(dim, most, bits, degree, halves=2):
    """For each class the integer coefficients at the scale 2^48 in the centred index, one list for each half of the class,
    and the largest distance of a radius of a cell from its value."""
    out, j = {}, np.arange(2 ** bits) - 2 ** (bits - 1)
    for upper in (0, 1):
        for run in range(1, most):
            ends, lists, far = cells(dim, run, upper, bits), [], 0
            for part in np.split(np.arange(2 ** bits), halves):
                fit = np.polynomial.chebyshev.Chebyshev.fit(j[part], (ends[part + 1] + ends[part]) / 2, degree).convert(kind=np.polynomial.Polynomial).coef
                lists.append([round(x * 2.0 ** 48) for x in fit])
                value = sum(x * j[part].astype(object) ** d for d, x in enumerate(lists[-1])).astype(float) / 2.0 ** 48
                far = max(far, float(np.maximum(abs(ends[part + 1] - value), abs(ends[part] - value)).max()))
            out[upper, run] = (lists * 2)[:2], far
    return out


def main():
    back, mean, thin = dual(6, 5, sqrt(32) * 1183, 1183), dual(4, 2, WIDTH, WIDTH), dual(4, 2, 18000, 18000)
    ok = abs(back + 353.86) < 0.01 and mean < -330 < thin
    print(f"1. control: Rime's mean 2^{back:.2f} (printed -353.86); a pledge at deviation {WIDTH}: mean 2^{mean:.1f}; control at 18,000: 2^{thin:.0f}")
    rn = random_norm()
    print(f"   length of the randomness at most {rn:.0f}, 2^{log2(rn):.2f}")
    for name, msg, cols in (("latent", sqrt(2 ** 36 + 2 ** 31), 8), ("filling on 65", sqrt(11 * 2 ** 38 + 2 ** 37.1), 20), ("filling on 87", sqrt(15 * 2 ** 38 + 2 ** 37.1), 24)):
        b = 2 * 1.02 * sqrt(rn ** 2 + msg ** 2)
        print(f"   {name}: 4 rows and {cols} columns, bound 2^{log2(b):.2f}")
    for x in (40, 46, 48, 52):
        top, first, second = row_error(x)
        print(f"2. short below {x} R: per row {first:.4f} and {second:.4f}, {M} rows give 2^{M * log2(top):.1f}")
    ok &= M * log2(row_error(48)[0]) < -129 < M * log2(row_error(40)[0])
    p = chi2.cdf(1.05 ** 2 * M, M) - 2 * M * norm.sf(4)
    print(f"   clip 2^{clip(M, G, BIG):.1f}, trials {BIG / p:.1f}, Lambda at 2^75.2 tests 2^{75.2 + log2(2 * BIG / p / (BIG - p)) + clip(M, G, BIG):.1f};"
          f" control: lean's signed test gives {clip(44, 14, 2):.2f} (printed -106.47)")
    short = {bits: lack(256, bits) for bits in (48, 32)}
    factor = lambda bits: 36e6 * -np.log1p(-short[bits] * 2.0 ** -bits) / log(2)
    print(f"   the factor of the tables over 36 million draws of width 256: {factor(48):.4f} bit at 48 bits a draw, where the table lacks {short[48]} units;"
          f" control, at 32 bits: {factor(32):.0f}, where it lacks {short[32]} (glaze_lean.out prints 1480)")
    ok &= abs(clip(44, 14, 2) + 106.47) < 0.1 and clip(M, G, BIG) < -90 and factor(48) < 0.001 < 10 < factor(32) and short[32] == 1480
    for dim, most, bits, degree, halves in ((256, 20, 12, 3, 2), (257, 20, 12, 3, 2), (257, 10, 8, 2, 1), (256, 20, 12, 3, 1)):
        t = table(dim, most, bits, degree, halves)
        mean2 = sum(2.0 ** (-run - 1) * v[1] ** 2 for (_, run), v in t.items())
        print(f"3. chi {dim}, runs under {most}, {bits} bits, degree {degree} on {halves} parts: largest distance {max(v[1] for v in t.values()):.2e}, root mean square over classes {sqrt(mean2):.2e},"
              f" chance of a wide class 2^{1 - most}")
    ok &= max(v[1] for v in table(256, 20, 12, 3).values()) < 1.2e-4 < max(v[1] for v in table(256, 20, 12, 3, 1).values())
    print("   (the last line is a control: one cubic misses the bound 0.00012); ends of the cut at 2^-96:", f"{chi.ppf(2.0 ** -96, 256):.2f}, {chi.isf(2.0 ** -96, 256):.2f}")
    print("controls hold" if ok else "A CONTROL FAILED")


if __name__ == "__main__":
    main()
