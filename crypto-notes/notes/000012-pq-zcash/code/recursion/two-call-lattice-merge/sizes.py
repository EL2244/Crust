#!/usr/bin/env python3
"""Sizes of merges that the C++ program does not run, from the expected length of its Rice code.

Coefficients are taken as rounded Gaussians. The first three lines can be compared with costs.out.
Needs only the standard library; the output is stored in sizes.out."""
import sys
from contextlib import redirect_stdout
from math import erfc, log2, pi, sqrt

sys.dont_write_bytecode = True
with redirect_stdout(None):
    from parameters import D, log_radius, rank

PSI = 16.2 / sqrt(2 * pi)  # typical coefficient of a test challenge


def rice_bits(sigma):
    """Expected bits per coefficient at the best parameter k >= 1."""
    def tail(t):
        return erfc(t / sigma / sqrt(2)) / 2

    def cost(k):
        steps = (j * 2 ** (k - 1) for j in range(1, int(16 * sigma / 2 ** k) + 3))
        return k + 1 + sum(tail(m - 0.5) + tail(m + 0.5) for m in steps)
    guess = max(2, int(log2(sigma)))
    return min(cost(k) for k in range(guess - 1, guess + 3))


def vector_bytes(variance, rows, columns):
    """M psi, for M of the given shape and variance per coefficient."""
    return rows * D * rice_bits(PSI * sqrt(variance * columns * D)) / 8


def commitment(cap, coefficients, w=27):
    log_rho = log_radius(sqrt(10) * cap * sqrt(coefficients), w=w)
    return log_rho, 5 * D * rank(log_rho)


def digits(variance, base, k):
    """Variances of the k digits of a coefficient of the given variance."""
    return [(base ** 2 - 1) / 12] * (k - 1) + [(variance + (base ** (2 * k - 2) - 1) / 12) / base ** (2 * k - 2)]


def steady(pieces, w):
    """The variance that a merge of two such witnesses reproduces."""
    variance = 1.0
    for _ in range(200):
        variance = w * sum(pieces(variance))
    return variance


def narrow():
    print("Narrow merges: shape, log2 N, record on the column side and on the row side")
    pieces = 2 * digits(steady(lambda v: 2 * digits(v, 13, 2), 27), 13, 2)
    for rows, columns in ((16, 16), (32, 32), (64, 64), (51, 51), (52, 52), (724, 724), (512, 1024)):
        log_rho, size = commitment(68, D * rows * columns)
        records = [2 * size + sum(vector_bytes(v, a, b) for v in pieces) for a, b in ((rows, columns), (columns, rows))]
        print(f"  {rows} x {columns}, {log2(D * rows * columns):.2f}, commitment {size} bytes: "
              f"{records[0] / 1000:.1f} and {records[1] / 1000:.1f} kB")


def chained():
    def columns(v):  # Lemma 19 of the page on releasing and absorbing proofs, f = 2, base 11
        last = (121 ** 2 - 1) / 12
        middle = (v + last) / 121
        return [(v + middle) / 121, middle, last]
    variance = steady(columns, 27)
    log_rho, size = commitment(619, 2 ** 16)
    record = size + sum(vector_bytes(v, 16, 16) for v in columns(variance))
    print(f"Chained digits, N = 2^16: radius 2^{log_rho:.2f}, record {record / 1000:.1f} kB, "
          f"witness {2 ** 16 * rice_bits(sqrt(variance)) / 8000:.1f} kB")


def quadratic():
    print("Quadratic claims, three digits in base 9: field elements, then record and one commitment")
    weight = 729 * 32 / 34  # mean squared norm of a point of the ball of radius 27 in dimension 32
    merged = steady(lambda v: 2 * digits(v, 9, 3), weight)
    for n in (16, 32):
        log_rho, size = commitment(302, D * n * n, w=729)
        forms = round(log2(8 * n * n))  # m, for one form per wire
        totals = []
        for variance, polynomials in ((76.4 ** 2, 0), (merged, 2 * (forms + 1))):
            vectors = sum(vector_bytes(v, n, n) for v in 2 * digits(variance, 9, 3))
            totals.append(5 * size + vectors + 32 * (21 + polynomials))
        print(f"  {8 * n * n * 32 / 1000:.0f} kB, radius 2^{log_rho:.1f}: {totals[0] / 1000:.1f} kB for fresh inputs, "
              f"{totals[1] / 1000:.1f} kB for merged ones")


narrow()
chained()
quadratic()
