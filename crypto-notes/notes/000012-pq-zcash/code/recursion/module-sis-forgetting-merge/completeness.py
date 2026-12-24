#!/usr/bin/env python3
"""The probabilities of Lemma 9(b) and (c), and the margins of the tests that Lemma 9 leaves to a heuristic."""

from math import exp, log2, pi, sqrt

D, M = 128, 1296
CELLS = D * M
S0, S1, BETA = 65e6, 60 * CELLS, 2**17.68
SIGMA2 = 12.7**2 / (2 * pi)  # variance proxy of one coefficient of psi
WEIGHT = 34  # nonzero coefficients of a block of c
Z_MAX = 8000  # the decider's cap on a cell of z
DIGIT2, DIGIT4 = (sum(x**e for x in range(-32, 32)) / 64 for e in (2, 4))  # moments of a uniform digit


def psi_fails(norm, bound):
    """Lemma 9(b): some coefficient of psi V has size at least bound, for |V| <= norm."""
    x = bound**2 / (2 * SIGMA2**2 * D * norm**2)
    return min(l * exp(1 - l) + 2 * D * exp(-x / l) for l in (1 + i / 100 for i in range(1, 4000)))


def plane_fails(omega):
    """Lemma 9(c), first test: Markov's inequality for |z|^2, whose mean is 34 omega."""
    return WEIGHT * omega / (64 * (sqrt(S1) - sqrt(CELLS) / 2)) ** 2


def cell_fails(wide, narrow):
    """Lemma 9(c), second test. wide lists (cap on a cell, cap on the squared norm) for the columns with large
    cells, and narrow is the sum of the squared caps on the cells of the other columns."""

    def tail(v):
        return 2 * exp(-(Z_MAX**2) / (2 * v))

    low, extra = WEIGHT * narrow, WEIGHT * sum(cap**2 for cap, _ in wide)
    assert low + extra < Z_MAX**2 / 4  # tail is convex up to here
    return CELLS * tail(low) + tail(low + extra) * WEIGHT * sum(norm for _, norm in wide) / extra


def digits(cells):
    """Mean and standard deviation of the squared norm of uniform digits."""
    return cells * DIGIT2, sqrt(cells * (DIGIT4 - DIGIT2**2))


def main():
    z, page = psi_fails(BETA, 2**29), psi_fails(sqrt(S0), 2**25)
    print('round 1: a response fails its range with probability at most %.3f, a page %.4f' % (z, page))
    print('         all ten items pass with probability at least %.3f' % (1 - 2 * z - 8 * page - 0.0005))
    wire = 15 * 8 * M * 32**2  # 15 field lanes of digits of size at most 32
    for name, bit_columns in (('hashed', 6), ('riding', 2)):
        omega = 2 * (5 * S0 + S1 + wire) + bit_columns * CELLS
        a = plane_fails(omega)
        b = cell_fails([(125, S1), (128, S0)] * 2, 10 * 32**2 + bit_columns)
        print(
            'round 3, %s: omega at most %.1f million; Z_1 fails with probability at most %.4f, the cap on cells '
            '%.4f; both pass with probability at least %.3f' % (name, omega / 1e6, a, b, 1 - a - b)
        )

    # Proposition 15: the column F, and a page M_2 with one field lane
    late, lane = 9 * 8 * M * 32**2, 8 * M * 32**2
    omega = 2 * (4 * S0 + lane + S1 + wire) + 6 * CELLS + late
    a, b = plane_fails(omega), cell_fails([(125, S1), (128, S0)] * 2, 11 * 32**2 + 6)
    print(
        'round 3, hashed, late column: F adds %.2f million, a page M_2 has at most %.2f million, omega at most %.1f '
        'million; Z_1 fails with probability at most %.4f, the cap on cells %.4f; both pass with probability at '
        'least %.3f' % (late / 1e6, lane / 1e6, omega / 1e6, a, b, 1 - a - b)
    )

    print('heuristic margins, for uniform digits and uniform matrices')
    mean, dev = digits(CELLS)
    print(
        '  full page: squared norm %.1f million, bound %.0f million, %.0f standard deviations apart'
        % (mean / 1e6, S0 / 1e6, (S0 - mean) / dev)
    )
    entry = sqrt((251**2 - 1) / 12)
    for name, bits, room in (('q ', 576 * D, 512), ("q'", 16 * D, 128)):
        print(
            '  quotient %s: range %.1f standard deviations if all bits are set'
            % (name, room * 251 / (entry * sqrt(bits)))
        )
    for name, top in (('hashed', 16), ('riding', 32)):
        print(
            '  test on 48-bit words, %s: a node retries some round with probability 2^%.1f'
            % (name, log2(4 * 384 * 2.0**-top))
        )


if __name__ == '__main__':
    main()
