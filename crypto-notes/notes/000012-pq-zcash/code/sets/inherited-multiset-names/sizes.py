#!/usr/bin/env python3
"""Lattice sizes, error terms and parameters for Sections B, C and E of the page. Run: python3 sizes.py"""

import os, sys
from math import log, log2, sqrt, exp, pi, e, ceil, comb, lgamma, floor

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import lwe_block, sis_block_l2, core_svp

n = 2**13

# ---------------------------------------------------------------- Section B
q, rows = 4**18 - 347, 2048
B3_ROWS = 68


def section_b():
    print('== Section B: block sizes (targets: 638 for SIS, 624 for LWE)')
    link = 2**19.77
    print('  linking norm 2^%.3f' % log2(1023 * 576 + 1.6181 * 64 * 2898))
    for name, h, w, bound in (
        ("A, rank 8, hexagonal norm 2^27.4", 8 * 162, rows * 162, 2**27.4 * (4 / 3) ** 0.25),
        ("A', rank 5, norm 2^%.2f" % log2(link), 5 * 162, rows * 162, link),
        ('B2, rank 1, norm 513', 162, 29160, 513),
        ('B3, %d rows (%d bits), norm 77' % (B3_ROWS, 36 * B3_ROWS), B3_ROWS, 162 * 36, 77),
    ):
        b = sis_block_l2(h, w, q, bound)
        print('  %-36s block %d, core-SVP 2^%.0f' % (name, b, core_svp(b)))
    K, F = q**4, 2**162
    print('== Theorem 1: error terms at k = 42')
    for Nh in range(3):
        ab = (Nh + 1) * (2 * n + 80) / K
        rest = 42 * 2.0**-140 + 177 / K + 23 / F
        print(
            '  N_h = %d: (a, eta) 2^%.2f, y 2^%.2f, sum of the first three terms 2^%.2f, under R7 2^%.2f'
            % (Nh, log2(ab), log2(rows / K), log2(ab + rows / K + rest), log2(ab + rows / K + rest + 52 / K + 52 / F))
        )
    ground = 3 * (2 * n + 80) / K / 2**7 + rows / K / 4 + 42 * 2.0**-140 + (177 + 52) / K
    print('  with 7 grinding bits on (a, eta) and 2 on y, under R7: 2^%.2f' % log2(ground))
    print(
        '  7995 divides q^4 - 1: %s, mass 2^%.2f; quantum search for such an a: 2^%.1f, 2^%.1f with the grinding'
        % ((K - 1) % 7995 == 0, log2(7995 / K), log2(K / 7995) / 2, (log2(K / 7995) + 7) / 2)
    )
    print('  quantum search on the folding challenges: 2^%.1f' % ((140 - log2(42)) / 2))
    runs = (2 + 2) * (42 + 1)
    term = 1 + (log2(runs) - 190) / 2
    print(
        '  Module-SIS at cost 2^190, %d expected runs of time T: at most 2^%.2f sqrt(T), which is 1/2 at T = 2^%.1f'
        % (runs, term, -2 * (1 + term))
    )


# ---------------------------------------------------------------- Section C
d, t, m = 64, 4, n // 2
P, alpha, y, c0 = 2**139.3, 1.5, 5.78, 0.525
C_SIZE = comb(64, 30) * comb(34, 13) * 2**43
c_norm, mu0 = sqrt(82), 2**-1.71
N0 = P * exp(d / (2 * alpha**2))
s_chi = c0 * sqrt(d) * N0 ** (1 / d)
tau0 = sqrt(d / (2 * pi)) * s_chi
# (top rank, log2 modulus, low bits dropped from top rows, from bottom rows) for A and A'
KEY = dict(k1=45, lq1=47, drop1=(13, 21), k2=37, lq2=38.4, drop2=(7, 13))
K_OUT, K_IN, SLACK = 34, 66, 1.15


def nibbles(bits):
    """Number of centered base-16 digits of a uniform centered value, and the sum of their second moments."""
    full, top = divmod(bits, 4)
    return full + (top > 0), 21.5 * full + (4**top / 12 + 0.25 if top else 0)


def parts(key=KEY):
    """For the six parts of one canonical opening: the number of cells and their mean square."""
    (a, b), (a2, b2) = key['drop1'], key['drop2']
    nt, st = nibbles(ceil(key['lq1']) - a)
    nb, sb = nibbles(ceil(key['lq1']) - b)
    cols = key['k1'] * nt + t * nb
    return {
        'z': (m * d, (332**2 + 2) / 12),
        'l_top': (key['k1'] * d, 4**a / 12),
        'l_bot': (t * d, 4**b / 12),
        't': (cols * d, (key['k1'] * st + t * sb) / cols),
        'l2_top': (key['k2'] * d, 4**a2 / 12),
        'l2_bot': (t * d, 4**b2 / 12),
    }


def bounds(columns, challenge_norm, key=KEY):
    return {p: SLACK * challenge_norm * sqrt(columns * cells * ms) for p, (cells, ms) in parts(key).items()}


def op_threshold(width, variance, bits):
    """A bound on the spectral norm, at all 32 places, of a t by width matrix over R whose cells are independent and
    subgaussian with the given variance proxy. It fails with probability at most 2^-bits / 4. For a unit vector x in C^t,
    |x* M_v|^2 is a quadratic form with 2*width eigenvalues d/2, so Lemma 3 applies with mu = 1/(2 width); then take a
    union bound over a net of (1 + 2/eps)^(2t) points, which loses the factor 1/(1 - eps)."""
    best = None
    for i in range(1, 300):
        eps = i / 1000
        x = bits * log(2) + log(4 * 32) + 2 * t * log(1 + 2 / eps)
        mu = 1 / (2 * width)
        o = sqrt(variance * d * width * (1 + 2 * sqrt(mu * x) + 2 * mu * x)) / (1 - eps)
        best = o if best is None else min(best, o)
    return best


def radius(columns, challenge_norm, bits, key=KEY):
    B = bounds(columns, challenge_norm, key)
    o1, o2 = op_threshold(m, 1.25, bits), op_threshold(key['k1'], 1, bits)
    o3, o4 = op_threshold(parts(key)['t'][0] // d, 1.25, bits), op_threshold(key['k2'], 1, bits)
    return (
        (o1 * B['z'] + o2 * B['l_top'] + B['l_bot']) / 2 ** key['lq1']
        + (o3 * B['t'] + o4 * B['l2_top'] + B['l2_bot']) / 2 ** key['lq2']
    ), (o1, o2, o3, o4)


def commitment_bits(key=KEY):
    return d * (key['k2'] * (ceil(key['lq2']) - key['drop2'][0]) + t * (ceil(key['lq2']) - key['drop2'][1]))


def name_chain(bits):
    """Three SIS stages modulo 2^16: base-16 digits, then bits, then bits. Returns (output bits, norm, block) for each."""
    out, cells, spread = [], ceil(bits / 4), 15
    for _ in range(3):
        norm, h = spread * sqrt(cells), 64
        while sis_block_l2(h, cells, 2**16, norm) < 638:
            h += 4
        out.append((16 * h, norm, sis_block_l2(h, cells, 2**16, norm)))
        cells, spread = 16 * h, 1
    return out


def sampler_slack():
    """Each coefficient of rho is read from a table of 16-bit probabilities, rounded down; unused 16-bit strings are skipped."""
    w = [exp(-pi * x * x / s_chi**2) for x in range(-200, 201)]
    kept = sum(floor(65536 * v / sum(w)) for v in w) / 65536
    return -K_IN * d * log2(kept)


def section_c():
    print('== Section C.1: constants')
    eps = 1 / (1 - (c0 * sqrt(2 * pi * e) * exp(-pi * c0**2)) ** d)
    print('  |C| = 2^%.2f; 1 + epsilon = %.4f, to the power 66 = %.3f' % (log2(C_SIZE), eps, eps**66))
    p = 332**32 + 1
    for name, sig, NJ in (('gR', 0.922 * sqrt(2 * pi / 256), 2 * log2(p)), ('a prime', 8 * c0 / sqrt(332), log2(p))):
        count = pi * 0.922**2 / sig**2 * log2(e) + t * (d * log2(sig) + NJ + log2(eps)) + (1 - t) * NJ
        print('  Lemma 11, denominator %s: expected short points at most 2^%.2f' % (name, count))
    hermite = log2(2 / pi) / 2 + lgamma(2 + d / 2) / d / log(2)
    print("  Blichfeldt: sqrt(gamma_64) <= 2^%.4f, 0.922 over it = 2^%.4f" % (hermite, log2(0.922) - hermite))
    print('== Section E.2: the seal')
    print(
        '  N0 = 2^%.1f, s = %.1f, tau0 = %.1f, (y e^(1-y))^(d/2) = 2^%.1f'
        % (log2(N0), s_chi, tau0, d / 2 * log2(y * exp(1 - y)))
    )
    ri_max, ro_max = mu0 / (2 * N0 ** (2 / d) * sqrt(1 + alpha**2 * y)), mu0 / (8 * c_norm)
    ro_max = min(ro_max, (mu0 - 4 * c_norm * ri_max) / (4 * sqrt(y) * tau0))
    print('  the three conditions hold for r_i < 2^%.2f and r_o < 2^%.2f' % (log2(ri_max), log2(ro_max)))
    cols = parts()['t'][0] // d
    print(
        "  A: LWE block %d; A' (%d columns): LWE block %d"
        % (lwe_block(KEY['k1'] * d, 8192, 2 ** KEY['lq1'], 1), cols, lwe_block(KEY['k2'] * d, 8192, 2 ** KEY['lq2'], 1))
    )
    print("  C' has %d bits; key A: %.0f MB at 6 bytes a cell" % (commitment_bits(), (KEY['k1'] + t) * m * d * 6e-6))
    for side, k, c in (('out', K_OUT, c_norm), ('in', K_IN, tau0)):
        print('  %s bounds (log2): ' % side + ', '.join('%s %.2f' % (a, log2(b)) for a, b in bounds(k, c).items()))
    for bits in 60, 128:
        ri, o = radius(K_IN, tau0, bits)
        ro, _ = radius(K_OUT, c_norm, bits)
        print(
            '  theta = 2^-%d: o1..o4 = %.0f %.0f %.0f %.0f, r_i = 2^%.2f, r_o = 2^%.2f, conditions hold: %s'
            % (bits, *o, log2(ri), log2(ro), ri < ri_max and ro < ro_max)
        )
    other = dict(KEY, drop2=(7, 14))
    print(
        "  dropping 14 bits from the bottom rows of C' instead: r_i = 2^%.2f at theta = 2^-128"
        % log2(radius(K_IN, tau0, 128, other)[0])
    )
    print('  name chain: ' + '; '.join('%d bits, norm %.0f, block %d' % s for s in name_chain(commitment_bits())))
    w, g = sampler_slack(), 12
    err = 2.0**-g * (2 / C_SIZE + 2.3 * 2**w / P) + 2.0 ** (16 - 193)
    print('  sampler slack w = %.2f; epsilon = 2^%.2f with g = 12 and 2^16 records' % (w, log2(err)))
    print(
        '  6 Q^2 epsilon reaches 1 at Q = 2^%.1f; 12 (a+1) Q^3 / 2^256 at Q = 2^%.1f for a = 16;'
        ' 6 Q^2 2^-128 at Q = 2^%.1f' % (-log2(6 * err) / 2, (256 - log2(12 * 17)) / 3, (128 - log2(6)) / 2)
    )


if __name__ == '__main__':
    section_b()
    section_c()
