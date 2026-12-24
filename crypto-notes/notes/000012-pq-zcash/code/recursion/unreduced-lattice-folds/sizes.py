#!/usr/bin/env python3
"""Proof sizes and core-SVP block sizes for sections C and D, from the formulas on the page.

Section C is sized for variant F, on the statement that blake3_layout.py lays out. Needs numpy and scipy."""

import os
import sys
from itertools import combinations, count
from math import ceil, e, floor, log2, pi, sqrt

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from blake3_layout import Round
from lattice_size import core_svp, lwe_block, sis_block_l2, sis_rows

# The statement, for one chain of calls. All rows but the filler have weight 1.
SHAPE = Round().shape()
U2, ELL, SELECTORS, M_PI = SHAPE['norm2'], SHAPE['shift'], SHAPE['selectors'], SHAPE['m_pi']
# The challenges. MEAN is the mean of |c(zeta)|^2 before filtering.
d, KAPPA, T, MEAN, b, RHO = 1024, 336, 46, 214, 23, 6
# The keys A, A' and B: rows, and columns that take randomness.
ROWS_A, N_A, SIGMA_A, ROWS_G, N_G, N_B = 2, 5, 16, 4, 7, 2


def stretch(k):
    """F and F_n."""
    return MEAN * (k + 3.3 * sqrt(k) + 3), (sqrt(k) + sqrt(RHO) + 1) ** 2 * 4**b / 12


def tail(n, top):
    """The largest value of h on n numbers that are at most top."""
    return top * (n + 2 * sqrt(92 * n) + 184)


def garbage_norm2(k, L, weight, groups, n_F):
    """V_e^2, when the pairs of columns own filler exponents in a fixed random order."""
    J = np.zeros((k, groups * L))
    for pair, slot in zip(combinations(range(k), 2), np.random.default_rng(1).permutation(groups * L)):
        J[list(pair), slot] = 1
    f = np.fft.rfft(J.reshape(k, groups, L), 2 * L)
    overlap = np.rint(np.fft.irfft(np.einsum('lga,iga->lia', f.conj(), f)))[:, :, 1:L]
    j = weight * (L - np.arange(1, L)) + (2**n_F - 1) * overlap
    return float(((j + 1) ** 2).sum() / 4)


def modulus_bits(rows, bound):
    """The fewest bits with bound < q and the Module-SIS block size of ML-DSA-65."""
    return next(n for n in count(floor(log2(bound)) + 1) if sis_rows(2**n, bound) <= rows * d)


def size(chains, L, delta):
    k, tags = chains * SHAPE['columns'], chains * (SHAPE['columns'] * SELECTORS - SHAPE['wires'])
    F, F_n = stretch(k)
    m = SHAPE['m'] + SELECTORS * 8 * N_B
    weight = m + SHAPE['bits']  # the rows on which J can be 1
    groups, n_F = ceil(k * (k - 1) / (2 * L)), ceil(log2(L * (weight + SHAPE['zeros']) + 1))
    support = m * L + (k - 1) * n_F
    m += groups * n_F
    Ve2 = garbage_norm2(k, L, weight, groups, n_F)
    sigma_G = 2 ** round(log2(sqrt(Ve2 / L) / k))

    V2 = {
        1: F * k * support / 4,
        3: tail(N_A * d, F) * SIGMA_A**2,
        4: F * Ve2 + tail(N_G * d, F) * sigma_G**2,
        5: F_n * Ve2 + tail(RHO * N_G * d, F_n) * sigma_G**2,
    }
    VU2 = U2 * (weight * L + (k - 1) * (4**n_F - 1) / 3)
    n_0 = ceil((2 * L + KAPPA - 2 + 2 * ELL) / L)
    n_1 = ceil((1 + log2(15 * 11 * sqrt(V2[1] * VU2 + V2[4]))) / delta)
    V2[2] = F * k * n_0 * n_1 * L * 4 ** (delta - 1)

    coeffs = {
        1: m * (L + KAPPA - 1),
        2: n_0 * n_1 * (L + KAPPA - 1),
        3: N_A * d,
        4: k * (L + KAPPA - 2) + N_G * d,
        5: RHO * (k * (L - 1) + N_G * d),
    }
    square = {j: 1.1 * 121 * V2[j] * coeffs[j] for j in V2}
    beta_A = 8 * T * sqrt(square[1] + square[2] + square[3])
    beta_G = 2 ** (b + 1) * sqrt(square[4]) + 4 * T * sqrt(square[5] / RHO)
    beta_B = sqrt(M_PI * L + 4 * N_B * d)
    q_A, q_G = modulus_bits(ROWS_A, beta_A), modulus_bits(ROWS_G, beta_G)
    q_B = next(p for p in count(floor(beta_B) + 1) if p % 8 == 5 and all(p % t for t in range(2, p)))

    # Drop as many low bits as keep the mean square of each correction below that block's V_j^2.
    low_A = floor(log2(12 * V2[3] / (ROWS_A * d * k * MEAN)) / 2)
    low_G = floor(log2(12 * min(V2[4] / MEAN, V2[5] / (RHO * 4**b / 12)) / (ROWS_G * d * k)) / 2)
    low = k * d * (ROWS_A * low_A + ROWS_G * low_G)
    entropy = {j: coeffs[j] * log2(2 * pi * e * 121 * V2[j]) / 2 for j in V2}
    bits = {
        'commitments and tags': d * (k * (ROWS_A * q_A + ROWS_G * q_G) + tags * ceil(log2(q_B))) - low,
        'z': entropy[1] + entropy[2] + entropy[3],
        "z'": entropy[4],
        'Z': entropy[5],
        'challenge and salt': k * (KAPPA * log2(2 * pi * e * MEAN / KAPPA) / 2 + b * RHO) + 256,
    }
    return dict(locals(), total=sum(bits.values()))


def best(chains, L):
    return min((size(chains, L, delta) for delta in range(3, 12)), key=lambda s: s['total'])


def admissible(k, trials=1000):
    """The share of sampled challenges that respect F and F_n, which imply the other three tests."""
    rng, (F, F_n), x = np.random.default_rng(k), stretch(k), np.arange(-12, 13)
    p = np.exp(-pi * x**2 / 4)
    good, pool = 0, np.zeros((0, d // 2))
    for _ in range(trials):
        while len(pool) < k:
            c = np.abs(np.fft.rfft(rng.choice(x, (k, KAPPA), p=p / p.sum()), 2 * d)[:, 1::2]) ** 2
            pool = np.vstack([pool, c[c.max(1) <= T * T]])
        gamma, pool = pool[:k].sum(0), pool[k:]
        n = rng.integers(-(2 ** (b - 1)), 2 ** (b - 1), (RHO, k)).astype(float)
        good += gamma.max() <= F and np.linalg.norm(n, 2) ** 2 <= F_n
    return good / trials


def section_c():
    for chains, L in (1, 257), (6, 343):
        s = best(chains, L)
        k = s['k']
        print(
            f"Section C, {chains} x {L - 1} calls: the columns hold {k * SHAPE['m'] * L / 8000:.0f} kB of cells,",
            f'the secrets {chains * (L - 1) * 32 / 1000:.0f} kB',
        )
        print(
            '  k = {k}, m = {m}, L = {L}, delta = {delta}, n_0 = {n_0}, n_1 = {n_1},'.format(**s),
            f"sigma_A' = 2^{log2(s['sigma_G']):.0f}, low bits dropped {s['low_A']} and {s['low_G']}",
        )
        print('  kB:', ', '.join(f'{name} {v / 8000:.0f}' for name, v in s['bits'].items()))
        print(f"  proof {s['total'] / 8000:.0f} kB, or {(s['total'] + s['low']) / 8000:.0f} kB with the low bits")
        print(f'  admissible {admissible(k):.2f} of 1000 challenges')
        for name, rows, message, n, q, bound, sigma in (
            ('A', ROWS_A, s['m'] + s['n_0'] * s['n_1'], N_A, 2 ** s['q_A'], s['beta_A'], SIGMA_A),
            ("A'", ROWS_G, k, N_G, 2 ** s['q_G'], s['beta_G'], s['sigma_G']),
            ('B', 1, M_PI, N_B, s['q_B'], s['beta_B'], sqrt(0.5)),
        ):
            print(
                f'  key {name}: log2 of bound {log2(bound):.2f}, of modulus {log2(q):.2f};',
                f'block size SIS {sis_block_l2(rows * d, (message + n) * d, q, bound)},',
                f'LWE {lwe_block((n - rows) * d, rows * d, q, sigma)}',
            )
        print(f"  q'' = {s['q_B']}")
        key = ROWS_A * (s['m'] + s['n_0'] * s['n_1'] + N_A - ROWS_A) * d * s['q_A']
        draws = sum(s['coeffs'].values()) + k * (N_A + N_G) * d
        print(
            f'  key A written out {key / 8e6:.0f} MB; Gaussian coefficients per attempt {draws},',
            f'log2 of their number in 16/0.98 attempts {log2(draws * 16 / 0.98):.1f}',
        )
        queries = (core_svp(638) - 1 - log2(k + 4)) / 2
        print(f'  (k+4) Q^2 is half the cost at block size 638 for log2 Q = {queries:.1f}')


def section_d():
    N, m, L, kappa, density, nu, ell = 1024, 1130, 232, 141, 0.78, 29, 32
    bound = 8 * 26 * sqrt(kappa / density * N * m * L * 420)
    print(f'Section D, {N} columns of {m * L} cells of mean square 420, pi = {density}')
    bits = next(n for n in count(floor(log2(bound)) + 1) if sis_rows(2**n, bound) <= 3 * 512)
    print(
        f'  log2 of 8 T beta {log2(bound):.2f}; three rows, {bits} bits: {3 * 512 * bits // 8} bytes,',
        f'block size SIS {sis_block_l2(3 * 512, m * 512, 2 ** bits, bound)}',
    )
    print(
        f'  bytes: sumcheck {nu * 3 * 150 / 8:.0f}, S {L * 150 / 8:.0f}, each y_j {450 / 8:.0f};',
        f'one odd 150-bit number in {150 / log2(e) / 2:.0f} is prime',
    )
    forks = (N + 1) * 2.0**-141 / density
    first = 6 * 2**-142.2 + ell * 2.0**-149
    first_ni = 6 * 2.0**-148 + 2.0**-144 + ell * 2.0**-149
    point = (140 * 3**141 + 140 * N + 231) / 2**447
    print(
        f"  log2 of (N+1) mu {log2(forks):.2f}, eps_1 {log2(first):.2f}, eps'_1 {log2(first_ni):.2f},",
        f'eps_xi {log2(point):.2f}',
    )
    print(
        f'  log2 of the error in (a) {log2(forks + first + 3 * nu * 2.0 ** -149 + point):.2f},',
        f'and in (b), over Q+1, at most {log2(forks + (nu + 2) * first_ni):.2f}',
    )
    cost = core_svp(sis_block_l2(3 * 512, m * 512, 2**bits, bound))
    term = cost - log2(N + 2)
    print(
        f'  log2 of the classical cost {cost:.1f}; the term Q tau 2^-{term:.1f} passes the error in (b)',
        f'at log2 tau = {term + log2(forks + (nu + 2) * first_ni):.1f},',
        f'and is 1/2 at log2 Q = log2 tau = {(term - 1) / 2:.1f}',
    )


if __name__ == '__main__':
    section_c()
    section_d()
