#!/usr/bin/env python3
"""The conditions and statistical terms of Theorems 1 and 2, at the prototype's parameters."""

import cmath
import sys
from math import ceil, exp, floor, log, log2, pi, sqrt

sys.dont_write_bytecode = True
import blake3_cells

d, p, C, G, l, r2, r3 = 8192, 65537, 262139, 256, 5, 11, 6
q0, q1, q2, Q3 = 782500436525057, 782500443652097, 782500449189889, 2147483137
q, Q2, Bg, Be, Bt = q0 * q1 * q2, q0, 2**30, 2**16, 2**37
n4, m_salt, M_salt = (r3 + 1) * G * 18, 12 * (r2 + 1), 2000
Delta_X, Delta_v, c_bar = 2**12 * q0, 2**30 * q0, C * sqrt(G / 12)
dev1, dev_salt = 6.5, 96000  # widths over sqrt(2 pi)
b_bar, b2, b3, b_salt = 2**41.35, 0.30 * 2**12 * sqrt(3 * d * G), 15.8, 1.03 * dev_salt * sqrt(m_salt * G)
B, B1, B2, B3, K, eta_T = 16, 4, 3.38, 35.4, 2**23, 2.95
gamma_T, gamma_Z = 2**8.41, 319
v3, v8 = 2 / 3, 8.02**2 / (2 * pi)  # subgaussian parameters of chi_3 and chi_8


def gamma(m, bits):
    """The gamma >= 1 at which the tail bound of Lemma 2(iii), with exponent m, is 2^-bits."""
    lo, hi = 1, 100
    for _ in range(60):
        g = (lo + hi) / 2
        lo, hi = (g, hi) if m * (log(g) + (1 - g * g) / 2) > -bits * log(2) else (lo, g)
    return hi


def norm(v, n, bits=128):
    """Lemma 2(iii) for n coefficients."""
    return gamma(n, bits) * sqrt(v * n)


def op_norm(v, m, n, bits=128):
    """Lemma 2(v) for m elements of R_n."""
    return gamma(2 * m, bits + log2(n / 2)) * sqrt(v * m * n)


def trapdoor(rows, n, r, kappa):
    """The bound on gamma_E of Lemma 5, failing with probability 2^-128."""

    def bound(e0):
        g = gamma(n * sum(rows) / max(rows), 128 + log2(r) + kappa * log2(1 + 2 / e0))
        return sqrt(g * g * n * sum(rows) + 1) / (1 - e0)

    return min(bound(2**-i) for i in range(1, 20))


def log2_smoothing(x, m):
    """An upper bound on log2 of theta(x)^m - 1, when that is below -5: theta(x) - 1 <= 2y / (1 - y) for y = exp(-pi x^2),
    and (1 + e)^m - 1 <= 1.02 m e when m e <= 1/32."""
    return log2(1.02 * 2 * m / (1 - exp(-pi * x * x))) - pi * x * x / log(2)


def fft(x):
    if len(x) == 1:
        return x
    even, odd = fft(x[::2]), fft(x[1::2])
    odd = [cmath.exp(2j * pi * i / len(x)) * y for i, y in enumerate(odd)]
    return [e + o for e, o in zip(even, odd)] + [e - o for e, o in zip(even, odd)]


def slot_norm(power):
    """The spectral norm of the matrix (power[e j mod 2d]), for odd e modulo 2d and 0 <= j < d.

    The columns j = 2^t j' with j' odd span the characters of conductor M = 2d / 2^t, so different t are orthogonal.
    For one t the block is a convolution on the units modulo M, which are the +-5^i, with half of its columns
    dropped (they are the negatives of the others) and each row repeated 2^t times."""
    best, t = sqrt(d), 0  # the column j = 0
    while 2 * d >> t >= 4:
        M = 2 * d >> t
        plus, minus = ([power[(s * pow(5, i, M) % M) << t] for i in range(M // 4)] for s in (1, -1))
        for s in 1, -1:
            best = max(best, sqrt(2**t / 2) * max(map(abs, fft([x + s * y for x, y in zip(plus, minus)]))))
        t += 1
    return best


def check(name, small, large):
    print('  %-34s %7.2f < %7.2f  %s' % (name, log2(small), log2(large), 'ok' if small < large else 'FAILS'))


a = B / C
D, r0, theta, t0 = 2.6 / a, sqrt(log(101 / a) / pi), 1 / (0.39 * a * K - 1), log(10 / a)
Omega = 1.1 * sqrt(1 + 2 * sqrt(t0) + 2 * t0) * C / (B1 * sqrt(2 * pi))
s_T = 1.1 * eta_T * max(sqrt(Bt**2 + 1), q / Bt ** (l - 2)) * gamma_T
log2_eps_salt = log2_smoothing(dev_salt * sqrt(2 * pi) / (sqrt(1025) * gamma_Z), m_salt * G)
# Every row of the slot matrix holds the same entries, up to order and sign.
root = pow(3, (p - 1) // (2 * d), p)
power = [(pow(root, i, p) + p // 2) % p - p // 2 for i in range(2 * d)]
N_row, N_spectral = sqrt(sum(x * x for x in power[:d])), slot_norm(power)
# In Game 7 the 17 errors for one entry of S_2 share that entry, through the roundings phi.
phi2 = sum((Q3 * 3 ** (i - 17) - round(Q3 * 3 ** (i - 17))) ** 2 for i in range(17))
trace3, top3 = r2 * (17 * v8 + phi2 * v3), v8 + phi2 * v3
e3 = gamma(2 * trace3 / top3, 128 + log2(G / 2)) * sqrt(trace3 * G)
s3 = sqrt(2 * r3 * G / 3 + sqrt(64 * r3 * G * log(2)))  # Hoeffding

print(
    'D %.1f, theta 2^%.2f, Omega 2^%.2f, gamma_T 2^%.2f, s_T 2^%.2f, beta_S %.1f'
    % (
        D,
        log2(theta),
        log2(Omega),
        log2(gamma_T),
        log2(s_T),
        sqrt(G * (B / sqrt(12) + B1 + B2 + B3 + 0.5) ** 2 + n4 + 1),
    )
)
print(
    'gamma_Z %.0f, eps_sigma 2^%.0f, (S2) fails with probability 2^%.1f' % (gamma_Z, log2_eps_salt, log2(G / (Q2 - 1)))
)
print(
    '(o) ranges %s, smoothing term 2^%.1f'
    % (
        (
            'ok'
            if 2**-22 <= a < 0.5
            and p > D
            and 4 * D <= K <= C / (4 * a)
            and b_bar <= q2 / 2
            and log2_smoothing(eta_T, 4 * (l + 1) * d) <= -10
            and G / (Q2 - 1) < 2**-10
            else 'FAIL'
        ),
        log2_smoothing(eta_T, 4 * (l + 1) * d),
    )
)
print(
    'slot matrix: row norm %.3f and spectral norm %.3f, in units of p sqrt(d / 12)'
    % (N_row / (p * sqrt(d / 12)), N_spectral / (p * sqrt(d / 12)))
)
print('Inequalities and lists are in base-2 logarithms, unless marked.')
check('Lemma 5 against gamma_T', trapdoor([v8, v3], d, 1, l - 1), gamma_T)
check('Lemma 5 against gamma_Z', trapdoor([v8] * 2 * (r2 + 1), G, r2 + 1, 10), gamma_Z)

# The four sizes of the prototype, then the 826 calls of a payment with its signature checks. At that fifth size
# Gamma_2 and Gamma_3 are extrapolated, not sampled, and they enter only eta_* and M_0.
sizes = {}
for k, n_star, n_L, log2_Gamma2, log2_Gamma3 in (
    (19, 17, 4, 76.3, 75.3),
    (43, 41, 21, 77.4, 76.1),
    (63, 61, 24, 77.9, 76.5),
    (386, 384, 19, 80.3, 78.5),
    (*blake3_cells.shape(826), 82.4, 80.5),
):
    # Deviations, rounding steps and the verifier's bounds, as params() in ring.h sets them.
    rows = {'w': k, 'e': 2 * l, '*': n_star, 'L': n_L}
    dev = {
        'w': p * dev1 * c_bar,
        'e': dev1 * c_bar,
        '*': 128 * c_bar * 1.06 * Bg / sqrt(12) * 42.4 * d * sqrt(8.3 * n_star * d),
        'L': 1024 * c_bar * 1.06 * 6.51 * p * p / 12 * d * sqrt(k),
    }
    Delta = {
        'w': 2**48,
        'e': 2**28,
        '*': q0 * 2 ** floor(log2(dev['*'] * 128 / q0)),
        'L': q0 * 2 ** round(log2(dev['L'] * 128 / q0)),
    }
    b = {'s': 1.05 * sqrt(2 * d) * dev['e']}
    b.update({x: 1.02 * sqrt(rows[x] * d * (dev[x] ** 2 + Delta[x] ** 2 / 12)) for x in rows})
    U = {x: q / ((3.28 if x == 'L' else 2.1) * b[x] * Omega) for x in b}
    Th, U_h = {x: theta * q / U[x] for x in b}, min(U['s'], U['e'])
    n_v, n_1 = 3 * (k + l) + 5, k + 12 * l + n_star + n_L
    L_row = sqrt(ceil(k / n_L)) * p / 2  # L has one entry per column, so this also bounds its spectral norm
    # The entries of a row of L lie in different wires, so the rows of N that they combine are orthogonal.

    print('\n%d cells' % (k * d))
    print(
        '  deviations of s_*, s_L: %.1f %.1f; Delta_*, Delta_L: %.1f %.1f; b_x: %s'
        % (
            log2(dev['*']),
            log2(dev['L']),
            log2(Delta['*']),
            log2(Delta['L']),
            ' '.join('%.1f' % log2(x) for x in b.values()),
        )
    )
    check(
        '(a) product rows',
        Th['w'] ** 2 + D * Th['w'] + p * sqrt(l) * d * Bg * Th['e'] * Th['s'] / 4 + D * p * Th['*'],
        q,
    )
    check('(a) linear rows', L_row * N_row * Th['w'] + D * p + p * Th['L'], q)
    check('(b) 2 K r_0 against least U_x', 2 * K * r0, min(U.values()))
    check('(b) 2 K r_0 s_T against U_h', 2 * K * r0 * s_T, U_h)
    check('(b) 2.2 s_T b against U_h', 2.2 * s_T * b_bar, U_h)
    check(
        '(c)',
        Delta_v * sqrt(d) * (1 + op_norm(v3, 1, d)) / 2 + op_norm(v8, n_v, d) * sqrt(n_v * d) * q2 / 2,
        U['s'] / 23,
    )

    def hi(step):
        return q / (2 * step) + 1

    x_bar = sqrt(
        d
        * (
            sum(rows[x] * hi(Delta[x]) ** 2 for x in 'w*L')
            + 2 * l * ((Be / 2) ** 2 + hi(Be * Delta['e']) ** 2)
            + 8 * l * hi(Delta_X) ** 2
        )
    )
    terms = [
        C * t
        for t in (
            (norm(s_T**2 / (2 * pi), 8 * l * d, 129) * Delta_X * sqrt(2 * l * d) + norm(v8, n_1 * d) * x_bar) / q,
            d / 2**37,
            1 / (2 * Q2),
            ((op_norm(v8, 3 * d, G) + sqrt(3 * d) / 2) * b2 + op_norm(v8, m_salt, G) * b_salt) / (Q2 * sqrt(G)),
            op_norm(v3, r2, G) * sqrt(r2) / (2 * 3**17),
            (0.5 + e3 * sqrt(17 * r2)) / Q3,
        )
    ]
    print(
        '  (d), not in logarithms: %s = %.2f against B_2 = %.2f; last rounding %.2f against B_3 = %.1f  %s'
        % (
            ' + '.join('%.2f' % t for t in terms),
            sum(terms),
            B2,
            b3 * s3 / sqrt(G),
            B3,
            'ok' if sum(terms) <= B2 and b3 * s3 <= B3 * sqrt(G) else 'FAILS',
        )
    )

    # Lemma 11 and condition (z). Gamma_1 is 1.01 times the mean for uniform digits.
    Gamma1 = 1.01 * n_star * d * ((l - 1) * Bg**2 + (q / Bg ** (l - 1)) ** 2) / 12
    v = dev1**2
    phi_bar = p * norm(v, d, 131 + log2(2 * k))
    Tr_star = 2 * v * d * d * Gamma1 * gamma(2 * d * Gamma1 / 2**log2_Gamma2, 131) ** 2
    Tr_L = k * d * (p / 2 * N_row) ** 2
    eta_star = (
        gamma(Tr_star / (2**log2_Gamma3 * op_norm(v, 2, d, 131) ** 2), 131) * sqrt(v * Tr_star)
        + sqrt(n_star) * (sqrt(d) * phi_bar**2 + phi_bar) / p
    )
    eta_L = gamma(Tr_L / (L_row * N_spectral) ** 2, 131) * sqrt(v * Tr_L) + sqrt(n_L * d) / 2
    omega = c_bar * sqrt(((eta_star / dev['*']) ** 2 + (eta_L / dev['L']) ** 2) / (2 * pi))
    M0 = exp(pi * (2 * sqrt(128 * log(2) / pi) * omega + omega**2))
    eps1 = 2 ** log2_smoothing(dev1 * sqrt(2 * pi / 8), 1)
    assert (2 + sum(rows.values())) * d <= 2**100 and 2 * (k + 2 * l + 2) * d * eps1 <= 0.5
    xi1 = 2 * M_salt * 2**log2_eps_salt + 6 * 2**-131 + 2**-128 + 3 * (k + 2 * l + 2) * d * eps1
    print(
        '  Gamma: %.1f %.1f %.1f; eta_*, eta_L: %.1f %.1f; xi_1: %.1f; 1/M_0, not in logarithms: %.2f'
        % (log2(Gamma1), log2_Gamma2, log2_Gamma3, log2(eta_star), log2(eta_L), log2(xi1), 1 / M0)
    )

    K2_bits = (r2 + 1) * 3 * d * G * log2(Q2)
    bits = (
        (k + l + 2 * (3 * l + n_v + n_1)) * d * log2(q)
        + K2_bits
        + (r2 + 1) * m_salt * G * log2(Q2)
        + (r3 + 1) * 17 * r2 * G * log2(Q3)
        + G * (n4 + 1) * log2(C)
    )
    print(
        '  string %.2f GB, of which K_2 is %.0f MB; ciphertexts %.1f MB'
        % (bits / 8e9, K2_bits / 8e6, (k + 2 * l) * d * log2(q) / 8e6)
    )
    print(
        '  coefficients: 2^%.1f of masks per attempt, 2^%.1f recomputed by Verify'
        % (log2(G * d * (2 + sum(rows.values()))), log2(G * d * (sum(rows.values()) + 8 * l)))
    )
    sizes[k] = L_row, Tr_L, sum(rows.values()), (k + 2 * l) * d * log2(q) / 8e6, M0

# The conditions see L only through three norms of L N. For chains of BLAKE3 calls these are below the values assumed.
row, column, spectral = blake3_cells.norms()
for calls in 166, 826:
    shape = blake3_cells.shape(calls)
    k = shape[0]
    L_row, Tr_L = sizes[k][:2]
    print('\nThe matrix L of blake3_cells.py, shape %s, against the size of %d cells' % (shape, k * d))
    check('largest row norm of L N', row * N_spectral, L_row * N_row)
    check('Frobenius norm of L N', sqrt(k * d) * column * N_spectral, sqrt(Tr_L))
    check('spectral norm of L N', spectral * N_spectral, L_row * N_spectral)

# The fifth size, scaled by rows from honest.out at the fourth: responses and salt of 13.13 and 0.09 MB at every size,
# hints of 12.13 MB, and an attempt of 71.9 s, of which about 2 s do not grow with the relation.
ratio, ciphertexts, M0 = sizes[k][2] / sizes[386][2], *sizes[k][3:]
print(
    '\nEstimate for %d cells: proof %.0f MB, of which hints are %.0f MB; proving %.0f s'
    % (k * d, ciphertexts + 13.13 + 0.09 + 12.13 * ratio, 12.13 * ratio, (69.9 * ratio + 2) * M0)
)
