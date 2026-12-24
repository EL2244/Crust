#!/usr/bin/env python3
"""Bounds, sizes and bits for the four-challenge merge proof (Sections E to H)."""
import sys
from math import ceil, comb, e, log, log2, pi, sqrt
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import sis_block_l2

q, Omega = 2**40 + 141, 14
n1, n2, k, base, P, b, blocks, rank = 15, 26, 10, 32, 8, 21, 12, 6
D1, D2 = 213, 134
n = n1 * n2
N = 128 * n

print('The ring')
# Columns: the coefficients in Y of the basis of O, and of Y times that basis.
M = np.zeros((8, 8))
for shift in range(2):
    for i in range(4):
        for t in {shift + i, shift - i}:
            M[t % 8, 4 * shift + i] += 1 if t >= 0 else -1
Minv = np.linalg.inv(M)
print('  squared operator norms %.3f, %.3f' % (np.linalg.norm(M, 2)**2, np.linalg.norm(Minv, 2)**2))
rng, samples = np.random.default_rng(1), 20000
c = np.zeros((samples, 128))
c[:, :36] = rng.choice([-1, 1], (samples, 36))
c = rng.permuted(c, axis=1)
share = np.mean(abs(np.fft.fft(c * np.exp(1j * pi * np.arange(128) / 128))).max(axis=1) <= Omega)
print('  sampled share of operator norm <= 14: %.2f, so log2 |C| = %.2f' % (share, log2(comb(128, 36) * share) + 36))

print('The layout')
packed = lambda values: ceil(values / 32)
outputs = D1 + D2 - 2 + 8
masked = rank * k + packed(3 * (n1 + 3) + 1) + packed(3 * n2 + 1) + 2 * k
low, top = 3 * packed(outputs) + 4 * blocks + 2, packed(outputs) + blocks
nc = P * masked + low + top
ell = n + nc
print('  cells: %d masked, %d low, %d top; n_c = %d, ell = %d' % (P * masked, low, top, nc, ell))
bit_blocks = [128 * n2 * slices for slices in (3, 10, 15)]
first = n - P
second = P * masked - first
# Squares of the block bounds.
S0 = 100 * N
Sa = ceil(128 * (1.05 * 85.5 * first + 17**2 * P))
Sb = ceil(128 * (1.05 * 85.5 * second + 16**2 * low))
S1 = St = 0
while True:
    digits = 2 * [S0, S1, Sa, Sb] + [St]
    energy = sum(digits) + sum(bit_blocks)
    beta_h = sqrt(45 * energy)
    y_bar = sqrt(2.5 * 8.3 * 3.54 * D1 * D2 / 4 * energy)
    h_bar = 8 * sqrt(sum(s * s for s in digits + bit_blocks))
    carry = 16 / 31 * sqrt(1536)
    new = (ceil(((beta_h + sqrt(S0)) / b)**2),
           ceil(2 * ((y_bar / base**3 + carry)**2 + (h_bar / base**4 + carry)**2)))
    if new == (S1, St):
        break
    S1, St = new
beta = sqrt(S0) + b * sqrt(S1)
Sc = sqrt(Sa + Sb + St)
recomposed = lambda planes: sum(base**i for i in range(planes - 1)) * sqrt(Sb) + base**(planes - 1) * sqrt(St)
eta, H = 2 * recomposed(4), recomposed(5)
assert max(digits + bit_blocks) < 2**24
for name, x in (('beta_h', beta_h), ('beta', beta), ('S_t', sqrt(St)), ('eta', eta), ('H', H),
                ('(W1)', 72 * 160 * eta + 2 * beta),
                ('(W2)', 48 * Omega * H + 2 * (4 * beta + 2 * Omega * sqrt(N))**2),
                ('(W3)', H + 2**24), ('8 Omega beta', 8 * Omega * beta), ('2 S_c', 2 * Sc)):
    print('  log2 %-12s %.3f' % (name, log2(x)))
eps = 2**-133.59 + (3 * (n1 + 3) + 352) / q**4 + k / 2**139
print('  log2 epsilon      %.3f' % log2(eps))
residues = 128 * rank * n + 128 * 2 * nc + 8 * 9 * 1280
print('  residues in the key: %d, one of them at least 2^40 with probability 2^%.2f'
      % (residues, log2(residues * 141 / q)))

print('Core-SVP block sizes, at the chosen rank and at one less')
for name, r, degree, width, radius in (('A', rank, 128, N, 8 * Omega * beta), ('A_1', 2, 128, 128 * nc, 2 * Sc),
                                       ('A_2', 9, 8, 10240, sqrt(10240))):
    print('  %-3s rank %d: %d, %d' % (name, r, *(sis_block_l2(x * degree, width, q, radius) for x in (r, r - 1))))
print('  A at radius 2 beta, rank 4: %d, %d' % tuple(sis_block_l2(128 * x, N, q, 2 * beta) for x in (4, 3)))

print('Bytes, with z, y and the h_f at the entropy of a Gaussian')
gauss = lambda count, variance: count * log2(2 * pi * e * variance) / 16
# Typical blocks as (coefficients, mean square): uniform digits and bits, top planes near 0.
fixed = 2 * [(N, (b * b - 1) / 12), (N, 85.5), (128 * (second + low), 85.5)]
var_z = 36 * (sum(m * v for m, v in fixed) + sum(bit_blocks) / 2) / N / (1 - 2 * 36 / b**2)
typical = fixed + 2 * [(N, var_z / b**2)] + [(m, 1) for m in bit_blocks]
var_y = (Minv**2).sum() / 8 * D1 * D2 / 4 * (var_z * N / 36) / (4 * outputs)
# An honest h_f is fixed by conjugation, so it has 64 free coefficients.
for name, z, y, h in (('typical', gauss(N, var_z), gauss(4 * outputs, var_y), sum(gauss(64, m * v * v) for m, v in typical)),
                      ('at caps', gauss(N, beta_h**2 / N), gauss(4 * outputs, y_bar**2 / (4 * outputs)),
                       gauss(64 * blocks, h_bar**2 / (128 * blocks)))):
    print('  %s: masked %d, z %.0f, y %.0f, h %.0f, total %.0f' % (name, 640 * masked, z, y, h, 640 * masked + z + y + h))


def log_f_plain(L, sigma, growth, w=5):
    return log2(8 * (k + 1) * sigma * w * (growth**L - 1) // (growth - 1) + 12 * k + 11)


def with_symbols(C, Gamma, weights):
    """log2 of f and of 3 C epsilon + zeta, from the pairs (alpha, Psi) of the items."""
    zeta = max((1 + Psi) * 2.5 * (1.68 / alpha + 3)**2 for alpha, Psi in weights) / q**4
    return log2(5 * (k + 1) * Gamma + (15 * k + 12) * C), log2(3 * C * eps + zeta)


def one_path(L):
    x, weights = 1, []
    for _ in range(L):
        weights.append((x / (2 * L), x - 1))
        x *= 1 + x / (2 * L)
    return with_symbols(2, 6.72 * ell * L + 12 * ell, weights)


def whole_tree(L, nu):
    Lam = (3 + e) * L + sqrt(e * nu * L)
    bt = e / (Lam - e * L)
    # An item's size is sampled in steps of 1%, at the greatest height.
    sizes = {min(nu, round(4 * 1.01**i)) for i in range(ceil(log(nu, 1.01)))}
    weights = [((3 + bt * s) / Lam, (1 + 1 / L)**(L - 1) * (s - 4 + bt * (L - 1) * (s - 1)) / Lam) for s in sizes]
    return with_symbols(2 * (1 + sqrt(e * nu / L)), 3.36 * ell * Lam * (1 + 1.8 / L), weights)


print('Bits at level 2^186, and in brackets log2(3 C epsilon + zeta); without symbols that is %.2f' % log2(3 * eps))
bits = lambda log_f: '%.2f' % (92 - log_f / 2) if log_f < 184 else 'none'
both = lambda r: '%s [%.2f]' % (bits(r[0]), r[1])
for L in 4, 5, 6, 10, 20, 1024, 65536:
    print('  L = %-5d without symbols: path %s, all %s; with symbols: path %s, all %s'
          % (L, bits(log_f_plain(L, 1, 6)), bits(log_f_plain(L, 3, 12)), both(one_path(L)),
             both(whole_tree(L, 6 * 2**L)) if L < 368 else 'none'))  # f exceeds 2^(L/2)
for L, log_nu in (1024, 32), (65536, 32), (1024, 62):
    print('  L = %-5d and nu = 2^%d, with symbols: all %s' % (L, log_nu, both(whole_tree(L, 2**log_nu))))

print('Tensor trains at two layers and error 2^-133.59, against %d outputs and %d bits per index' % (D1 + D2 - 1, D1 + D2 + 2))
for r in 1, 2, 4, 8:
    rows = ceil(133.59 / -log2(1 / 2 + 1 / 2**(r + 1)))
    print('  internal rank %d: %d outputs, %d ternary challenges per index' % (r, rows, 2 * r * rows))
