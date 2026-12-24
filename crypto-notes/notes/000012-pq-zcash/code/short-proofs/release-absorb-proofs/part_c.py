"""Constants of Part C: the bound tau and the error of Theorem V, and a layout of the four-challenge merge with this test."""
import sys
from math import ceil, e, exp, log2, pi, sqrt
from pathlib import Path

import numpy as np

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import sis_block_l2

D0, D1, D2 = 134, 213, 134


def signs(n):
    """The first n Rudin-Shapiro signs."""
    return np.array([(-1) ** bin(i & (i >> 1)).count('1') for i in range(n)])


def norm(matrix):
    return sqrt(np.linalg.eigvalsh(1.0 * matrix @ matrix.T)[-1])


def row_layer(v, n):
    """The matrix of the first layer on n rows."""
    return np.array([v[t:t + n] for t in range(D0)])


def product(v, m):
    """The matrix of multiplication by the polynomial v, on inputs of length m."""
    return np.array([np.pad(v, (i, m - 1 - i)) for i in range(m)])


def shapiro_peak(n):
    """Shapiro's bound sqrt(2^(k+1)), summed over the dyadic blocks of a prefix."""
    return sum(sqrt(2 ** (k + 1)) for k in range(n.bit_length()) if n >> k & 1)


def tau(c1, c2):
    f = lambda t: sqrt(1 + 2 * sqrt(t) + 2 * t)
    return max(11.6 * (c1 + 5.8 * f(t)) * (c2 + 7.3 * f(103 - t)) for t in range(1, 104))


def challenge_bits(n, k):
    return n + D0 - 1 + 8 * (D1 + 1) + k * (D2 + 1)


print('Theorem V')
print('  computed norms, n <= 1100: c1 = %.2f, c2 = %.2f'
      % (norm(row_layer(signs(1100 + D0 - 1), 1100)) / 2, norm(product(signs(D1), 2 * D0)) / 2))
print("  Shapiro's bound, n <= 1360: c1 = %.2f, c2 = %.2f"
      % (max(map(shapiro_peak, range(1360 + D0))) / 2, shapiro_peak(D1) / 2))
for c in (31, 13), (54, 18.7):
    print('  (c1, c2) = %s: log2(tau / S) = %.2f' % (c, log2(tau(*c))))
assert all(shapiro_peak(length) <= (2 + sqrt(2)) * sqrt(length) for length in range(2 ** 16 + D0))
for rows in 4096, 2 ** 16:
    print('  n <= %d, c1 = 1.71 sqrt(n + 133): log2(tau / S) = %.2f' % (rows, log2(tau(1.71 * sqrt(rows + D0 - 1), 18.7))))
print('  log2 of the union over the grid: %.2f' % log2(104 * exp(-102)))
print('  log2 of the total error: %.2f' % log2(2.0 ** -D0 + 2.0 ** -D2 + 1.5 ** D2 * 2.0 ** -D1 / 2 + 2.0 ** -140))
n, k = 390, 10
print('  challenge bits at n = %d, k = %d: %d, against %d for the two-layer test'
      % (n, k, challenge_bits(n, k), 4 * k * (D1 + 1) + D1 + n * (D2 + 1) + D2))
print('  outputs: %d, against %d' % (8 * (2 * D0 + D1 + D2 - 2), 4 * (D1 + D2 - 2 + 8)))

# The layout of Section F of the four-challenge merge (recursion/four-coin-merge-node/layout.py), with the longer y.
print("Theorem W': a layout")
q, Theta, gamma = 2 ** 40 + 141, 14, 72
n1, n2, k, base, P, b, blocks, rank = 16, 27, 10, 32, 8, 21, 12, 6
n = n1 * n2
N = 128 * n
packed = lambda values: ceil(values / 32)
outputs = 8 * (2 * D0 + D1 + D2 - 2)
y_rows = ceil(outputs / 128)
masked = rank * k + packed(3 * (n1 + 3) + 1) + packed(3 * n2 + 1) + 2 * k
low, top = 3 * y_rows + 4 * blocks + 2, y_rows + blocks
first = n - P
second = P * masked - first
payload, tops, bits9, bits10 = 3, 4, 9, 16
assert second + low <= n and 2 * top <= tops * n2 and payload + tops + bits9 == n1 and bits10 == n1
assert (bits9 + bits10) * n2 >= 2 * (320 + 9)
print('  n = %d; cells: %d masked, %d low, %d top; payload %d bits; challenge bits %d'
      % (n, P * masked, low, top, 128 * n2 * payload, challenge_bits(n, k)))
print('  other bits from the oracle: masks %d, block weights %d' % (40 * 128 * masked, 40 * 64 * blocks))
bit_blocks = [128 * n2 * s for s in (payload, bits9, bits10)]

# Mean energy of y over the energy of the columns, for the worst columns: each layer adds its variance and its mean.
c1 = norm(row_layer(signs(n + D0 - 1), n)) / 2
c2 = norm(product(signs(D1), 2 * D0)) / 2
c3 = norm(product(signs(D2), 2 * D0 + D1 - 1)) / 2
gain = (D0 / 4 + c1 ** 2) * (D1 / 4 + c2 ** 2) * (D2 / 4 + c3 ** 2)
print('  c1, c2, c3 = %.2f, %.2f, %.2f; log2 of the gain in energy %.2f' % (c1, c2, c3, log2(gain)))

S0 = 100 * N
Sa = ceil(128 * (1.05 * 85.5 * first + 17 ** 2 * P))
Sb = ceil(128 * (1.05 * 85.5 * second + 16 ** 2 * low))
S1 = St = 0
while True:
    digits = 2 * [S0, S1, Sa, Sb] + [St]
    energy = sum(digits) + sum(bit_blocks)
    beta_h = sqrt(45 * energy)
    y_bar = sqrt(2.5 * gain * energy)
    h_bar = 8 * sqrt(sum(s * s for s in digits + bit_blocks))
    carry = lambda rows: 16 / 31 * sqrt(128 * rows)
    new = (ceil(((beta_h + sqrt(S0)) / b) ** 2),
           ceil(2 * ((y_bar / base ** 3 + carry(y_rows)) ** 2 + (h_bar / base ** 4 + carry(blocks)) ** 2)))
    if new == (S1, St):
        break
    S1, St = new
beta = sqrt(S0) + b * sqrt(S1)
recomposed = lambda planes: sum(base ** i for i in range(planes - 1)) * sqrt(Sb) + base ** (planes - 1) * sqrt(St)
eta, H = recomposed(4), recomposed(5)
S = sqrt(max(S0, S1, Sa, Sb, St + bit_blocks[0] + bit_blocks[1], bit_blocks[2]))
assert max(digits + bit_blocks) < 2 ** 24
for name, x in (('beta', beta), ('S', S), ('S_t', sqrt(St)), ('eta', eta), ('H', H), ('tau', 2 ** 16.7 * S),
                ('(W1′)', 12 * gamma * (eta + 2 ** 16.7 * S) + 2 * beta * sqrt(n)),
                ('(W2)', 48 * Theta * H + 2 * (4 * beta + 2 * Theta * sqrt(N)) ** 2),
                ('(W3)', H + 2 ** 24), ('8 Theta beta', 8 * Theta * beta), ('2 S_c', 2 * sqrt(Sa + Sb + St))):
    print('  log2 %-12s %.2f' % (name, log2(x)))
gauss = lambda count, variance: count * log2(2 * pi * e * variance) / 16
z, y, h = gauss(N, beta_h ** 2 / N), gauss(outputs, y_bar ** 2 / outputs), gauss(64 * blocks, h_bar ** 2 / (128 * blocks))
print('  bytes at the caps: masked %d, z %.0f, y %.0f, h %.0f, total %.0f' % (640 * masked, z, y, h, 640 * masked + z + y + h))
print('  core-SVP block sizes: A at rank 6 %d, A_1 at rank 2 %d'
      % (sis_block_l2(128 * rank, N, q, 8 * Theta * beta),
         sis_block_l2(256, 128 * (P * masked + low + top), q, 2 * sqrt(Sa + Sb + St))))
