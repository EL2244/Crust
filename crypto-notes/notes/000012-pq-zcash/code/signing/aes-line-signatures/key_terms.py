# Key terms of Theorems 13 and 15 under adaptive corruption (Section A) and with many keys (Section H), in the model
# of bounds.py: inverting in time t has advantage t/2^128, or gates times depth over 2^128 for a quantum inverter.
from math import log2

p, U = 0.39, 30
sign = log2(24315 + 224 + 4160)  # hash calls of one signing pass (counts.out)
print('log hash calls of one signature %.1f' % sign)
# One game for each of 2^30 seeds: each pays 1/p for its key term and 1 for its leading oracle term, and its queries
# include the hash calls of the signatures under the other seeds.
static, adaptive = 128 - U - log2(1 / p), 128 - U - log2(1 / p + 1)
print(
    'classical, 2^30 keys: static %.1f, adaptive %.1f, adaptive void above log q %.1f'
    % (static, adaptive, adaptive - sign)
)
free = (128 - U + log2(p)) / 3
print('quantum, table reads free, 2^30 keys: %.1f, adaptive void above log q %.1f' % (free, free - sign))
# Table reads charged, 2^64 signatures for each key: (U/p) T * T * 2^8 * U * 2^64 / 2^128 reaches 1.
charged = lambda u: (128 + log2(p) - 72 - 2 * u) / 2
print('quantum, table reads charged: one key %.1f, void above log keys %.1f' % (charged(0), charged(0)))
assert abs(charged(charged(0))) < 1e-9
# The classical simulation of the signatures, 2^8 gates each.
print('simulation charged, 2^30 keys: void above log q %.1f' % (static - 8))
print('simulation of 2^64 sequential signatures: log gates times depth', 8 + 64 + 64)
print('words in a database cell: address, input, output', 1 + 12 + 4)
