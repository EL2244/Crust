#!/usr/bin/env python3
# The name terms of Section S2, as base-2 logarithms.
from math import log2 as lg, sqrt

N1, L, L2 = 2**13, 2**31, 2**14
L_PRIME = (sqrt(L) + sqrt(L2 * N1))**2

def ground(b):
    "Q_b / Q"
    return min(1, 2**(1 - b / 2) * (1 + 2**(-b / 4 - .5))**2)

def terms(Q, sigma, bits):
    "eps_Z for Gamma = 1 and 2^28, eps'_Z, and the bound of Lemma S2.2(a)"
    p0 = 2.0**-bits
    wallet = 64 * Q**3 * ground(18) * p0
    block = min(64 * N1 * Q**2, 80 * L_PRIME * sigma**2) * Q * ground(4) * p0
    return [lg(x) for x in (wallet, wallet * 2**28, block, (4 * Q + 64 * sigma**2 * Q) * p0)]

def show(label, rows):
    print(label)
    for head, values in rows: print('  %-8s' % head, ''.join('%7.1f' % v for v in values))

SHAPES = ((63, 63), (48, 78), (40, 86))   # log D, log T
for size in (32, 33, 34):
    show("names of %d bytes: log D, log T; eps_Z at Gamma = 1, 2^28; eps'_Z; Lemma S2.2(a)" % size,
         [('%d, %d' % (D, T), terms(2.0**T, 2**((D + T) / 2), 8 * size)) for D, T in SHAPES])
show('names of 32 bytes, with 2^61.5 honest calls in 2^55 further layers',
     [('%d, %d' % (D, T), terms(2.0**T + 2**61.5, 2**((D + T) / 2) + 2**((55 + 61.5) / 2), 256)) for D, T in SHAPES])
show("names of 32 bytes, the attacker's calls spread over 2^55 layers",
     [('55, %d' % T, terms(2.0**T, 2**((55 + T) / 2), 256)) for D, T in SHAPES[1:]])
for size in (32, 33, 34):
    print('names of %d bytes: log T at which eps_Z is 2^-10, for Gamma = 1, 2^28, 2^38:' % size,
          ', '.join('%.1f' % ((8 * size - 10 - g - 6 - lg(ground(18))) / 3) for g in (0, 28, 38)))
print("log L' = %.2f" % lg(L_PRIME))
