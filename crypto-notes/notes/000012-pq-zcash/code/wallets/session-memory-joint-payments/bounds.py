# log2 of the error terms for ideal functions and of the work at which they reach 1
from math import log2

U = NE = Q = 2.0**40  # keys, salts or seeds; encapsulations; fields of the hiding game
show = lambda name, *xs: print(name, ' '.join('%.1f' % log2(x) for x in xs))

# IND-CCA over N_e instances, if one instance has advantage T 2^-k at classical work T
show('eps_cca bound reaches 1 at T, k = 128, 192:', 2.0**128 / NE, 2.0**192 / NE)
# K3a (classical) and K5 (quantum, leading term) of the toolkit
T = 2.0**128
show('eps_prf, eps_salt, eps_coin at 2^128 classical queries:', T * U / 2.0**256 + U**2 / 2.0**257)
T = 2.0**64
show('eps_prf, eps_salt, eps_coin at 2^64 quantum queries:', 4 * T**2 * U / 2.0**256)
# collisions on 256 bits: the birthday bound, and K4c
show('eps_cr at 2^64 quantum queries:', 8 / 3 * T**3 / 2.0**256)
show('eps_cr reaches 1 at, classical and quantum:', 2.0 ** (257 / 2), (3 / 8 * 2.0**256) ** (1 / 3))
# the 128-bit check of a short form: second preimage by K2, collision by generic search
show('eps_au reaches 1 at, classical and quantum:', 2.0**128 - 1, (2.0**64 - 1) / 2)
show('two fingerprints with one short form, classical and quantum:', 2.0 ** (128 / 2), 2.0 ** (128 / 3))
# Theorem 9; failure rates as FIPS 203 estimates them
show('Q^2 2^-255 and Q^2 2^-191:', Q**2 / 2.0**255, Q**2 / 2.0**191)
show('N_e delta, ML-KEM-512, -768, -1024:', *(NE * 2.0**-d for d in (138.8, 164.8, 174.8)))
