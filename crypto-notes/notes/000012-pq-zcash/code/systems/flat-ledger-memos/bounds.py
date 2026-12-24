#!/usr/bin/env python3
# The bounds of Theorems A', B', B'', 5 and Lemmas N and 3 at the base ledger's parameters for two inputs, with ideal
# oracles and Q = T.
# The terms euf, cca and pir are assumptions on the signature, the KEM and the private lookups, and are left out of the
# sums.
import os, sys
from math import exp, factorial, lgamma, log, log2

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path[:0] = [HERE + '/../flat-ledger-theorems-details/sizing', HERE + '/../../wallets/file-keeping-wallet']
import payment_proof as base
import lookup_cost as lc

ERRORS = base.six(29, 2, 8, 128)['eps']
ERRORS[3] = min(ERRORS[3], 128 - log2(5 * 127))
GRIND, DIGEST, OMEGA, TYPES = [19, 18, 18, 18, 18, 20], 52, 57, 2**10
work = lambda bits: 2 ** ((bits - 1) / 2)  # work factor for collisions
W_STAR, W_NAME, W_DIGEST = work(8 * OMEGA), work(254), work(8 * DIGEST)
eps0 = lambda T: base.eps0(ERRORS, GRIND, [DIGEST] * 6, OMEGA, 65536, 116, 'L', T)
prf = lambda T: 1.5 * T * T * 2.0**-256 + T * T * 2.0**-511
COR = {512: 2**-138.8, 768: 2**-164.8, 1024: 2**-174.8}  # FIPS 203


def load(bits):
    "least k such that, among 2^bits bins with mean load at most 1, none holds k balls except with probability 2^-128"
    k = 1
    while bits - lgamma(k + 1) / log(2) > -128:
        k += 1
    return k


# the key's 32-byte seed of the matrix is a hash of the 32-byte seed of the key
KM = load(256) * 2.0**-256
# for fixed randomness the ciphertext is injective in the 32-byte message; union over keys and ciphertexts
SM = load(8 * (1184 + 1088)) * 2.0**-256


def safety(T, U=2**30, J=2**30):
    return eps0(T) + 2**18 * U * U * J * COR[768] + 6 * TYPES * T / W_DIGEST + 2 * T * T * 2.0**-256


def lemma_n(T):
    return eps0(T) + 6 * prf(T) + T * T * (2.0 ** (2 - 8 * DIGEST) + 2.0**-252)


def privacy(T, Np=2**38, Nc=2**38, Na=2**32):
    delta = 7 * prf(T) + Nc * Nc * (COR[768] + SM) + Nc * Na * 2.0**-90 + Nc * 2.0**-64 + T / W_NAME + T * T * 2.0**-252
    eps = (
        eps0(T)
        + 2 * prf(T)
        + 5 * T / W_STAR
        + 6 * T / W_NAME
        + T * T * (2.0 ** (2 - 8 * DIGEST) + 2.0**-254)
        + T * Nc * KM
        + Np * 2.0**-56
    )
    return delta + eps


def believed(T):
    return privacy(T) + 2 * T / W_STAR + T * 2.0**-256


def lemma_3(T, Nw=2**37):
    return safety(T) + lemma_n(T) + 2**39 * Nw * (T / W_STAR + 2.0**-96)


def level(f, target):
    "the largest log2 T, in tenths, at which f(T) <= target"
    t = [x for x in range(400, 1300) if f(2.0 ** (x / 10)) <= target]
    return '%.1f' % (max(t) / 10) if t else 'none'


print('log2 T at which the bound reaches 1/2, 2^-10, 2^-20')
for name, f in (
    ('eps0', eps0),
    ("Theorem A', seven events", safety),
    ('Lemma N', lemma_n),
    ("Theorem B'", privacy),
    ("Theorem B''", believed),
    ('Lemma 3', lemma_3),
):
    print('  %-26s' % name, *[level(f, x) for x in (0.5, 2**-10, 2**-20)])
print('log2 of km, sm for ML-KEM-768 with ideal hashes: %.1f, %.1f' % (log2(KM), log2(SM)))
print(
    'log2 of T Nc km at T = 2^112, and of Nc^2 sm, Nc^2 cor, at Nc = 2^38: %.1f, %.1f, %.1f'
    % (150 + log2(KM), 76 + log2(SM), 76 + log2(COR[768]))
)
# Theorem 6 of ePrint 2024/843 has a term (6q + 14) delta for one ML-KEM-768 key, in a distance from 1/2. A difference
# of probabilities doubles it, and cca multiplies it by up to Nc^2 / 4.
print(
    'log2 q at which (Nc^2 / 4) 2 (6q + 14) cor reaches 1/2, at Nc = 2^38: %.1f'
    % log2((0.5 / (2.0**74 * 2 * COR[768]) - 14) / 6)
)
print("log2 of the KEM term of Theorem A' at U = J = 2^30:", {k: round(108 + log2(v), 1) for k, v in COR.items()})
print('log2 of 2^32/60!: %.1f' % (32 - lgamma(61) / log(2)))

# fh for the wallet of Section 8: a session on 1,024 blocks at ten payments a second
n, names, nullifiers, false_labels, extra, print_bits = 768000, 128, 12, 0.1, 8, 56 - 23
bucket = min(
    (8, 16, 32, 64, 128),
    key=lambda a: min(
        lc.score(lc.table(lc.f3(3 * n / a), 32 + 7 * a, round(32 + 7 * (a + 6 * a**0.5 + 4)), g, -(-names // g))[:2])
        for g in (1, 2, 4, 8, 16, 32, 64)
    ),
)
# a print that matches in the bucket, or an equal tag
false_name = bucket * 2.0**-print_bits + n * 2.0**-48
mu = false_labels + (names - nullifiers) * false_name
over = sum(exp(-mu) * mu**j / factorial(j) for j in range(extra + 1, 60))
fh = over + mu * 2.0**-24 + nullifiers * bucket * 2.0**-print_bits
print(
    'fh: mean bucket %d; log2 of more than %d false hits %.1f, of a false check %.1f, of a false nullifier %.1f; fh %.1f a session, %.1f a year of 1,096 sessions'
    % (bucket, extra, log2(over), log2(mu) - 24, log2(nullifiers * bucket) - print_bits, log2(fh), log2(1096 * fh))
)
# a miner that aims at a need it knows: each root tried moves all 3n entries of the index
aimed = bucket * 2.0**-print_bits
print(
    'a hit on a known need: log2 of roots to try %.1f, of entries to hash a root %.1f, of hashes %.1f'
    % (-log2(aimed), log2(3 * n), log2(3 * n / aimed))
)
