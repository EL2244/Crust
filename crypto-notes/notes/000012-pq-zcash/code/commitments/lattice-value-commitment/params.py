#!/usr/bin/env python3
"""Sizes, statistical errors, BKZ block sizes and witness bits of the lattice value commitment."""
import sys
from fractions import Fraction
from math import ceil, e, erf, exp, lgamma, log, log2, pi, sqrt
from pathlib import Path

sys.dont_write_bytecode = True
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / 'shared'))
from lattice_size import core_svp, shape, shape_randomized

Q = 67694954581
BETA, X = 2**16, 2**23
SETS = (('smaller', 2, 11072, 7, 7.8), ('larger', 3, 16704, 15, 10.8))  # rank, m, arity, sigma
KEYS = 64  # Lemma 3 at a = 64: all but a fraction 2^-63 of keys


def log_sum(logs):
    top = max(logs)
    return top + log2(sum(2**(t - top) for t in logs))


def up(x):
    """An exponent of an upper bound, rounded up to one decimal."""
    return f'{ceil(10 * x - 1e-9) / 10 + 0:.1f}'


def leftover(out_bits, random_bits, a=0):
    """log2 of Lemma 3's bound on the distance from uniform: the mean over keys, or at a > 0 for most keys."""
    return (a + out_bits - random_bits) / 2 - 1


def binomial_mean(m, f):
    """log2 of E min(1, 2^f(W)), for W binomial (m, 1/2)."""
    return log_sum([(lgamma(m + 1) - lgamma(w + 1) - lgamma(m - w + 1)) / log(2) - m + min(0, f(w))
                    for w in range(m + 1)])


def eta(s):
    return 2 * sum(exp(-pi * s * s * t * t) for t in range(1, 5))


def block_size(rows, columns, bound):
    """Least b with delta(b)^d q^(rows/d) <= bound sqrt(d) for some d <= columns."""
    need = max((log2(bound * sqrt(d)) - rows * log2(Q) / d) / d for d in range(rows + 1, columns + 1))
    b = 50
    while log2((pi * b)**(1 / b) * b / (2 * pi * e)) / (2 * b - 2) > need:
        b += 1
    return b


def block_size_max_norm(rows, bound, columns=4000):
    """The Dilithium specification's estimate, as in lattice_size.sis_block_linf, over a shorter range of b.
    At the best b it uses fewer than 4000 columns."""
    def cost(b, profile):
        i, j, lengths = profile(Q, rows, columns - rows, b)
        d = j - i + 1
        miss = -d * log2(erf(bound * sqrt(d / 2) / exp(lengths[i]))) - i * log2(2 * bound / Q)
        return b * log2(1.5) / 2 + max(0, miss - b * log2(4 / 3) / 2)
    return min(range(600, 1300), key=lambda b: min(cost(b, shape), cost(b, shape_randomized)))


def carry_bits(arity):
    return ceil(log2(2 * 128 * (arity + 2) + 1))


def close_bits(m, arity, inputs):
    return m * ceil(log2(inputs + 1)) + 3 * carry_bits(arity)


def wrap_bound(arity, limb, carry):
    """log2 of the left side of (W)."""
    return log2((arity + 1) * limb + (BETA + 1) * carry)


def split_probability(arity, n):
    """Probability that two uniform positions among n lie in different groups."""
    groups = [min(arity, n - i) for i in range(0, n, arity)]
    return 1 - Fraction(sum(g * (g - 1) for g in groups), n * (n - 1))


def bundle_bits(m, arity, n):
    """Witness bits that n leaves and their closes add; each close has entries just wide enough for its inputs."""
    total = n * (m + 100)
    while n > arity:
        groups = [min(arity, n - i) for i in range(0, n, arity)]
        total += sum(close_bits(m, arity, g) + m + 100 for g in groups)
        n = len(groups)
    return total + close_bits(m, arity, n)


def closes(arity, n):
    """The number of closes in the tree over n leaves."""
    return 1 if n <= arity else ceil(n / arity) + closes(arity, ceil(n / arity))


def pad_bits(rows, m):
    """Looped pads: witness bits of a leaf, and of the close per leaf."""
    leaf = 3 * (m + 72) + 2 * 36 * rows  # three openings, two pads, the padded value and two links
    return leaf, m + 72 + 2 * 36 * rows


for name, rank, m, arity, sigma in SETS:
    rows = 64 * rank + 4
    L = rows * log2(Q)
    eps1 = leftover(L, m, KEYS)
    mean = binomial_mean(m, lambda w: (L - w) / 2 - 1)
    eps2 = binomial_mean(m, lambda w: (KEYS + log2(m + 1) + L - w) / 2 - 1)
    gamma = log2(6 * eta(sigma / sqrt(2)) + 12 * eta(sigma))
    tau0 = (log2(6 / (sigma * (1 - eta(sigma)) * (1 - exp(-256 * pi / sigma**2))))
            - pi * 128**2 / sigma**2 / log(2))
    close = close_bits(m, arity, arity)
    print(f'{name} set: rank {rank}, m {m}, arity {arity}, sigma {sigma}')
    print(f'  L {L:.0f} bits; commitment {ceil(36 * rows / 8)} bytes; '
          f'part sum {m // 8 + 14} to {m * ceil(log2(arity + 1)) // 8 + 14} bytes')
    delta = log_sum([eps1, eps2 + 1, gamma])
    print(f'  log2 of: eps1 {up(eps1)}, eps2 {up(eps2)} (mean over keys {up(mean)}), gamma {up(gamma)}, '
          f'delta {up(delta)} ({up(delta + 20)} for 2^20 commitments)')
    rare = binomial_mean(m, lambda w: (128 + log2(m + 1) + L - w) / 2 - 1)
    print(f'  log2 of delta: mean over keys {up(log_sum([leftover(L, m), mean + 1, gamma]))}; '
          f'for all but a fraction 2^-127 of keys {up(log_sum([leftover(L, m, 128), rare + 1, gamma]))}')
    second = (2**36 - Q) / Q
    print(f'  key {(rank + 1) * m * 36 // 8} bytes; a second 36-bit string for {100 * second:.1f}% of residues '
          f'and {100 * (1 - (1 - second)**rows):.0f}% of commitments')
    print(f'  log2 of: tau0 {up(tau0)}, g {up(binomial_mean(m, lambda w: L - w))}, 2^(L-m) {up(L - m)}')
    print(f'  log2 of the left side of (W): {up(wrap_bound(arity, X, 128 * (arity + 2)))}; with 25-bit limbs and '
          f'{carry_bits(arity)}-bit carries {up(wrap_bound(arity, 2 * X, 2**(carry_bits(arity) - 1)))}')
    print(f'  block size {block_size(64 * rank, m, arity)} by the Euclidean estimate, '
          f'{block_size_max_norm(64 * rank, arity)} by the max-norm estimate')
    tree = closes(arity, 4096)
    print(f'  half of the classical core-SVP cost: {core_svp(block_size(64 * rank, m, arity)) / 2:.0f} bits; '
          f'4096 leaves have {tree} closes, and half the log2 of their number is {log2(4096 + tree) / 2:.1f}')
    print(f'  witness bits: leaf {m + 100}, root close {close}, transfer close {close + m + 100}')
    print('  witness bits for 2, 4, 7, 49 leaves:', *(bundle_bits(m, arity, n) for n in (2, 4, 7, 49)))
    print(f'  four leaves: {4 * ceil(36 * rows / 8)} bytes of commitments; '
          f'{4 * (m + 100) + close} witness bits with a close of full width')

print(f'half of the classical core-SVP cost at block size 638: {core_svp(638) / 2:.0f} bits')
print('probability that a part of two leaves is split, at arity 7:',
      ', '.join(f'{split_probability(7, n)} at {n} leaves' for n in (8, 14, 49)))
print('block sizes by arity')
for rank, m, arities in ((1, 11072, (2, 3)), (2, 11072, (7, 12, 13, 15)), (3, 16704, (15, 16, 17))):
    print(f'  rank {rank}:', ', '.join(f'{block_size(64 * rank, m, n)} at arity {n}' for n in arities))
print('block sizes of the non-adding commitments (kernel bound 1)')
for rows, m in ((37, 1716), (47, 2076), (54, 2560)):
    print(f'  {rows} rows: {block_size(rows, m, 1)} ({block_size(rows - 1, m, 1)} with one row fewer)')

m, L = 5056, 132 * log2(Q)
print(f'narrow set: m {m}')
print(f'  log2 of: 2^(L-m) {up(L - m)}, eps1 {up(leftover(L, m, KEYS))} (mean over keys {up(leftover(L, m))}), '
      f'g {up(binomial_mean(m, lambda w: L - w))}')
print(f'  witness bits: leaf {m + 100}, root close {close_bits(m, 7, 7)}')
out = ceil(47 * log2(Q))
opening = out + 256 + 64
print(f'non-adding commitment for a trusted closer: 47 rows, {out} bits, {out + 256} random bits')
print(f'  log2 of the mean error {up(leftover(out, out + 256))}; {ceil(m - L - 256)} more bits match the narrow set')
print(f'  witness bits: leaf {opening}, close for seven {7 * opening}')

print('looped pads')
for (rows, m), (name, _, wide, arity, _) in zip(((47, 2076), (54, 2560)), SETS):
    leaf, slot = pad_bits(rows, m)
    total = lambda n: n * (leaf + slot) + n * n
    out = rows * log2(Q)
    print(f'  {rows} rows, {m} random bits: commitment {ceil(36 * rows / 8)} bytes, '
          f'{ceil(slot / 8)} bytes per leaf to the closer')
    print(f'    log2 of: eps_c {up(leftover(out, m, KEYS))}, 2^(Lc-mc) {up(out - m)}; '
          f'block size {block_size(rows, slot, 1)} on all {slot} columns')
    print(f'    witness bits: leaf {leaf}, close per leaf {slot}; for 2, 4, 7, 49 leaves:',
          *map(total, (2, 4, 7, 49)))
    print(f'    close for {arity} leaves {arity * slot + arity**2}; '
          f'products for the permutation of 256 links {rows * 256**2}')
    ratio, n = max((total(n) / bundle_bits(wide, arity, n), n) for n in range(1, 257))
    print(f'    greatest ratio to the {name} set up to 256 leaves: {ratio:.2f}, at {n} leaves')
    print(f'    matrix over Z_q: {rows * slot * 36 // 8} bytes')

print('looped pads over a ring, with the same surplus of random bits')
for (rows0, m0), (name, _, wide, arity, _), rings in zip(((47, 2076), (54, 2560)), SETS,
                                                          (((3, 16), (1, 64)), ((7, 8),))):
    for rank, degree in rings:
        rows = rank * degree
        m = ceil(m0 + (rows - rows0) * log2(Q))
        leaf, slot = pad_bits(rows, m)
        total = lambda n: n * (leaf + slot) + n * n
        ratio, n = max((total(n) / bundle_bits(wide, arity, n), n) for n in range(1, 257))
        print(f'  rank {rank} in degree {degree}: {rows} rows, {m} random bits, '
              f'block size {block_size(rows, slot, 1)}, key {ceil(slot / degree) * rows * 36 // 8} bytes')
        print('    witness bits for 2, 4, 7, 49 leaves:', *map(total, (2, 4, 7, 49)))
        print(f'    greatest ratio to the {name} set up to 256 leaves: {ratio:.3f}, at {n} leaves')
