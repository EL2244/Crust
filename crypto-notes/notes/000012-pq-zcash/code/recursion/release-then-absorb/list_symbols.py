#!/usr/bin/env python3
"""Bits for Theorem 9, with symbols and by nested extraction, at Q = T. The output is in list_symbols.out.

The leaves are the ten-message wallet proofs with 512-bit nodes of aggregation with outside challenges. The inner
node is that page's merge IOP for 8,192 hash calls, with ten messages and 512-bit nodes. Theorem 11 there gives its round errors.
It is checked in fewer than 4,096 calls, so it verifies two proofs of its own shape."""

import io
import os
import sys
from contextlib import redirect_stdout
from math import exp, log2

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', 'native-challenge-aggregation'))
with redirect_stdout(io.StringIO()):  # it prints its own table when loaded
    from extraction_bits import Ws, lvl, solve
from round_errors import calls, eps, lengths, levels, size as body_size, wide

SHAPE = dict(
    nb=13, rows=100, ks=[5, 8], ln=1, npub=2 << 13, lv=[(7, 11, 73, 30), (5, 10, 38, 3)], g=[0] * 7 + [20, 0, 20]
)
SYMBOL, BODY, SEAL_TIME = 24, body_size(SHAPE), 2.0**36
LENGTHS = lengths(SHAPE)  # log2 of the symbols in each message of the node
LEAF, NODE = lvl(16, wide), lvl(2, SHAPE)
LEAF_RATE, NODE_RATE = 2.0**-255 + 2.0 ** -Ws(272, 16, 512), 2.0**-254  # collisions per unit of time


def level(L, decoder, rate, T, bodies):
    """Theorem 1(b) there, for one level whose bodies cost the given time: its error, and the cost of its witnesses."""
    M, b = L['M'], L['b']
    proofs = T * 2.0 ** -max(b)
    forks = (M[0] + 8) * 2.0 ** -b[0] + 8 * sum(m * 2.0**-y for m, y in zip(M[1:], b[1:]))
    error = 4 * L['K'] * T * decoder[0] + (9 * T + forks * T * T + (17 + M[0] + 8 * sum(M[1:])) * bodies) * rate
    return error, bodies + M[0] * (T * T * 2.0 ** -b[0] + proofs * 2.0 ** decoder[1] + bodies)


def seal(T):
    """The final proof's error, and the cost of the bodies that it opens."""
    return T * 2.0**-128 + T * T * 2.0**-257, T * 2.0**-20 * SEAL_TIME


def nested(depth):
    def error(T, inner, outer):
        total, tops = seal(T)
        above = 0
        for _ in range(depth):
            e, cost = level(NODE, inner, NODE_RATE, T, tops + above)
            total, above = total + e, above + 2 * cost
        return total + level(LEAF, outer, LEAF_RATE, T, tops + above)[0]

    return max(solve(lambda T: error(T, i, o)) for i in NODE['P'] for o in LEAF['P'])


def with_symbols(leaves, size, decode=lambda n, l: 0):
    """A body costs the n samples that decode its parent, which has two children. The best tables for a given mu
    have M = (sum of sqrt(l_i))^2 / mu. A decoding takes decode(n, l) steps, where l is the degree in y of the
    interpolating polynomial. Returns the bits, log2 n and log2 l."""
    N, k = leaves - 2, 2 * BODY / SYMBOL
    spread = sum(2.0 ** (x / 2) for x in LENGTHS) ** 2

    def error(T, share, mu, outer):
        alpha = share * (1 - mu) / (N + 1)
        n, eta = 8 * k * (size / alpha) ** 2, exp(-k * size / (3 * alpha))
        p0, c = 4 * n * size / (alpha * 2.0 ** (8 * SYMBOL)), (1 - mu) * (1 - eta) - alpha * (N + 1)
        total, tops = seal(T)
        bodies = tops + 2 * T * (n * (T + SEAL_TIME) + decode(n, 4 * size / alpha))
        theorem = T * eta + (T * 2.0**-128 + T * p0 + (1 + spread / mu) * (T * T + bodies) * NODE_RATE) / c
        return total + theorem + level(LEAF, outer, LEAF_RATE, T, bodies)[0]

    grid = [i / 20 for i in range(1, 20)] + [0.98, 0.99]
    bits, share, mu = max(
        (solve(lambda T: error(T, s, mu, o)), s, mu) for s in grid for mu in (0.01, 0.03, 0.1, 0.3) for o in LEAF['P']
    )
    alpha = share * (1 - mu) / (N + 1)
    return bits, log2(8 * k * (size / alpha) ** 2), log2(4 * size / alpha)


print(
    'node: %d calls to check, %d kB, round error 2^%.1f, rate 1/%.1f'
    % (calls(SHAPE), BODY / 1000, log2(eps(SHAPE)), levels(SHAPE)[0][0] / 2**14)
)
SIZES = 64, 1024, 4096
print('leaves', *SIZES)
print('nested extraction', *('%.1f' % nested(round(log2(n))) for n in SIZES))
size = levels(SHAPE)[0][3]  # the Johnson list size at the node's threshold
free = [with_symbols(n, size) for n in SIZES]
print('with symbols, lists of %.0f' % size, *('%.1f' % x[0] for x in free))
for name, decode in ('2 (l + 1) n^2', lambda n, l: 2 * (l + 1) * n * n), ('n^3', lambda n, l: n**3):
    print('with a decoding charged at %s:' % name, *('%.1f' % with_symbols(n, size, decode)[0] for n in SIZES))
T, n, l = free[-1]
print(
    'at %d leaves: log2 n %.1f, log2 l %.1f, log2 2 l n^2 %.1f, log2 n T %.1f' % (SIZES[-1], n, l, 1 + l + 2 * n, n + T)
)
# A stub has a digest for each round and 4 bytes for each nonce. A wallet's has 34-byte digests and a 16-byte salt.
node, leaf = 10 * 64 + 8 + SYMBOL, 10 * 34 + 12 + 16
print('bytes kept per transaction: node %d, wallet proof %d, in all %d' % (node, leaf, node + leaf))
