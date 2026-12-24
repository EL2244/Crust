#!/usr/bin/env python3
"""The figures of Sections D, E, G, J and K: depths, bytes, lower bounds and the security of the cut token.
Sizes and entropies are the assumed values of Section K."""

from itertools import count
from math import ceil, comb, log2, pi

N = 4096  # arrivals on one chain
LEAF, NODE, PROOF = 46, 72, 100e3  # bytes on chain
NODE_BODY, LEAF_BODY = 672e3, 132e3  # bytes carried
NODE_ENTROPY, ADVICE = 450e3, 1e3
CHAINS, ROUNDS, WORK_BITS = 256, 3, 14


def arrivals(depth, k, c=None):
    """N(D, k) of Theorem 6: part (i), or parts (ii) and (iii) with c raw or uncovered leaves."""
    return comb(depth + 1 + k, k) - 1 if c is None else (c + 1) * comb(depth + k, k) - 1


def forced_depth(n, k, c=None):
    return next(d for d in count() if arrivals(d, k, c) >= n)


def mean_depth(n, k, c):
    return sum(max(0, n - arrivals(d, k, c)) for d in range(n)) / n


def name_cost(width, log_q):
    """Bits per name by Theorem 2, with s = width - work bits."""
    return width - WORK_BITS - log_q - 1


def capped_policy(cap):
    """Fold every four leaves, with the last two nodes if these have equal depth below cap. Depth and peak room."""
    stack, peak = [], 0
    for _ in range(N // 4):
        if len(stack) > 1 and stack[-1] == stack[-2] < cap:
            stack[-2:] = [stack[-1] + 1]
        else:
            stack.append(1)
        peak = max(peak, len(stack))
    return max(stack), peak


def classes(carried, scale):
    """k and c by Theorem 5(b), with both entropies scaled."""
    return int(carried // (NODE_ENTROPY * scale - ADVICE)), int(carried // (LEAF_BODY * scale - ADVICE))


def token(t, b, K=31, f=11, degree=512, lam=128):
    """Bits of security and log2 error per query (Theorem 14), and log2 queries of the attack (Theorem 15)."""
    bits = (t + b - log2(3.5 * K * f)) / 2
    assert bits <= lam, 'Theorem 14 needs Q <= 2^lambda'
    return bits, log2(K * f * (2 * lam + degree + 2)) - b, (t + b) / 2 + 2


def with_terms(t, b, *widths):
    """Bits of security once a term Q^2 2^-w is added for each width w."""
    return -log2(2.0 ** (-2 * token(t, b, lam=256)[0]) + sum(2.0**-w for w in widths)) / 2


def grover(t, b):
    """log2 queries of the attack of Theorem 15 with Grover search for children and for the parent."""
    return b / 3 + t / 6 + log2(pi)


def main():
    # The Module-SIS extractor at K = 1, f = 2: nu = 6 * 331,776 * D^2 and Q_E = 7 nu Q, with four points a node.
    nu, queries = 6 * 331776 * 36**2, CHAINS * N * 2 * 4
    print(
        'Section D. log2 of nu, Q and f Q_0 Q_E: %.1f %.1f %.1f'
        % (log2(nu), log2(queries), log2(2 * queries * 7 * nu * queries))
    )
    print('Section E. Depth for 4,096 arrivals:', {k: forced_depth(N, k) for k in (1, 2, 3, 4, 10)})
    print('Section G. Depth for 256 arrivals:', {k: forced_depth(256, k) for k in (2, 3)})
    for k, f in (2, 3), (3, 4):
        d = round(N / f) - 1
        print(
            '  Theorem 9 at k=%d, f=%d: %d leaves, depth %d, log2 of the merges %.1f'
            % (k, f, f * (d + 1), ceil((d + 1) * (f - k + 1) / f), log2(comb(d + f, f)))
        )

    print('\nThe worst survivor: nodes, body MB, depth, one survivor kB, 256 survivors MB')
    for depth, k in (forced_depth(N, 1, 3), 1), (forced_depth(N, 2, 3), 2), capped_policy(5):
        one = LEAF + NODE * depth
        print(
            '  %2d %6.2f %5d %6.1f %6.2f'
            % (k, (k * NODE_BODY + 3 * LEAF_BODY) / 1e6, depth, one / 1e3, (CHAINS * one + PROOF) / 1e6)
        )
    print('  with foresight: %.0f kB' % ((CHAINS * (LEAF + NODE / 4) + PROOF) / 1e3))
    # One node of room: all other leaves hang from the path. Two nodes: at most five cut slots per node.
    print(
        '  with 32-byte tokens on chain: %.1f and %.1f MB'
        % (
            (CHAINS * (LEAF + NODE * 1024 + 32 * (N - 1)) + PROOF) / 1e6,
            (CHAINS * (LEAF + 44 * (NODE + 5 * 32)) + PROOF) / 1e6,
        )
    )

    print('\nNames: width, bits, bytes per node, nodes up to which the final proof meets the bound')
    for width in 192, 256, 384:
        bits = name_cost(width, 13)
        print('  %d %d %.1f %d' % (width, bits, ROUNDS * bits / 8, round(8 * PROOF / (ROUNDS * bits))))

    print('\nDepth forced: carried MB, k, c, depth, mean depth, kB by Theorem 8(a) and (b), depth at 90% entropy')
    for per_leaf in 64, 190, 540:
        carried = 1e6 + per_leaf * N
        k, c = classes(carried, 1)
        depth, mean = forced_depth(N, k, c), mean_depth(N, k, c)
        log_q = ceil(log2(CHAINS * ROUNDS * depth + N))
        a, b = (ceil(CHAINS * ROUNDS * d) * name_cost(192, log_q) / 8e3 for d in (depth, mean))
        print(
            '  %.2f %d %d %d %.1f %.1f %.1f %d   (log2 q = %d)'
            % (carried / 1e6, k, c, depth, mean, a, b, forced_depth(N, *classes(carried, 0.9)), log_q)
        )
    print(
        '  MB carried from which the forced depth is 1:',
        next(m for m in count(1) if forced_depth(N, *classes(m * 1e6, 1)) <= 1),
    )
    print('  leaves per slot at 210 more bytes per leaf: %d' % (NODE_BODY / 210))

    print('\nUnmerging: kB per leaf at 45 kB per node %.1f; all raw leaves %.2f GB' % (45 / 4, N * LEAF_BODY / 1e9))

    print('\nTokens: t, b, bits, log2 error per query, log2 attack')
    for args in (95, 156), (96, 153, 31, 8, 1242), (111, 156, 31, 11, 512, 129), (120, 275, 31, 11, 512, 256):
        print('  %d %d %.1f %.1f %.1f' % (args[:2] + token(*args)))
    print('  monomials of degree at most 512 in two variables:', comb(514, 2))
    print('  28.5 bytes with 14 + 14 work bits: %.1f' % token(67 + 2 * WORK_BITS, 156)[0])
    for t, b, w in (111, 156, 256), (120, 275, 384):
        print(
            '  t=%d with chained tags of %d bits: %.1f, and with names of that length: %.1f'
            % (t, w, with_terms(t, b, w), with_terms(t, b, w, w))
        )
    for w in 256, 192, 168:
        print('  t=95 with chained tags of 256 bits and names of %d bits: %.1f' % (w, with_terms(95, 156, 256, w)))
    for t, log_q in (95, 95), (95, 120), (111, 128):
        print('  log2 f Lambda at t=%d, Q=2^%d: %.1f' % (t, log_q, log2(11 * (2 * 2.0 ** (log_q - t) + 257))))

    print('\nGrover search: t, b, log2 queries')
    for t, b in (95, 156), (96, 153), (111, 156), (120, 275):
        print('  %d %d %.1f' % (t, b, grover(t, b)))
    print('  least 2b + t for 2^128:', ceil(6 * (128 - log2(pi))))
    t = next(t for t in count() if grover(t, 275) >= 128)
    print('  least tag for 2^128 at b=275: %d bits, %d bytes' % (t, ceil((5 + t + 275) / 8)))
    t = max(t for t in range(395) if grover(t, 395 - t) >= 128)
    print('  longest tag for 2^128 in 50 bytes: t=%d, b=%d' % (t, 395 - t))


if __name__ == '__main__':
    main()
