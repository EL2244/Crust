#!/usr/bin/env python3
"""Sizes, costs and lower bounds of Section G, and the ladders of Theorem 6."""

import os
import sys
from math import ceil, e, exp, expm1, lgamma, log, log1p, log2, prod, sqrt

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'shared'))
from lattice_size import core_svp, delta, sis_block_l2

n = 2**13  # capacity
t = n - 1  # elements that the griefer keeps
q = 2**32 - 2**20 + 1
CALL = 14000  # witness bits per hash call


def constant(block):
    """A SIS commitment that binds at radius beta takes constant * log2(beta)^2 bits."""
    return round(1 / (4 * log2(delta(block))), 1)


C = constant(638)


def least(f, lo, hi):
    """Minimum of a convex function."""
    for _ in range(40):
        a, b = (2 * lo + hi) / 3, (lo + 2 * hi) / 3
        lo, hi = (lo, b) if f(a) < f(b) else (a, hi)
    return f(lo)


def cancellation(bits, s, w):
    """Upper bound on log2 of the error of Lemma 2, where bits = log2(|U| eta).
    At fixed (x, y) the logarithm of a term is convex in t1 and t2, so corners bound a rectangle."""
    cells = 2**s

    def term(t1, t2, lx, ly):
        gf = cells * log1p(expm1(exp(lx)) * expm1(exp(ly)))
        return (
            (t1 + t2) * bits * log(2)
            + (w - 1) * (lgamma(t1 + 1) + lgamma(t2 + 1))
            + w * (gf - t1 * (log(cells) + lx) - t2 * (log(cells) + ly))
        ) / log(2)

    def cover(a1, b1, a2, b2):
        def corners(lx, ly):
            return max(term(t1, t2, lx, ly) for t1 in (a1, b1) for t2 in (a2, b2))

        bound = least(lambda lx: least(lambda ly: corners(lx, ly), -12, 3), -12, 3)
        bound += log2((b1 - a1 + 1) * (b2 - a2 + 1))
        if bound <= -140:
            return [bound]
        assert a1 < b1 or a2 < b2, 'one term is too large'
        if b1 / a1 >= b2 / a2:
            m = int(sqrt(a1 * b1))
            return cover(a1, m, a2, b2) + cover(m + 1, b1, a2, b2)
        m = int(sqrt(a2 * b2))
        return cover(a1, b1, a2, m) + cover(a1, b1, m + 1, b2)

    bounds = cover(1, n, 1, n)
    return max(bounds) + log2(len(bounds))


def rows(modulus, beta):
    """Least number of scalar rows in whole ring rows of degree 64."""
    return 64 * ceil(C * log2(beta) ** 2 / log2(modulus) / 64)


def block(h, modulus, beta):
    # every matrix is wider, and the estimate uses fewer columns
    return sis_block_l2(h, 7000, modulus, beta)


def messages(lg):
    """Bytes that the prover of opening.h sends for 2^lg slots; an element of F_q^4 takes 16 bytes and one of E takes 32."""
    tables = 63 * 16 + 17 * 32 + 32 + sum(48 * (j + 7 + lg) + 32 for j in range(4)) + 16
    values = 32 + 14 * 64 + 64 + sum(96 * (j + lg) + 64 for j in range(4)) + 14 * 32 + 13 * (96 * lg + 32)
    return tables + values


# the quotient, nine rounds and two end values of indexed_digest.cpp
TREE_MESSAGES = 63 * 16 + 9 * 32 + 32


def table_digests():
    print('Table digest, two fields')
    for s, w in (16, 120), (18, 79), (20, 59):
        lb, slot = log2(n * sqrt(2 * w)), 256 * ceil(s * w / 256)
        bits = C * lb**2
        print(
            '  s %d w %d: log2 eps_X < %d, log2 beta %.2f, %d bytes, slot %d bits, opening %.0f calls, string %.2f GB'
            % (
                s,
                w,
                ceil(cancellation(256, s, w)),
                lb,
                ceil((bits + 14) / 8),
                slot,
                n * slot / CALL,
                w * 2**s / 64 * bits / 8e9,
            )
        )
    print('Table digest, one field, s 16')
    for word, modulus, degree, w in ((32, q, 8, 128),):
        beta, slot = n * sqrt(2 * w), 8 * degree * word + 1
        h = rows(modulus, beta)
        bits = degree * log2(modulus) + 8 * degree * (word - log2(modulus))
        print(
            '  %d-bit words, w %d: log2 eps_X < %d, log2 beta %.2f, %d rows, block size %d, %d bytes, slot %d bits, '
            'opening %.0f calls, string %.2f GB'
            % (
                word,
                w,
                ceil(cancellation(bits, 16, w)),
                log2(beta),
                h,
                block(h, modulus, beta),
                ceil((h * word + 14) / 8),
                slot,
                n * slot / CALL,
                w * 2**10 * h * word / 8e9,
            )
        )
        print(
            '  messages %d bytes, %.1f calls; opening with messages %.0f calls'
            % (messages(13), 8 * messages(13) / CALL, (n * slot + 8 * messages(13)) / CALL)
        )
        print(
            '  proving all words reduced: %.1f calls for n slots, %.1f for 128'
            % (19 * 14 * 128 / CALL, 13 * 14 * 128 / CALL)
        )


def indexed_digest(r2=1664, r3=1216, chosen=True):
    split, hi, d1, d2, slack = (255, 257, 255, 257), (64, 64, 63, 13), 1280, 128, 1.03
    # rows of B, of the tree, of A_3; Split steps of the two nodes
    r1, top, low = 576, 16, 15
    p2 = (q - 1) // d2
    assert prod(split) >= q and d1 * prod(hi) == q - 1

    def var(r):
        return (r * r - 1) / 12

    def dec(radices, d):
        return log1p(exp(sum(1.5 * (r - 1) / (r + 1) for r in radices) + 1.5 * (d + 1) / (d - 1)) / q)

    u = (
        128 * log(2)
        + 8 * log(q)
        + log(257)
        + (r1 + (top + low) * r2) * log(prod(split) / q)
        + r2 * dec(hi, d1)
        + r3 * dec([p2], d2)
    )

    def lemma4(blocks):  # pairs of dimension and variance
        return (
            sum(k * v for k, v in blocks)
            + 2 * sqrt(u * sum(k * v * v for k, v in blocks))
            + 2 * u * max(v for _, v in blocks)
        )

    rho = sqrt(
        lemma4([(r1, var(r)) for r in split])
        + 2
        + lemma4(
            [(r2, k * var(r)) for k in (top, low) for r in split[1:]] + [(r2, (top + low) * var(split[0]) + var(d1))]
        )
    )
    rho3 = sqrt(lemma4([(r2, var(r)) for r in hi] + [(r3, var(d2) + var(p2) / p2**2)])) + sqrt(r3) / (2 * p2)
    title = 'Indexed digest' if chosen else 'Indexed digest with %d rows in the tree and %d in A_3' % (r2, r3)
    print(title + ': %d bytes' % ceil((r3 * ceil(log2(p2)) + 14) / 8))
    for name, h, beta in (
        ('B', r1, n * 16),
        ('tree', r2, slack * 2 * n * rho),
        ('A_3', r3, slack * 2 * (n * rho3 + sqrt(r3))),
    ):
        assert beta < q and (h == rows(q, beta) or not chosen)
        asked = '' if chosen else ', the formula asks %d rows' % rows(q, beta)
        print('  %s: log2 beta %.2f, %d rows, block size %d%s' % (name, log2(beta), h, block(h, q, beta), asked))

    def width(spread):  # bits for a sum of n terms, each from a range of this spread
        return (n * spread).bit_length()

    witness = (
        r2 * sum(width(r - 1) for r in hi)
        + r3 * width(d2 + 1)  # Psi, E_3
        + r1 * sum(width(r - 1) for r in split)  # L
        + r2 * sum(width(k * (r - 1)) for k in (top, low) for r in split[1:])  # S^1, S^2
        + r2 * width((top + low) * (split[0] - 1) + d1)
        + r3 * ceil(log2(p2))  # E, y
        + 3 * 14
    )  # n_z, n_1, sigma
    print('  witness without slots: %.1f calls' % (witness / CALL))
    if not chosen:
        return
    for c in 80, 128, n + 1:
        sent = TREE_MESSAGES + messages((c - 1).bit_length())
        print(
            '  %d slots: %.1f calls, or %.1f with %d bytes of messages'
            % (c, (witness + 2062 * c) / CALL, (witness + 2062 * c + 8 * sent) / CALL, sent)
        )
    print('  digits of a singleton: %.0f calls' % ((32 * (r1 + (top + low + 1) * r2 + r3) + 2048) / CALL))
    products = (top + low) * r2 * 3 * r2 // 64 + r2 * (4 * r1 + 64) // 64 + r3 * 4 * r2 // 64
    print('  modular products: %.1e per element, %.1e per full set' % (products, n * products))
    tail = sum(
        exp(lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1) + k * log(1 / 256) + (n - k) * log(255 / 256))
        for k in range(80, 400)
    )
    print(
        '  an honest leaf overflows 80 slots with probability 2^%.1f, any of the 256 at most 2^%.1f'
        % (log2(tail), log2(256 * tail))
    )


def guessing_loss():
    """The price of the factor 257 in Theorem 3, if the tree is enlarged to pay for it."""
    print(
        'The factor 257: %.1f bits, or %.0f in block size classically and %.0f quantumly'
        % (log2(257), log2(257) / core_svp(1), log2(257) / core_svp(1, True))
    )
    indexed_digest(1728, 1216, False)
    indexed_digest(1728, 1280, False)


def left_out():
    """Costs that the table of costs does not count."""
    print('Left out of the table of costs')
    print(
        '  hashing a digest with its claims: %d calls for the table digest, %d for the indexed one'
        % (ceil((2306 + 320 + 272) / 64), ceil((3802 + 320 + 272 + 193) / 64))
    )
    print('  a singleton of the table digest: %.1f calls' % ((2049 + 8 * messages(0)) / CALL))
    for h in 60, 61:  # the columns of A_x are the 256 bits of x and the bits of r
        r = 32 * h + 256
        print(
            '  A_x with %d rows: %d bytes, r of %d bits, block size %d'
            % (h, 4 * h, r, sis_block_l2(h, 256 + r, q, sqrt(256 + r)))
        )


def verifying():
    """A binary-field circuit that verifies the sumchecks. The counts of products in F_q^4 are those of the two programs."""
    print('Verifying an opening in a binary-field circuit, in calls')
    cheap, boolean = 16 * 64 + 4 * 66, 16 * 2048 + 4 * 66
    for name, sent, products in ('table digest', messages(13), 3204), (
        'indexed, 128 slots',
        TREE_MESSAGES + messages(7),
        147 + 2124,
    ):
        print(
            '  %s: hashing the messages %.0f; %d products, %.0f at %d bits each or %.0f at %d'
            % (name, sent / 64, products, products * cheap / CALL, cheap, products * boolean / CALL, boolean)
        )


def variance(entropy, M=2**32):
    """The W with W log2(2 e M / W) = entropy."""
    W = 1
    for _ in range(50):
        W = entropy / log2(2 * e * M / W)
    return W


def ladder(modulus, B, stop=1):
    m = [ceil(B)]
    while m[-1] > stop:
        m.append(ceil(m[-1] * B / (modulus - B) - 1e-9))
    return m


def ladders():
    print('Ladders of Theorem 6')
    for name, m in (
        ('(a) q 8656', ladder(8656, 8656 / sqrt(7), (sqrt(7) - 1) * sqrt(t))),
        ('(b) q 60001', ladder(60001, 0.8165 * n)),
        ('(c) q 12000', ladder(12000, 4000)),
    ):
        assert sum(m) <= t
        print('  %s: %s, %d rungs, sum %d' % (name, m, len(m), sum(m)))

    def radius(modulus):
        return min(modulus / 3, 4000) * sqrt(variance(250 - 56 - log2(13 * min(modulus, 5 * t * t))))

    # beyond 12,000 the radius falls as the modulus grows, and is constant from 5 t^2 on
    worst = min([*range(8209, 12001), 5 * t * t], key=radius)
    print('  (c) least radius %.1f, at q %d' % (radius(worst), worst))


def lower_bounds(c):
    def with_side_data(tries, length):
        """Least total length. Lemma 7 needs k only once the side data are too long for k - 1."""

        def side(k):
            return max(0, k * (tries + log2(t / (t - k))) - lgamma(k + 1) / log(2) - 1)

        return min(side(k - 1) + length((t - k) / sqrt(k)) for k in range(1, 400))

    def bits(beta):
        return c * log2(beta) ** 2

    def d(alpha):
        return with_side_data(64 - 8.1, lambda r: bits(r * sqrt(variance(253.4 - alpha))))

    return {
        '5(a)': bits(t) - 7,
        '5(b), one path': bits(t),
        '5(b), any path': bits(t / 2),
        '5(c)': with_side_data(64 - 1.01, lambda r: bits(r) - 7),
        '5(d), alpha 56': bits(t * sqrt(variance(253.4 - 56))),
        '5(d), alpha 115': d(115),
        '5(d), alpha 200': d(200),
        '6(a)': bits(8656),
        '6(b)': bits(sqrt(2 * (n * n - 1) / 3)),
        '6(c)': bits(6443),
        '5(d), alpha 56, ten bits less entropy': bits(t * sqrt(variance(243.4 - 56))),
    }


if __name__ == '__main__':
    table_digests()
    indexed_digest()
    guessing_loss()
    verifying()
    left_out()
    ladders()
    print('Lower bounds in bits, at block size 638 (constant %.1f) and 423 (constant %.1f)' % (C, constant(423)))
    lower = lower_bounds(constant(423))
    for name, value in lower_bounds(C).items():
        print('  %s: %d, %d' % (name, value, lower[name]))
    at602 = lower_bounds(constant(602))
    print(
        '  5(c) is below 8000 up to block size %d; at 602 it is %d and the next least is %d'
        % (
            max(b for b in range(423, 639) if lower_bounds(constant(b))['5(c)'] < 8000),
            at602.pop('5(c)'),
            min(at602.values()),
        )
    )
    j = ceil(2 * constant(423) * log2(t)) + 1
    print(
        '  at 423: draws up to 2^%.1f in 5(a) and 2^%.1f in 5(c), core-SVP 2^%.1f'
        % (log2(j) + 116, log2(16 * j) + 113, core_svp(423))
    )
