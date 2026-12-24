"""Shapes of the short block proof: the calls of a package, the inner opening and the keel.

A shape meets the conditions of Lemma TK and Theorem S at a given round error. Among those that do,
we take the one with the fewest bytes, counting each call in the outer table as BYTES_PER_CALL.
"""

from functools import lru_cache
from itertools import product
from math import ceil, exp, lgamma, log, log2, sqrt

RATE = 136  # bytes that one call of h absorbs
BYTES_PER_CALL = 2.5  # what a call in the outer table adds to the outer proof
TAG_BITS, TAGS_PER_LEAF, STACK = 8, 128, 4

# The ledger's parameter sets: columns opened by the cell proof and by a key proof, the key proof's r.
SETS = {100: (14, 23, 18), 112: (16, 25, 19), 120: (17, 26, 19), 124: (18, 27, 19)}
# Rows of the keel's table: round error, choices of J, g, b, b_h, and the set whose packages fill the slots.
TARGETS = {100: (106, (6,), 20, 16, 0, 100), 112: (118, (7,), 20, 18, 0, 112), 128: (128, (7, 8), 22, 22, 8, 124)}


def calls(length):
    """Calls that hash a string of this many bytes, with its domain byte and padding."""
    return length // RATE + 1


def row_proof(t, depths, rows, k, r, m, z, ports):
    """(calls, bytes) of a body: columns, paths, the top, three messages and the chain, as in prover/package.cpp.

    A column holds a salt, the rows, a mask and its position. A string ends in a lane with its tag.
    The top is one string, two words to a call: the ports, then both children of each stratum's root."""
    leaf, messages = 32 + 2 * rows + 8, (8 * (k + r), 16 * (2 * m - 1), 3 * 2 * z)
    n = t * calls(leaf + 2 + 7) + sum(depths) - t + ceil(ports / 2) + t + sum(calls(x + 7) for x in messages) + 4
    return n, t * leaf + 64 * sum(depths) + sum(messages) + 32 + 4 * 6


def proofs(name):
    """The arguments of row_proof for the cell proof and for a key proof (Appendix E of the ledger's page)."""
    t, tk, rk = SETS[name]
    return (
        (t, [17 - v.bit_length() for v in range(t, 2 * t)], 576, 512, 93, 256, 768, 6),
        (tk, [8] * tk, 92, 160, rk, 160, 288, 1),
    )


def package(name):
    """(calls, bytes) of a cell proof with its two key proofs, two nullifiers and the copied link."""
    cell, key = (row_proof(*shape) for shape in proofs(name))
    return cell[0] + 2 * key[0] + 3, cell[1] + 6 * 64 + 2 * key[1]


def tiles(name):
    """Each slot is padded to whole tiles of 64 calls."""
    return ceil(package(name)[0] / 64)


def lbinom(n, k):
    return (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def tail(n, p, x):
    """log2 Pr[Bin(n, p) > x], for x above the mean."""
    first = lbinom(n, x + 1) + (x + 1) * log2(p) + (n - x - 1) * log2(1 - p)
    total, term, i = 0.0, 1.0, x + 1
    while term > 1e-18 and i <= n:
        total += term
        term *= (n - i) / (i + 1) * p / (1 - p)
        i += 1
    return first + log2(total)


@lru_cache(None)
def threshold_x(n, bits):
    """The least x with Pr[Bin(n, 2^-tau) > x] at most 2^-bits."""
    lo, hi = n >> TAG_BITS, n - 1
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if tail(n, 2.0**-TAG_BITS, mid) <= -bits else (mid + 1, hi)
    return lo


def thresholds(n, err, log_q, f, beta):
    """(e, x) that keep the terms of J_i and L_i below 0.055 and 0.005 times Q 2^-err, at Q = 2^log_q."""
    e = max(0, ceil(2.0 ** (log_q - f - 2 - beta + err) / 0.055) - 1)
    return e, threshold_x(n, round(err - beta - log2(0.005), 3))


def tree(leaves, opened, leaf_calls, top=None):
    """(calls, subroots, depth) for opening a tree whose subroots are hashed together."""

    def cost(c):
        depth = (leaves // c).bit_length() - 1
        return opened * (leaf_calls + depth) + calls(64 * c), c, depth

    if top:
        return cost(top)
    return min(cost(leaves >> d) for d in range(24) if leaves % (1 << d) == 0)


def m_term(leaves, opened):
    return 4 * sqrt(leaves) + 4 * opened + 4


def plain_bits(k, n):
    return -log2((1 + k / n) / 2 + 1 / n)


def level0(ch, n, err, g):
    """Level 0 of the opening: (k0, n0, t0, grinding). Strata are equal subtrees, and positions count double."""
    k0 = 16 * ch * n
    n0 = k0 * (4 if n <= 64 else 2)
    t0 = ch
    while ceil(err + 1 - t0 * plain_bits(k0, n0)) > g + 2:
        t0 *= 2
    return k0, n0, t0, max(g, ceil(err + 1 - t0 * plain_bits(k0, n0)))


@lru_cache(None)
def pin(k, n, err):
    """(r, A*) with the least A* for a pin over GF(2^128) with error at most 2^-err."""
    best = None
    for r in range(3, k // 7):
        need, lo, hi = lbinom(n, k + 2 * r + 1) - 128 * (r + 1) + err, k + 2 * r + 1, n
        if best and lo >= best[1]:
            break
        while lo < hi:
            mid = (lo + hi) // 2
            lo, hi = (lo, mid) if lbinom(mid - r - 1, k + r) >= need else (mid + 1, hi)
        if not best or lo < best[1]:
            best = r, lo
    return best


def upper_levels(k0, err, g, single=False):
    """The levels above level 0, the last one pinned: a list of (fold bits, k, n, t, calls, r, A*).

    From 2,048 slots on there are two, and the first is plain, at rate 1/4 or 1/8."""

    def pinned(k_in, fold):
        k = k_in >> fold
        options = []
        for t in range(12, 48):
            for depth in range(4, 16):
                n = t << depth
                if not 8 * k <= n <= 32 * k:
                    continue
                r, a = pin(k, n, err)
                if t * log2(n / a) + g >= err + 1:
                    c = tree(n, t, calls(16 << fold), t)[0] + calls(16 * (k + r)) + calls(16 * k)
                    options.append((fold, k, n, t, c, r, a))
        return min(options, key=lambda o: (o[4], o[2]))

    def plain(fold, rate):
        k = k0 >> fold
        n = k << rate
        t = n
        while t % 2 == 0 and (t // 2) * plain_bits(k, n) + g >= err + 1:
            t //= 2
        return fold, k, n, t, tree(n, t, calls(16 << fold), t)[0], 0, 0

    if single or k0 < 16 * 16 * 2048:
        folds = [f for f in range(3, 9) if 128 <= k0 >> f <= 4096]
        return [min((pinned(k0, f) for f in folds), key=lambda o: o[4])]
    options = []
    for f1, rate in product(range(3, 8), (2, 3)):
        first = plain(f1, rate)
        options += [[first, pinned(first[1], f2)] for f2 in range(3, 9) if 128 <= first[1] >> f2 <= 4096]
    return min(options, key=lambda o: sum(level[4] for level in o))


def keel_level(k, n, err, log_q, j, g, b, spent=0.0):
    """(k, N, t, e, x) for one level. spent is the share of the round's error that other positions take."""
    e, x = thresholds(n, err, log_q, 32 * j, b)
    alpha = (k + e - 1 + x) / n
    return (k, n, ceil((err - g - log2(1 - spent)) / -log2(alpha)), e, x) if alpha < 0.9 else None


def keel(k1, first, err, log_q, j, g, b, work, variables):
    """The cheapest keel on k1 columns of 34 elements.

    first = (N_1, t_0, g_0) borrows level 0 of the opening, and None gives level 1 a code of its own.
    The codes of its own have at most work symbols in all, and rates from 1/2 to 1/64."""
    best = None

    def extend(levels, size, added, used):
        nonlocal best
        k = levels[-1][0] if levels else None
        if levels:
            total_calls = added + calls(4 * j * k)
            # last word, v, sumcheck, nonces
            total = size + 64 + 16 + 32 * variables + 4 * (len(levels) + 2)
            if not best or total + BYTES_PER_CALL * total_calls < best[0]:
                best = total + BYTES_PER_CALL * total_calls, total, total_calls, list(levels)
            if k % STACK or k < 1024:
                return
        k_next, symbol = (k // STACK, 4 * STACK * j) if levels else (k1, RATE)
        for rate in range(1, 7):
            n = k_next << rate
            level = keel_level(k_next, n, err, log_q, j, g, b)
            if used + n <= work and level and n % TAGS_PER_LEAF == 0:
                c = tree(n // TAGS_PER_LEAF, level[2], 1)
                extend(levels + [level + c], size + 64 + symbol * level[2], added + c[0], used + n)

    if first:
        n1, t0, g0 = first
        # one challenge draws both
        spent = 2 * (2.0 ** -(t0 * plain_bits(k1 // 4, n1 // 4)) + 2.0**-128) * 2.0 ** (err - g0)
        level = keel_level(k1, n1, err, log_q, j, g0, b, spent)
        c = tree(n1 // TAGS_PER_LEAF, level[2], 1, t0)
        extend([level + c], 64 + RATE * level[2], c[0], 0)
    else:
        extend([], 0, 0, 0)
    return best


def full_shape(target, n, choices=None, ch=None, single=False):
    """The opening and the keel for n slots."""
    err, js, g, b, _, name = TARGETS[target]
    ch = ch or tiles(name)
    k0, n0, t0, g0 = level0(ch, n, err, g)
    variables = 6 + (n.bit_length() - 1) + (ch - 1).bit_length()
    work = max(8 * k0, 2**21)
    cost, size, added, levels, j = min(
        keel(4 * k0, (4 * n0, t0, g0), err, target, j, g, b, work, variables) + (j,) for j in choices or js
    )
    upper = upper_levels(k0, err, g, single)
    m = (
        m_term(n0, 2 * t0)
        + sum(2 * m_term(u[2], u[3]) for u in upper)
        + sum(m_term(level[1] // TAGS_PER_LEAF, level[2]) for level in levels)
    )
    return dict(ch=ch, k0=k0, n0=n0, t0=t0, g0=g0, upper=upper, j=j, bytes=size, calls=added, levels=levels, m=m)
