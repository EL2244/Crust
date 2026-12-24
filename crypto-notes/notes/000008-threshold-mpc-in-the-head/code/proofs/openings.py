"""How often an opening is short enough, and the mean work of sel.

In a scheme with one tree, sel accepts a vector of hidden leaves, one in each of the tau
repetitions, only if its cover has at most t_open nodes. The script counts these vectors exactly.

Give each leaf of repetition e the weight y_e and each inner node the weight z, and let F_v be the
sum, over all sets of leaves below node v, of the product of the weights of these leaves and of
their ancestors up to v. Then F_v = 1 + y_e at a leaf and F_v = 1 + z (F_left F_right - 1) at an
inner node. A vector of hidden leaves with m inner ancestors has a cover of m - tau + 1 nodes, so
the counts are the coefficients of y_1 ... y_tau z^m in F_root. They are computed as follows.

  y  Put y_e = s_e t with signs s_e and keep the powers of t up to tau. The mean over all signs of
     s_1 ... s_tau times the coefficient of t^tau is the coefficient of y_1 ... y_tau.
  z  Evaluate at the roots of unity of a prime field, invert the Fourier transform, and join
     enough primes by the Chinese remainder theorem.

Neighbouring leaves belong to consecutive repetitions, so perfect subtrees of one height differ by
a rotation of the signs, and each height is computed once for all rotations of a sign vector.

    python3 openings.py [SET ...]
"""
import dataclasses
import itertools
import math
import pathlib
import random
import sys
from collections import Counter
from fractions import Fraction
from multiprocessing import Pool

import numpy as np

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent.parent))
import schemes
from schemes import cipher, mqom, sdith, tree

ROWS = 300           # runs of sel for each set
SAMPLES = 400_000    # index vectors drawn for each set
BATCH = 2            # sign vectors handled together


def leaf_table(s):
    """Row e lists the node numbers of the leaves of repetition e in the one tree."""
    if isinstance(s, mqom.MQOM):
        return np.array([s.leaf_nodes(e)[1] for e in range(s.tau)])
    return np.array([s.leaf_node(e, np.arange(s.leaves_each)) for e in range(s.p.tau)])


# The exact count


def join(left, right, z, p, tau, lowest=1):
    """1 + z (left right - 1) modulo p, from t^lowest up to t^tau. Axis 0 holds the powers of t."""
    result = np.ones((min(len(left) + len(right) - 2, tau) + 1,) + left.shape[1:], np.uint64)
    for k in range(lowest, len(result)):
        low, high = max(0, k - len(right) + 1), min(k, len(left) - 1)
        total = np.einsum("i...,i...->...", left[low:high + 1], right[k - high:k - low + 1][::-1])
        result[k] = total % p * z % p
    return result


def root_values(table, p, points, patterns, weights):
    """For each point z, the weighted sum over the rotations of each sign pattern of the
    coefficient of t^tau in F_root. Axes: power of t, rotation, pattern, point."""
    tau, leaf_count = len(table), table.size
    repetition = {int(v): e for e, row in enumerate(table) for v in row}
    p, z = np.uint64(p), np.array(points, np.uint64)
    total = np.zeros(len(points), np.uint64)
    for start in range(0, len(patterns), BATCH):
        bits = patterns[None, start:start + BATCH] >> np.arange(tau)[:, None] & 1
        leaf = np.ones((2, tau, bits.shape[1], len(points)), np.uint64)
        leaf[1][bits == 1] = p - np.uint64(1)
        perfect = [leaf]  # by height, for a first leaf of repetition 0

        def below(node):
            first = last = node
            while last < leaf_count:
                first, last = 2 * first, 2 * last + 1
            if first < leaf_count or last >= 2 * leaf_count or node == 1:
                return join(below(2 * node), below(2 * node + 1), z, p, tau, tau if node == 1 else 1)
            height = (last - first + 1).bit_length() - 1
            while len(perfect) <= height:
                half = perfect[-1]
                perfect.append(join(half, np.roll(half, -2 ** (len(perfect) - 1), axis=1), z, p, tau))
            return np.roll(perfect[height], -repetition[first], axis=1)

        sums = below(1)[tau].sum(axis=0) % p
        total = (total + (sums * weights[start:start + BATCH, None] % p).sum(axis=0)) % p
    return [int(value) for value in total]


def sign_patterns(tau):
    """One sign vector of each orbit under rotation and negation, as bits, with the size of the orbit."""
    mask = 2 ** tau - 1
    least = turned = np.arange(mask + 1)
    for _ in range(tau):
        turned = turned >> 1 | (turned & 1) << (tau - 1)
        least = np.minimum(least, np.minimum(turned, turned ^ mask))
    return np.unique(least, return_counts=True)


def primes(order, tau, bound):
    """Primes p = 1 mod order, with (tau + 1) p^2 < 2^64, whose product exceeds bound."""
    p = math.isqrt(2 ** 64 // (tau + 1)) // order * order + 1
    while bound > 0:
        p -= order
        if all(p % d for d in range(2, math.isqrt(p) + 1)):
            yield p
            bound //= p


def cover_counts(table, pool):
    """Entry c is the number of index vectors whose cover has c nodes."""
    tau, each = table.shape
    order = np.argsort(table, axis=None) // each  # the repetitions of the leaves, by node number
    assert all(np.diff(order) % tau == 1)
    inner = Counter(v.bit_length() for v in range(1, table.size))
    length = sum(min(count, tau) for count in inner.values()) - tau + 2  # exceeds every size of a cover
    patterns, sizes = sign_patterns(tau)
    signs = [(-1) ** int(pattern).bit_count() for pattern in patterns]
    counts, modulus = [0] * length, 1
    for p in primes(length, tau, each ** tau):
        for g in itertools.count(2):
            points = [pow(g, j * (p - 1) // length, p) for j in range(length)]
            if len(set(points)) == length:
                break
        # An orbit is covered evenly by its tau rotations; the mean is over 2^tau signs and the points.
        scale = pow(tau * 2 ** tau * length, -1, p)
        weights = np.array([sign * int(size) * scale % p for sign, size in zip(signs, sizes)], np.uint64)
        parts = pool.starmap(root_values, [(table, p, points, patterns[i::64], weights[i::64])
                                           for i in range(min(64, len(patterns)))])
        values = [sum(column) % p for column in zip(*parts)]
        for c in range(length):
            residue = sum(value * points[-j * (c + tau - 1) % length] for j, value in enumerate(values))
            counts[c] += modulus * ((residue - counts[c]) * pow(modulus, -1, p) % p)
        modulus *= p
    assert sum(counts) == each ** tau
    return counts


def check_on_toy_trees(pool):
    """The counts equal those of an enumeration with tree.cover, for both orders of leaves."""
    shapes = [(2, 2), (3, 1), (3, 3), (4, 2), (5, 2), (6, 1), (6, 2), (7, 1)]
    for tau, log in shapes:
        mqom.SETS["toy"] = dataclasses.replace(mqom.SETS["mqom-gf16-fast-ot"], tau=tau, log_leaves=log)
        sdith.SETS["toy"] = dataclasses.replace(sdith.SETS["sdith-fast"], tau=tau, kappa=log)
        for s in (mqom.MQOM("toy"), sdith.SDitH("toy")):
            table = leaf_table(s)
            listed = Counter(len(tree.cover(leaves)) for leaves in itertools.product(*table.tolist()))
            assert {c: n for c, n in enumerate(cover_counts(table, pool)) if n} == listed
    return 2 * len(shapes)


# The sample and the work of sel


def sampled_share(table, t_open, seed):
    """The share of covers with at most t_open nodes among uniform index vectors."""
    tau, each = table.shape
    nodes = table[np.arange(tau), np.random.default_rng(seed).integers(each, size=(SAMPLES, tau))]
    hidden = np.zeros(SAMPLES, int)
    for depth in range(int(table.max()).bit_length() - 1, -1, -1):
        # Count the distinct nodes of this depth in each row, then replace them by their parents.
        nodes.sort(axis=1)
        deep = nodes >> depth > 0
        first = np.concatenate([np.ones((SAMPLES, 1), bool), nodes[:, 1:] != nodes[:, :-1]], axis=1)
        hidden += (deep & first).sum(axis=1)
        nodes = np.where(deep, nodes >> 1, nodes)
    return float(np.mean(hidden - 2 * tau + 1 <= t_open))


def admissible(s, pool):
    """The number of index vectors that sel accepts. SDitH rejects the vector 0."""
    table = leaf_table(s)
    count = sum(cover_counts(table, pool)[:s.p.t_open + 1])
    return count - (isinstance(s, sdith.SDitH) and len(tree.cover(table[:, 0].tolist())) <= s.p.t_open)


def report(name, pool):
    """Prints one row, and returns a line with the exact count, if there is one."""
    s, coins = schemes.load(name), random.Random(name)
    measured = np.mean([s.sel(coins.randbytes(32)).counter + 1 for _ in range(ROWS)])
    share, columns, count = Fraction(1), f"{1:.8f} {'-':6}", None
    if s.p.t_open:
        table = leaf_table(s)
        sample = sampled_share(table, s.p.t_open, coins.getrandbits(32))
        count = admissible(s, pool)
        share = Fraction(count, table.shape[1] ** len(table))
        assert abs(sample - share) < 4 * math.sqrt(share * (1 - share) / SAMPLES)
        columns = f"0.{math.floor(share * 10 ** 8):08} {sample:6.4f}"
    by_cipher = isinstance(s, mqom.MQOM) or s.p.cipher_grinding
    w = s.p.w if isinstance(s, mqom.MQOM) else s.p.w_pow
    tested = w - 1 if by_cipher else w
    counters = 2 ** tested / share
    assert abs(measured - counters) < 4 * counters / math.sqrt(ROWS)
    with cipher.record() as calls:
        s.challenge_at(bytes(32), 0)
    ciphers = len(calls) * counters
    hashes = 1 + 1 / share if by_cipher else counters
    log = f"({math.log2(ciphers):5.2f})" if ciphers else ""
    print(f"{name:22} {columns} {tested:4} {float(counters):9.0f} {measured:9.0f} {float(ciphers):13.0f} {log:7}"
          f" {float(hashes):11.1f}", flush=True)
    if count is not None:
        return f"{name}: {count} of {table.shape[1]}^{len(table)} index vectors are admissible"


def main():
    with Pool() as pool:
        print(f"The counts equal an enumeration on {check_on_toy_trees(pool)} small trees.")
        print(f"Share of admissible index vectors, exact (rounded down) and among {SAMPLES} vectors; bits tested in grinding;"
              f"\nmean number of counters, computed and in {ROWS} runs of sel; mean calls of sel.")
        print(f"{'set':22} exact      sample bits  counters  measured  cipher calls (log2)   hash calls")
        lines = [report(name, pool) for name in sys.argv[1:] or schemes.NAMES]
    print(*filter(None, lines), sep="\n")


if __name__ == "__main__":
    main()
