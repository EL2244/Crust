"""A two-stage generator wired by rotations: a short sum of outputs is biased (ideas/test-hidden/obstacles.md).

Run: python3 attacks-two-stage-generator.py
Models: seed vectors of 15,360 hidden bits, one for each ciphertext. An output vector is the XOR of k seed vectors and
the AND of two more, each turned by a public rotation. Only k + 1 outputs are made, so the stretch of the generator is
left out, and so is the encryption. The test reads output bits. The rule that is dropped, "random wiring": each XOR
input is read at places that a public random permutation picks.
Move. Take k + 1 outputs on the same k seed vectors. Their XOR parts form a matrix of monomials over F_2[Z_n]. The
k by k minors, each a sum of k! monomials, cancel all columns, so at each place a sum of (k + 1)! output bits holds
ANDs alone. Each AND is 0 with chance 3/4, so the sum has bias 2^-(k + 1)!.
The gain is a test that tells the outputs from uniform bits. It is run at k = 1 and 2, which only check the rule for
the bias, since random wiring has short sums there too. At k = 3 the cancellation is run, and the bias is a count from
the rank of the quadratic form that is left.
Control: under random wiring at k = 3 the mean number of sums of up to 24 outputs whose XOR parts cancel is computed.
A search for sums of two and of four outputs checks its first terms.
"""
import itertools
import math
from collections import Counter

import numpy as np

from _mldsa65 import report

SLOTS = 15360
rng = np.random.default_rng(1)


def generate(k, turns):
    seed = rng.integers(0, 2, (k + 2, SLOTS), dtype=np.int8)
    xor = [np.bitwise_xor.reduce([np.roll(seed[j], -row[j]) for j in range(k)]) for row in turns]
    products = [np.roll(seed[k], -row[k]) & np.roll(seed[k + 1], -row[k + 1]) for row in turns]
    return np.array(xor) ^ np.array(products), np.array(products)


def terms(k, turns):
    """The pairs (output, shift) of the sum, from the public rotations alone."""
    return [(i, sum(turns[r, j] for r, j in zip([r for r in range(k + 1) if r != i], order)) % SLOTS) for i in range(k + 1) for order in itertools.permutations(range(k))]


def total(vectors, pairs):
    return np.bitwise_xor.reduce([np.roll(vectors[i], -shift) for i, shift in pairs])


def rank_of_form(k, turns, pairs):
    """The sum at place 0 is a bilinear form in bits of two seed vectors. Its bias is 2^-rank."""
    left, right = ([(shift + turns[i, j]) % SLOTS for i, shift in pairs] for j in (k, k + 1))
    rows = {}
    for a, b in zip(left, right):
        rows[a] = rows.get(a, 0) ^ 1 << sorted(set(right)).index(b)
    basis = []
    for row in rows.values():
        for b in basis:
            row = min(row, row ^ b)
        basis += [row] if row else []
    return len(basis)


def short_sums(reads):
    """Sums of two or of four outputs whose XOR parts cancel. Such a sum splits into pairs that share their first seed bit."""
    by_first = {}
    for read in reads:
        by_first.setdefault(read[0], []).append(read)
    left = Counter(tuple(frozenset({x}) ^ frozenset({y}) for x, y in zip(a[1:], b[1:])) for group in by_first.values() for a, b in itertools.combinations(group, 2))
    return sum(n for rest, n in left.items() if not any(rest)), sum(n * (n - 1) // 2 for n in left.values())


for k, sets in ((1, 4), (2, 64), (3, 4)):
    turns = rng.integers(0, SLOTS, (k + 1, k + 2))
    pairs, bias, cancels = terms(k, turns), 0, True
    for _ in range(sets):
        outputs, products = generate(k, turns)
        check = total(outputs, pairs)
        bias += (1 - 2.0 * check).mean() / sets
        cancels &= bool((check == total(products, pairs)).all())  # for the judge alone
    rank, spread = rank_of_form(k, turns, pairs), (sets * SLOTS)**-0.5
    report("event", f"k = {k}, rotations, a sum of {len(pairs)} outputs: the XOR parts", cancels, ("cancel", "stay"))
    if k < 3:
        print(f"k = {k}, a check of the rule on {sets * SLOTS} samples: bias {bias:.4f}, rule 2^-{rank} = {2.0**-rank:.4f}, standard error {spread:.4f}")
        assert bias > 6 * spread and abs(bias - 2.0**-rank) < 3 * spread
    else:
        print(f"k = 3, not run: rank {rank}, bias 2^-{rank}; six standard errors take 2^{2 * rank + math.log2(36):.1f} samples, or 2^{2 * rank + math.log2(36 / SLOTS):.1f} sets of outputs")
for seed in range(3):
    places = [[rng.permutation(SLOTS) for _ in range(3)] for _ in range(4)]
    two, four = short_sums([tuple(int(p[x]) for p in row) for row in places for x in range(SLOTS)])
    print(f"k = 3, random wiring {seed}: the search finds {two} sums of two and {four} sums of four outputs")
pairings = lambda s: math.prod(range(1, s, 2))
mean = sum(math.comb(4 * SLOTS, s) * pairings(s)**3 / (SLOTS - s)**(3 * s // 2) for s in range(2, 25, 2))
report("control", f"k = 3, computed: rotations have {SLOTS} sums of 24 outputs; random wiring has under 2^{math.log2(mean):.1f} of up to 24 in the mean", mean > 0.01, ("a short sum is likely", "a short sum is unlikely"))
known = [(x, x, x) for x in range(4)] + [(0, 0, 0), (5, 6, 7), (5, 8, 9), (10, 6, 7), (10, 8, 9)]
assert short_sums(known)[0] == 1 and short_sums(known)[1] >= 1  # the search sees sums that are there
