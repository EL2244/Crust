#!/usr/bin/env python3
"""Numbers and premises for the proof of strong unforgeability over many keys (Appendix G).

1. Bounds the covered fraction of the unluckiest key, evaluates the theorem, and compares it with
   generic search.
2. Checks that bound against exact moments and against simulation, at small sizes.
3. Checks the proof's treatment of the search for a randomizer, exactly, on small domains.
4. Checks that its last game has no forgery, exhaustively, for tiny schemes in both modes, and
   that forgeries appear when any kind of target is left out.
5. Tests the proof's premises on SHRINCS's signer and verifier, and on faulty variants. The trace
   of hash calls depends on their argument orders, so it runs on ../shrincs/shrincs.py alone.

    python3 many_keys.py    (a few minutes)
"""

import hashlib
import random
import sys
from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil, comb, factorial, log2, pi, sqrt

import numpy as np

sys.path.insert(0, "../shrincs")
from reference import load

SEED = hashlib.shake_256(b"many keys").digest(48)


# A few-time scheme is (k, covers, digests): after n signatures, one few-time key covers at most
# covers(n) of its equally likely digests. covers is an increasing polynomial of degree k.
def fors(k, a):
    """SLH-DSA's few-time scheme: a digest opens one secret from each of k groups of 2^a."""
    return k, lambda n: n**k, 2 ** (k * a)


def pors(k, t):
    """The custom sets' few-time scheme: a digest opens any k of t secrets."""
    return k, lambda n: comb(k * n, k), comb(t, k)


# name, signatures per key, log2 of few-time keys, log2 of those not pruned, few-time scheme,
# bits in a randomizer, and whether the signer searches for it
SCHEMES = [
    ("SHRINCS, 5,777 B", 2**40, 45, 45, fors(10, 13), 128, False),
    ("  pruned to 1 in 2^13", 2**31, 45, 32, fors(10, 13), 128, True),
    ("SLH-DSA-128s, 7,856 B", 2**64, 63, 63, fors(14, 12), 128, False),
    ("Custom, 4,580 B", 2**40, 41, 41, pors(11, 81920), 256, True),
    ("SLH-DSA's algorithms, 4,144 B", 2**20, 20, 20, fors(12, 13), 128, False),
    ("Custom, 3,100 B", 2**20, 24, 24, pors(10, 73728), 256, True),
]


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def round_up(x):
    """To about 128 significant bits, which keeps the arithmetic short."""
    shift = x.denominator.bit_length() - x.numerator.bit_length() + 128
    return Fraction(ceil(x * 2**shift), 2**shift)


def from_cumulants(cumulant):
    moment = [Fraction(1)]
    for p in range(1, len(cumulant)):
        moment.append(sum(comb(p - 1, j - 1) * cumulant[j] * moment[p - j] for j in range(1, p + 1)))
    return moment


def moments(signatures, height, kept, few_time, top=24):
    """Upper bounds on E[C^p] for p = 0..top, where C is one key's covered fraction.

    C is at most a sum over few-time keys, whose signature counts are binomial and negatively
    associated. Its moments are therefore at most those of the compound Poisson sum whose
    j-th cumulant is the sum of the terms' j-th moments. The arithmetic is exact.
    """
    k, covers, digests = few_time
    cumulant = [None]
    for p in range(1, top + 1):
        differences, total = [covers(n) ** p for n in range(k * p + 1)], Fraction(0)
        for j in range(k * p + 1):  # Newton's series; E[comb(n, j)] = comb(signatures, j) / keys^j
            total += Fraction(differences[0] * comb(signatures, j), 2 ** (kept * j))
            differences = [b - a for a, b in zip(differences, differences[1:])]
        cumulant.append(total * 2**kept / (digests << height) ** p)
    return from_cumulants(cumulant)


def capped(signatures, height, kept, few_time, cap, top=40, more=60):
    """Splits C into the sum with every count capped, and the excess.

    Returns upper bounds on the moments of the first part, as above, and on the mean of the second.
    Rare large counts inflate the high moments of C, but not those of the capped sum.
    """
    k, covers, digests = few_time
    x = Fraction(signatures - cap - more, 2**kept)  # (1 - 2^-kept)^(signatures - n) <= e^-x
    decay = Fraction(ceil(2**64 / sum(x**j / factorial(j) for j in range(60))), 2**64)
    raw = [Fraction(comb(signatures, n), 2 ** (kept * n)) for n in range(cap + more + 3)]
    scale = digests << height
    cumulant = [None] + [
        (sum(covers(n) ** p * raw[n] * decay for n in range(cap + 1)) + covers(cap) ** p * raw[cap + 1])
        * 2**kept
        / scale**p
        for p in range(1, top + 1)
    ]
    last = [covers(n) * raw[n] for n in (cap + more + 1, cap + more + 2)]
    assert 2 * last[1] <= last[0]  # the ratio of consecutive terms only falls from here on
    excess = sum((covers(n) - covers(cap)) * raw[n] * decay for n in range(cap + 1, cap + more + 1))
    return from_cumulants([None, *map(round_up, cumulant[1:])]), (excess + 2 * last[0]) * 2**kept / scale


def log_epsilon(moment, keys, floor=Fraction(1, 2**127)):
    """By Jensen's inequality, E[max(floor, C_1, ..., C_keys)]^p <= floor^p + keys * E[C^p]."""
    low = lg(floor) if floor else -np.inf
    return min(np.logaddexp2(p * low, log2(keys) + lg(m)) / p for p, m in enumerate(moment) if p)


def best(splits, keys, floor):
    """The least of the bounds on E[max(floor, C_1, ..., C_keys)], over the caps."""
    return min(2 ** log_epsilon(m, keys, floor) + keys * float(excess) for m, excess in splits)


def at_least(signatures, height, kept, k, a, keys):
    """A lower bound on E[max(C_1, ..., C_keys)] for FORS, from the most used few-time key alone."""
    p, total = 2.0**-kept, 0
    mean = lambda n: (1 - (1 - 2.0**-a) ** n) ** k  # the mean fraction covered after n uses
    for n in range(1, 60):
        exactly = comb(signatures, n) / 2 ** (kept * n) * (1 - p) ** signatures  # at most P(count >= n)
        some = -np.expm1(-exactly * 2**kept * keys)  # counts are negatively associated
        total += some * (mean(n) - mean(n - 1))
    return log2(total) - height


def generic_search(q=2.0**-5, steps=2000):
    """The success of generic search on SHRINCS with q * 2^128 queries, over the bound q * 2^128 / 2^127.

    It first finds a root whose 32 digits are the signed ones with one lowered and another raised,
    and then a preimage of one link: the signer's own, or a chance one.
    """
    near = ratio = 0
    t = (np.arange(steps) + 0.5) * q / steps * 2.0**128  # the time at which the root is found
    rest = q - t / 2.0**128
    for low, high in product(range(33), repeat=2):  # digits equal to 0 and to 15
        if (mid := 32 - low - high) >= 0:
            weight = comb(32, low) * comb(32 - low, high) * 14**mid / 16**32
            roots = (mid + high) * (mid + low) - mid
            density = roots / 2.0**128 * np.exp(-roots * t / 2.0**128) * q / steps * 2.0**128
            near += weight * roots
            ratio += weight * (density * (1 - (1 - rest) * np.exp(-rest))).sum() / (2 * q)
    print(f"\nGeneric search on SHRINCS: a nearby root takes 2^{128 - log2(near):.1f} hashes")
    print(f"  classical: 2^{128 + log2(q):.0f} queries succeed with {ratio:.2f} of the probability q / 2^127")
    grover = [log2(pi / 4 * sqrt(2.0**128 / m)) for m in (1, 2, 3)]
    print("  quantum: 2^%.1f, 2^%.1f or 2^%.1f Grover iterations for 1, 2 or 3 preimages" % tuple(grover))
    return near, ratio, grover


def levels(sigma, eps, guess=0, equal=0):
    """log2 q at which the theorem's classical and quantum bounds reach 1. The last two terms are from_phrases's."""
    quantum = 2 * (sqrt(guess) + sqrt(sigma) + 2**-64 + sqrt(eps)) / sqrt(1 - equal)
    return -log2((guess + sigma + eps) / (1 - equal)), -log2(quantum)


def theorem():
    """Prints the theorem's figures for each scheme and number of keys."""
    print("Bits of security, classical / quantum: log2 q at which the theorem's bound reaches 1.")
    print("Every key signs up to its limit. C is the fraction of digests covered under one key.\n")
    head = f"{'':30}{'limit':>8}{'mean C':>11}" + "".join(f"{f'2^{u} keys':>15}" for u in (0, 27, 32, 40))
    print(head)
    unlucky, phrases = [], []
    for name, signatures, height, kept, few_time, bits, searches in SCHEMES:
        m = moments(signatures, height, kept, few_time)
        splits = [(m, 0)] + [capped(signatures, height, kept, few_time, cap) for cap in range(4, 40)]
        start, rows = f"{name:30}{f'2^{log2(signatures):.1f}':>8}  2^{lg(m[1]):.2f}", ["", ""]
        guess = Fraction(1, 2**bits)
        sigma = float(guess) * searches
        for u in 0, 27, 32, 40:
            eps = float(guess) + best(splits, 2**u, Fraction(1, 2**127) - guess)
            rows[0] += "%8.1f /%5.1f" % levels(sigma, eps)
            rows[1] += f"{f'2^{log2(best(splits, 2**u, Fraction(0))):.2f}':>15}"
            if u == 27:
                phrases.append(f"{name:30}" + "".join(from_phrases(sigma, eps, 2.0**u, k) for k in (256, 128)))
        print(start + rows[0])
        unlucky.append(start + rows[1])
    print("\nUpper bound on the mean of the unluckiest key's C\n", head, *unlucky, sep="\n")
    low = "".join(f"{f'2^{at_least(2**20, 20, 20, 12, 13, 2**u):.2f}':>15}" for u in (0, 27, 32, 40))
    print(f"{'Lower bound, 4,144 B':49}{low}")
    print("\nKeys derived from the phrases of 2^27 wallets, with 256 and 128 bits\n", *phrases, sep="\n")


def from_phrases(sigma, eps, wallets, kappa):
    """The theorem's figures with the terms for guessing a phrase and for two equal phrases."""
    return "%8.1f /%5.1f" % levels(sigma, eps, wallets / 2**kappa, wallets**2 / 2 ** (kappa + 1))


def signers_calls():
    """Distinct SHA-256 calls of 2^27 signers at the stateless limit, beside Theorem 25 of note 000012."""
    few_time, tree = 10 * (3 * 2**13 - 1), 512 * (35 * 16 + 1) + 511
    calls = 2**27 * (2**40 * few_time + sum(2 ** (9 * j) for j in range(5)) * tree)
    print(f"\nDistinct hashes of 2^27 signers at the stateless limit: about 2^{log2(calls):.1f}")
    limit = (128 - log2(22)) / 1.5
    print(f"  22 s^(3/2) / 2^128 reaches 1 at s = 2^{limit:.1f}")
    return calls, limit


def parameters():
    """Checks the parameters above against SHRINCS's constants and the timed sets of Appendix J."""
    ref = load()
    height, k, a = ref.SPHX_LAYER_COUNT * ref.SPHX_XMSS_HEIGHT, ref.SPHX_FORS_COUNT, ref.SPHX_FORS_HEIGHT
    assert (height, k, 2 ** (k * a)) == (SCHEMES[0][2], *SCHEMES[0][4][::2])
    rows = open("../frontier/compare.out").read().split("parameters\n")[1].splitlines()[:7]  # the hash-based sets
    timed = {row.split()[-18]: row.split()[-8:] for row in rows}
    for size, (_, _, height, _, few_time, *_) in ("4580", SCHEMES[3]), ("4144", SCHEMES[4]), ("3100", SCHEMES[5]):
        h, *_, k, t, m = map(int, timed[size])
        assert (h, k, comb(t, k) if m else (t // k) ** k) == (height, *few_time[::2])


def allowed(leaves, limit):
    """Which rows of PORS leaves (heap indices) are distinct and need at most 'limit' authentication nodes."""
    depth = np.log2(leaves).astype(np.int64)
    path = np.sort(leaves << 31 - depth, axis=1)
    differ = path[:, 1:] ^ path[:, :-1]
    shared = 31 - np.log2(np.maximum(differ, 1)).astype(np.int64)
    return (differ > 0).all(1) & (depth.sum(1) - shared.sum(1) - leaves.shape[1] + 1 <= limit)


def disallowed(k=10, t=73728, limit=97, height=24):
    """Samples the covered digests that the 3,100-byte set's verifier allows, at a much used few-time key."""
    rng = np.random.default_rng(1)
    draws = (t + rng.integers(0, t, (2**20, k)) for _ in range(12))
    usable = np.concatenate([x[allowed(x, limit)] for x in draws])
    print(f"\nCustom, 3,100 B: the verifier allows 1 digest in 2^{log2(12 * 2**20 / len(usable)):.1f}")
    for n in 7, 8, 9, 10:
        counts = []
        for _ in range(40):
            opened = np.unique(usable[rng.choice(len(usable), n, replace=False)])
            picks = rng.random((2**15, len(opened))).argsort(1)[:, :k]
            counts.append(allowed(opened[picks], limit).mean() * comb(len(opened), k))
        uses = 2**27 * 2**height * comb(2**20, n) / 2 ** (height * n)
        c = [log2(x) - log2(comb(t, k)) - height for x in (comb(k * n, k), np.mean(counts), max(counts))]
        print(
            f"  a few-time key used {n} times (at most 2^{log2(uses):.1f} expected among 2^27 keys) adds to C:"
            " bound 2^%.1f, sampled mean 2^%.1f, largest of 40 2^%.1f" % tuple(c)
        )


def exact_moments(signatures=5, height=2, k=2, a=2, cap=2):
    """Compares both bounds on moments with the exact moments of the sums that they bound."""
    scheme, whole, part = (signatures, height, height, fors(k, a)), [0] * 7, [0] * 7
    for uses in product(range(2**height), repeat=signatures):
        counts = Counter(uses).values()
        for exact, most in (whole, signatures), (part, cap):
            c = Fraction(sum(min(n, most) ** k for n in counts), 2 ** (height + k * a))
            for p in range(7):
                exact[p] += c**p / 2 ** (height * signatures)
    bound, (low, excess) = moments(*scheme, top=6), capped(*scheme, cap, top=6, more=1)
    assert bound[1] == whole[1] and excess >= whole[1] - part[1]
    print("\nExact moments 1 to 6 for a small key, over their bounds")
    for name, exact, above in ("whole", whole, bound), ("capped", part, low):
        assert all(e <= b for e, b in zip(exact, above))
        print(f"  {name}:", *(f"{float(e / b):.2f}" for e, b in zip(exact[1:], above[1:])))
    # The cumulants, summed directly over the binomial law of one few-time key's count.
    law = [Fraction(comb(64, n) * 63 ** (64 - n), 64**64) for n in range(65)]
    for most, found in (64, moments(64, 6, 6, fors(k, a), 6)), (1, capped(64, 6, 6, fors(k, a), 1, 6, 10)[0]):
        terms = [Fraction(min(n, most) ** k, 2 ** (6 + k * a)) for n in range(65)]
        direct = from_cumulants([None] + [64 * sum(w * x**p for w, x in zip(law, terms)) for p in range(1, 7)])
        assert direct == found if most == 64 else all(d <= f for d, f in zip(direct, found))


def simulation(signatures=32, height=6, k=4, a=8, keys=256, runs=100):
    """Compares the bounds on the unluckiest key's covered fraction with its simulated mean."""
    rng = random.Random(1)

    def covered():
        total = 0
        for n in Counter(rng.getrandbits(height) for _ in range(signatures)).values():
            count = 1
            for _ in range(k):
                count *= len({rng.getrandbits(a) for _ in range(n)})
            total += count
        return Fraction(total, 2 ** (height + k * a))

    seen = lg(sum(max(covered() for _ in range(keys)) for _ in range(runs)) / runs)
    scheme = signatures, height, height, fors(k, a)
    splits = [(moments(*scheme), 0)] + [capped(*scheme, cap, more=12) for cap in range(2, 12)]
    bound = log2(best(splits, keys, Fraction(0)))
    low = at_least(signatures, height, height, k, a, keys)
    assert low < seen < bound
    print(f"\nUnluckiest of {keys} small keys: simulated 2^{seen:.2f}, bounds 2^{low:.2f} and 2^{bound:.2f}")


def search(randomizers, digests, usable, first_change=True, uniform=True):
    """Statistical distance between two laws of (one message's hash table, the signer's randomizer).

    Real: the signer takes a uniform randomizer among those with a usable digest (one below
    'usable'), and the proof's first change then makes one more uniform position usable.
    Planted: the randomizer is uniform, its digest is uniform and usable, and the rest is uniform.
    A signer that is not 'uniform' takes the least usable randomizer, against condition 4.
    """
    law = Counter()
    for table in product(range(digests), repeat=randomizers):
        good = [r for r, d in enumerate(table) if d < usable]
        taken = good if uniform else good[:1]
        for extra, d in product(range(randomizers), range(usable)):
            planted = table[:extra] + (d,) + table[extra + 1 :]
            changed = table if extra in good or good and not first_change else planted
            for r in taken or [extra]:
                law[changed, r] += Fraction(1, len(taken) or 1)
            law[planted, extra] -= 1
    return sum(map(abs, law.values())) / (2 * digests**randomizers * randomizers * usable)


def searches():
    print("\nDistance between a searched and a planted randomizer")
    for case in (4, 4, 1), (5, 5, 2), (7, 3, 2), (10, 2, 1):
        assert search(*case) == 0
        print(
            "  %d randomizers, %d digests, %d usable:" % case,
            f"exactly 0 after the first change, {float(search(*case, False)):.2f} without it,",
            f"{float(search(*case, True, False)):.2f} if the signer takes the least randomizer",
        )


class Game:
    """A tiny key with 2-bit values, and the rigged oracle of the proof's last game.

    'without' names one kind of target to leave out, as a control.
    """

    values, digits = range(4), {1: (0, 1), 2: (1, 0)}  # the counter hashes that WOTS+C accepts

    def __init__(self, seed, without):
        self.rng, self.without = random.Random(seed), without
        self.value, self.inputs, self.kept, self.targets, self.public = {}, {}, {}, {}, set()

    def add(self, position, kind, *below):
        """The value at a position: a hash of the given kind, or a PRF output if nothing is below."""
        self.value[position], self.inputs[position] = self.rng.choice(self.values), (kind, below)
        return position

    def two_chains(self, name, length):
        for c, step in product((0, 1), range(length)):
            self.add((name, c, step), "link", *[(name, c, step - 1)][:step])
        return self.add(name, "leaf", (name, 0, length - 1), (name, 1, length - 1))

    def grind(self, name, signed):
        """The counter search of a WOTS+C key, which can fail, and the links that it makes public."""
        for counter in range(3):
            y = self.kept["counter", name, signed, counter] = self.rng.choice(self.values)
            if y in self.digits:
                self.targets["counter", name] = {y}
                self.public.update((name, c, step) for c, step in enumerate(self.digits[y]))
                return

    def close_public(self):
        for position, (kind, below) in self.inputs.items():  # in order of computation
            if below and self.public.issuperset(below):
                self.public.add(position)
                self.kept[(kind, position, *map(self.value.get, below))] = self.value[position]
        for position in self.public:
            own = self.inputs[position][0]
            for kind in {"link"} if own == "link" else {own} if self.without == "other kind" else {"leaf", "node"}:
                self.targets[kind, position] = {self.value[position]}

    def h(self, kind, position, *x, outputs=values):
        """The rigged oracle, on which only a kept call returns a target."""
        if (x := (kind, position, *x)) not in self.kept:
            avoid = () if kind == self.without else self.targets.get((kind, position), ())
            self.kept[x] = self.rng.choice([y for y in outputs if y not in avoid])
        return self.kept[x]

    def ends(self, name, length, steps, x):
        """Hashes two opened links to the ends of their chains, and those to the key's root."""
        x = list(x)
        for c in 0, 1:
            for step in range(steps[c] + 1, length):
                x[c] = self.h("link", (name, c, step), x[c])
        return self.h("leaf", name, *x)

    def climb(self, nodes, parent, right):
        """Counts the ways to reach each value of the parent, over all siblings."""
        found = Counter()
        for (x, ways), sibling in product(nodes.items(), self.values):
            found[self.h("node", parent, *((sibling, x) if right else (x, sibling)))] += ways
        return found


def stateless_game(seed, without=None):
    """Returns (valid, issued) signature counts in the last game, for the stateless mode.

    The bottom layer has WOTS+C keys, one of them pruned, and the top layer has keys with a checksum.
    A few-time key has two chains, and the verifier disallows some digests.
    """
    g = Game(seed, without)
    values = g.values

    def leaf(layer, i):
        name = layer, i
        if name == (0, 3):
            return g.add(name, "pruned")
        below = tree(0, i) if layer else g.two_chains(("few", i), 3)
        g.public.add(below)
        if not layer:
            g.grind(name, g.value[below])
            return g.two_chains(name, 2)
        g.public.update([(name, 0, g.value[below]), (name, 1, 3 - g.value[below])])
        return g.two_chains(name, 4)

    def tree(layer, t):
        root = g.add(("root", layer, t), "node", leaf(layer, 2 * t), leaf(layer, 2 * t + 1))
        g.public.update([root, *g.inputs[root][1]])
        return root

    def opened(i, j):
        return {(("few", i), 0, j), (("few", i), 1, 2 - j)}

    top, digests, usable = tree(1, 0), list(product(values, values)), list(product(range(3), range(3)))
    drawn = g.rng.choices(usable, k=3)  # the third is never requested
    g.public.update(*(opened(*d) for d in drawn))
    g.close_public()
    covered = {d for d in usable if opened(*d) <= g.public}
    g.targets["message", None] = set(drawn) if without == "mixed digests" else covered
    g.kept.update({("message", None, g.rng.choice(values), m): drawn[m] for m in (0, 1)})
    if without == "pruned":
        del g.targets["leaf", (0, 3)]

    valid, links = 0, list(product(values, values))
    for m, r in product(range(4), values):
        i, j = g.h("message", None, r, m, outputs=digests)
        roots, leaves = Counter(g.ends(("few", i), 3, (j, 2 - j), x) for x in links if j < 3), Counter()
        for root, counter, x in product(roots, range(3), links):
            if steps := g.digits.get(g.h("counter", (0, i), root, counter)):
                leaves[g.ends((0, i), 2, steps, x)] += roots[root]
        roots, leaves = g.climb(leaves, ("root", 0, i // 2), i % 2), Counter()
        for root, x in product(roots, links):
            leaves[g.ends((1, i // 2), 4, (root, 3 - root), x)] += roots[root]
        valid += g.climb(leaves, top, i // 2)[g.value[top]]
    return valid, sum(("counter", (0, i)) in g.targets for i, _ in drawn[:2])


def stateful_game(seed, without=None):
    """The same for the stateful mode: a balanced or unbalanced tree of depth 2, or a constant root.

    The verifier takes any position down to depth 3 for a leaf. One real leaf is left unused.
    """
    g = Game(seed, without)
    values, shape, leaves = g.values, seed % 3, []

    def node(depth, i):
        at = depth, i
        g.public.add(at)
        if shape == 2:
            return g.add(at, "constant")
        if depth < 2 and not (shape == 1 and i == 1):
            return g.add(at, "node", node(depth + 1, 2 * i), node(depth + 1, 2 * i + 1))
        digest = g.rng.choice(values)
        g.targets["message", at] = {digest}
        g.grind(at, digest)
        if leaves:  # the first leaf is never requested
            g.kept["message", at, g.rng.choice(values), g.rng.choice(values)] = digest
        leaves.append(at)
        return g.two_chains(at, 2)

    root = node(0, 0)
    g.close_public()
    valid = 0
    for depth in 1, 2, 3:
        for i, m, r in product(range(2**depth), values, values):
            digest, found = g.h("message", (depth, i), r, m), Counter()
            for counter, x in product(range(3), product(values, values)):
                if steps := g.digits.get(g.h("counter", (depth, i), digest, counter)):
                    found[g.ends((depth, i), 2, steps, x)] += 1
            for up in range(1, depth + 1):
                found = g.climb(found, (depth - up, i >> up), i >> up - 1 & 1)
            valid += found[g.value[root]]
    return valid, sum(("counter", at) in g.targets for at in leaves[1:])


def last_games(keys=1000):
    print(f"\nLast game, {keys:,} tiny keys, every possible signature")
    common = "link", "leaf", "node", "counter", "message"
    for game, controls in (stateless_game, ("pruned", "mixed digests")), (stateful_game, ("other kind",)):
        counts = [game(seed) for seed in range(keys)]
        assert all(valid == issued for valid, issued in counts)
        print(f"  {game.__name__.split('_')[0]}: only the {sum(c[1] for c in counts):,} issued verify")
        forged = {c: sum(v > i for v, i in (game(seed, c) for seed in range(100))) for c in common + controls}
        assert all(forged.values())
        print("    keys of 100 forged, by target left out:", ", ".join(f"{c} {n}" for c, n in forged.items()))


OWN = open("../shrincs/shrincs.py").read()
SMALL = dict(SPHX_LAYER_COUNT=3, SPHX_XMSS_HEIGHT=2, SPHX_FORS_HEIGHT=2, SPHX_FORS_COUNT=3)
HASHES = "F", "H", "T_sl", "T_sf", "T_k"


def tweaks(structure, text=OWN):
    """Tests conditions 1, 2, 4 and 5 on the calls of a whole key, cut down to 64 few-time keys.

    It traces the signer, and then the verifier on made-up signatures for every kind of position.
    """
    ref = load(text, **SMALL)
    honest, used_at, called, secrets, kinds, randomizers = {}, {}, set(), {}, {}, {}
    run, feeds, verifying = {}, {}, []
    # Position of the public seed among each function's arguments.
    seed_at = dict(
        F=0, H=0, T_sl=0, T_sf=0, T_k=0, H_grind=0, PRF=0, H_msg_sl=1, H_msg_sf=1, PRF_msg_sl=1, PRF_msg_sf=1
    )

    def traced(name, original):
        def call(*args):
            called.add(name)
            out = original(*args)
            assert args[seed_at[name]] == SEED[32:]
            if name.startswith("PRF"):
                secret = args[name == "PRF"]
                assert not verifying and secrets.setdefault(name, secret) == secret
            if name.startswith("PRF_msg"):
                randomizers[out] = args[2:-1]
            if name.startswith("H_msg") and not verifying:  # R is derived for this position alone
                assert randomizers[args[0]] == args[3:-1]
            if name in ("PRF", "H_grind", *HASHES):
                tweak = args[2 if name == "PRF" else 1].serialize()
                family = name if name not in HASHES else "hash"
                assert kinds.setdefault(tweak[9], family) == family  # no type serves two oracles
            if name == "PRF":
                assert honest.setdefault(tweak, (name, out)) == (name, out)
                assert used_at.setdefault(out + b"PRF", tweak) == tweak
            if name in HASHES:
                at, x = tweak, args[2]
                if tweak[9] in (ref.SF_WOTS_C_PK, ref.SF_FXMSS_TREE):
                    at = tweak[:9]  # leaf and node hashes share a position
                if verifying:
                    assert at not in verifying
                    verifying.append(at)
                else:
                    assert honest.setdefault(at, (name, x)) == (name, x)
                for i in range(0, len(x), 16):
                    assert verifying or used_at.setdefault(x[i : i + 16], (at, i)) == (at, i)
                    if below := run.get(x[i : i + 16]):  # the same position feeds the same slot, always
                        assert feeds.setdefault(below, (tweak, i)) == (tweak, i)
                        assert feeds.setdefault((tweak, i), below) == below
                run[out] = at
            return out

        return call

    for name in seed_at:
        setattr(ref, name, traced(name, getattr(ref, name)))
    sk, pk = ref.shrincs_keygen(SEED, bytes(structure))
    roots = run[pk[16:32]], run[pk[32:]]
    size = [len(ref.shrincs_sign(b"%d" % i, b"", sk, i if i < 2 else None, None)) for i in range(400)][-1]
    assert called == set(seed_at) and sum(name == "T_k" for name, _ in honest.values()) == 64
    # One message at two positions has two randomizers, and one randomizer two digests.
    assert len({ref.shrincs_sign(b"", b"", sk, i, None)[1:17] for i in (2, 3)}) == 2
    verifying.append(None)
    assert len({ref.H_msg_sf(*[SEED[32:]] * 3, *at, b"") for at in ((250, 1), (250, 2), (251, 1))}) == 3
    rng, reached = random.Random(1), 0
    for depth in [0] * 100 + [1, 2, 5, 6, 7, 8, 9, 63, 64, 65, 255] * 20:
        width = (min(depth, 64) + 7) // 8
        index = rng.getrandbits(rng.choice([1, min(depth, 64), 8 * width])).to_bytes(width, "big") if depth else b""
        run.clear()
        verifying[1:] = []
        for _ in range(400):  # until the digits have the right sum, if the index is in range
            rest = rng.randbytes(16) + index + rng.randbytes(514 + 16 * depth if depth else size - 17)
            assert not ref.shrincs_verify(b"", bytes([255 - depth]) + rest, b"", pk)
            if verifying[1:]:
                break
        if verifying[1:]:  # whatever the verifier computes ends at the position of the root
            assert verifying[-1] == roots[depth > 0]
            reached += 1
    assert reached > 250
    return len(honest), reached


# Faults in shrincs.py that break a condition. The test must notice each.
FAULTS = {
    "no range check on the index": ("if index >= 2**depth:", "if False:"),
    "chain tweak without the link": ("SF_WOTS_C_HASH, 0, chain, link)", "SF_WOTS_C_HASH, 0, chain, 0)"),
    "chain tweak without the key": ("SL_WOTS_TW_HASH, keypair, chain, link)", "SL_WOTS_TW_HASH, 0, chain, link)"),
    "tree tweak without the layer": ("address(layer, tree, SL_XMSS_TREE", "address(0, tree, SL_XMSS_TREE"),
    "node tweak without the index": ("address(height, index, SF_FXMSS_TREE", "address(height, 0, SF_FXMSS_TREE"),
    "one secret for all chains": ("SL_WOTS_TW_PRF, keypair, chain, 0)", "SL_WOTS_TW_PRF, keypair, 0, 0)"),
    "PRF under a hash's type": ("SL_WOTS_TW_PRF, SL_FORS_PRF = 5, 6", "SL_WOTS_TW_PRF, SL_FORS_PRF = 5, 4"),
    "counter hash under a hash's type": ("= 16, 17, 18, 21, 22", "= 16, 17, 18, 21, 16"),
    "randomizer without the position": ("pk_seed + position(height, index) + message", "pk_seed + message"),
    "digest without the position": ("at = position(height, index)", 'at = b""'),
}


def faults():
    """Runs the test above on faulty copies of our own implementation."""
    for name, (old, new) in FAULTS.items():
        assert OWN.count(old) == 1
        try:
            tweaks([1, 5], OWN.replace(old, new))
        except AssertionError:
            continue
        raise SystemExit(f"not noticed: {name}")
    print(f"  the same test rejects all {len(FAULTS)} faulty variants of shrincs.py")


def premises():
    """Tests conditions 1, 2, 4 and 5 on SHRINCS."""
    print("\nSHRINCS's signer and verifier, traced in shrincs.py")
    for structure in [0, 255], [1, 5]:
        print(
            f"  shape and depth {structure}: every call has the public seed, each of %s tweaks has one input,"
            " no value repeats, and %s made-up signatures keep every position in place" % tuple(f"{n:,}" for n in tweaks(structure))
        )
    faults()
    print("\nSHRINCS's verifier")
    ref = load()
    sk, pk = ref.shrincs_keygen(SEED, bytes([ref.FXMSS_SHAPE_UNBALANCED, 70]))
    for counter in 0, 8, 69, None:
        s = ref.shrincs_sign(b"m", b"", sk, counter, None)
        assert ref.shrincs_verify(b"m", s, b"", pk)
        # Every bit of the header, one bit of each later byte, and both changes of length.
        flips = [(i, b) for i in range(len(s)) for b in (range(8) if i < 32 else [i % 8])]
        changed = [s[:i] + bytes([s[i] ^ 1 << b]) + s[i + 1 :] for i, b in flips] + [s[:-1], s + b"\0"]
        assert not any(ref.shrincs_verify(b"m", c, b"", pk) for c in changed)
        print(f"  all {len(changed):,} changes to a {len(s):,}-byte signature are rejected")


if __name__ == "__main__":
    parameters()
    theorem()
    signers_calls()
    generic_search()
    disallowed()
    exact_moments()
    simulation()
    searches()
    last_games()
    premises()
