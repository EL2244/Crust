"""Parts of proofs/ogive.md that its scripts share: the circuit of a kit, and the opening of the first passing place."""
from itertools import combinations
from math import ceil

import numpy as np
from mpmath import mp, mpf

import committees_pool as cp

BITS = 80


def alias(lg, bits=BITS):
    """The alias table of the low part on 2^lg cells, by the rule of proofs/glaze-committees.md, and log2 of the excess of a mass."""
    n_, one = 1 << lg, 1 << bits
    ideal = [mpf(2) ** (-mpf(i) / n_) * (1 - mpf(2) ** (-mpf(1) / n_)) * 2 for i in range(n_)]
    n = [int(p * n_ * one) for p in ideal]
    n[0] += n_ * one - sum(n)
    excess = float(mp.log(max(mpf(x) / (n_ * one) / p - 1 for x, p in zip(n, ideal)), 2))
    thr, other, small, large = [0] * n_, list(range(n_)), [i for i in range(n_) if n[i] < one], [i for i in range(n_) if n[i] >= one]
    while small:
        s, g = small.pop(), large.pop()
        thr[s], other[s], n[g] = n[s], g, n[g] - (one - n[s])
        (small if n[g] < one else large).append(g)
    return thr, other, excess


class Kit(cp.Engine):
    """The circuit of a kit on replicated bits, for steps of ln 2 / 2^lg, a circle of 2^nb values and 'low' blocks under zero."""

    def __init__(e, seed, lg=4, nb=7, low=2, lie=None):
        super().__init__(seed, lie)
        e.lg, e.nb, e.low, e.chain = lg, nb, low, (1 << nb - lg) - low

    def monomials(e, x):
        mono = {(): e.one()}
        for size in range(1, len(x) + 1):
            for s in combinations(range(len(x)), size):
                mono[s] = x[s[0]] if size == 1 else e.dot([mono[s[:size // 2]]], [mono[s[size // 2:]]])
        return mono

    def table(e, mono, values):
        """A public function of the bits behind mono, as a sum of monomials."""
        a, k = list(values), max(map(len, mono))
        for b in range(k):
            a = [a[i] ^ (a[i ^ 1 << b] if i >> b & 1 else 0) for i in range(1 << k)]
        return np.bitwise_xor.reduce([mono[tuple(b for b in range(k) if i >> b & 1)] for i in range(1 << k) if a[i]] + [0 * e.one()])

    def adder(e, x, y, out):
        s, carry = [x[0] ^ y[0]], e.dot([x[0]], [y[0]])
        for j in range(1, len(x)):
            s.append(x[j] ^ y[j] ^ carry)
            if j < len(x) - 1 or out:
                carry = e.dot([x[j] ^ carry], [y[j] ^ carry]) ^ carry
        return s, carry

    def run(e):
        """(the number E, the masks of the three groups, the pieces of the verdict bits)."""
        lg, nb = e.lg, e.nb
        thr, other, _ = alias(lg)
        idx = [e.fresh() for _ in range(lg)]
        mono, values, zero = e.monomials(idx), [], []
        for m in range(BITS // 8):
            prefix = [e.one(), e.fresh()]
            for _ in range(7):
                prefix.append(e.dot([prefix[-1]], [e.fresh()]))
            values.append(e.dot([prefix[j] ^ prefix[j + 1] for j in range(8)], [e.table(mono, (x >> (BITS - 1 - 8 * m - j) & 1 for x in thr)) for j in range(8)]))
            zero.append(prefix[-1])
        before = [e.one(), zero[0]]
        for m in range(1, BITS // 8 - 1):
            before.append(e.dot([before[-1]], [zero[m]]))
        keep = values[0] ^ e.dot(before[1:], values[1:])
        al = [e.table(mono, (x >> b & 1 for x in other)) for b in range(lg)]
        low = [al[b] ^ e.dot([keep], [idx[b] ^ al[b]]) for b in range(lg)]
        e.chain_at, run = e.sent, [e.one(), e.fresh()]
        for _ in range(e.chain - 1):
            run.append(e.dot([run[-1]], [e.fresh()]))
        top = run[-1]
        low = [x ^ top ^ e.dot([x], [top]) for x in low]                     # at the top of the chain the low part is all ones
        hot = [run[j] ^ run[j + 1] for j in range(e.chain - 1)] + [run[-2]]
        high = [np.bitwise_xor.reduce([hot[j] for j in range(e.chain) if j + e.low >> b & 1] + [0 * e.one()]) for b in range(nb - lg)]
        bits = [e.fresh() for _ in range(nb)]                                # piece g of bit j is bit j of the mask of group g
        only = lambda j, g: bits[j] * (np.arange(3) == g)[:, None].astype(np.uint8)
        carry = [e.dot([only(j, 0) ^ only(j, 2)], [only(j, 1) ^ only(j, 2)]) ^ only(j, 2) for j in range(nb - 1)]
        start = [bits[0]] + e.adder(bits[1:], carry, False)[0]
        end, wrap = e.adder(start, low + high, True)
        cut, size = nb // 2, 1 << nb - nb // 2
        (ah, al), (bh, bl) = [(e.monomials(x[nb - cut:]), e.monomials(x[:nb - cut])) for x in (start, end)]
        below = lambda m, t: e.table(m, (int(i < t) for i in range(1 << cut)))
        at = lambda m, t: e.table(m, (int(i == t) for i in range(1 << cut)))
        upto = lambda m, t: e.table(m, (int(i <= t) for i in range(size)))
        e.verdict_at = e.sent
        b = [below(ah, v // size) ^ below(bh, v // size) ^ wrap ^ e.dot([at(ah, v // size), at(bh, v // size)], [upto(al, v % size), upto(bl, v % size - 1)]) for v in range(1 << nb)]
        number = lambda w: sum((x[0] ^ x[1] ^ x[2]).astype(int) << j for j, x in enumerate(w))
        return number(low + high) - (e.low << lg), sum(bits[j].astype(int) << j for j in range(nb)), np.array(b)


def kit_counts(lg, nb, low):
    """(bits that a party sends for a kit, products in the relations)."""
    cp.RUNS = 8
    k = Kit(1, lg, nb, low)
    k.run()
    return k.sent, k.slots


def pool_bytes(size, sent, slots):
    """As in committees_pool.py, with nothing to open at the end."""
    return cp.pool_bytes(size, sent, slots) - ceil(size * 9 / 8) - 64


class Late:
    """A shared bit of which only the layer is kept."""

    def __init__(x, at=0): x.at = at
    def __xor__(x, y): return Late(max(x.at, y.at))
    def __mul__(x, y): return x
    def __getitem__(x, i): return x
    def astype(x, kind): return 0
    __rmul__ = __mul__


class Layers(Kit):
    fresh = one = lambda e: Late()
    def dot(e, xs, ys): return Late(1 + max(x.at for x in (*xs, *ys)))


layers = lambda lg, nb, low: max(x.at for x in Layers(1, lg, nb, low).run()[2])
stage_bits = lambda s, nb: ((1 << nb) + 1) * s * (s + 1) // 2 + 2 * nb * s      # tables, their pads, and the masked counts of s places with their veils
