"""Counts for the binary-field proof: the verifier's work in a circuit, proof bytes, positions and round errors.

The protocol is Section 3.4 of notes/zero-knowledge/hiding-binary-iop.md, with the partial cube of its
Section 3.5 and the accumulator of its Section 4.8. The counts follow verify.rs and recursion.rs of
code/short-proofs/blake3-leaf-proof/hashes line by line; check_model.py compares them with that program.
"""
from dataclasses import dataclass
from math import ceil, comb, log2, sqrt


def up(a, b):
    return -(-a // b)


@dataclass(frozen=True)
class Hash:
    """A compression function as the circuit sees it. All widths are in 64-bit words, except sigma."""
    name: str
    core: int     # words for the results of its additions
    inputs: int   # chaining value and message block
    block: int    # message block of the whole hash, or 0 if the raw function is the oracle
    sigma: int    # bytes of a digest
    e: int        # words of a field element
    chunk: int = 0  # longest input that the whole hash chains without a tree (0: no limit)

    @property
    def dw(self):  # words of a digest
        return up(self.sigma, 8)

    @property
    def out(self):  # output words: the whole hash needs its chaining value
        return self.inputs - self.block if self.block else self.dw

    @property
    def arity(self):
        return min(4, (self.block or self.inputs) // self.dw)

    @property
    def public(self):  # public words
        return 8 if self.dw <= 4 else 16

    @property
    def used(self):  # words of a block before the spare ones: core, inputs, selected child, outputs, 8 for tag, control, adder
        return up(self.core, self.public) * self.public + self.inputs + self.dw + self.out + 8

    @property
    def lw(self):  # log2 of the words that a block has room for
        return (self.used - 1).bit_length()

    @property
    def zp(self):  # log2 of the positions of the zone of a hiding shape
        return 9 if self.lw > 8 or self.e > 3 else 8


def additions(rounds, word_bits):
    """Words for the additions of BLAKE: eight mixing steps a round, six additions each, one result each."""
    return rounds * 8 * 6 * word_bits // 64


BLAKE3, BLAKE2B = additions(7, 32), additions(12, 64)


@dataclass(frozen=True)
class Shape:
    nb: int        # log2 of the blocks in the cube
    rows: int      # R
    lanes: int
    salt: int      # words of salt in a level-0 leaf; 0 for a plain shape
    binary: bool
    levels: tuple  # (k, d, t, g) for each level
    n_fin: int = 0  # length of the final vector; 0 for the full cube

    def m(self, h, l):
        return self.nb + h.lw - sum(v[0] for v in self.levels[: l + 1])

    def fin(self, h):
        return self.n_fin or 1 << self.m(h, len(self.levels) - 1)

    def length(self, h, l):  # message length at level l
        return self.fin(h) << self.m(h, l) - self.m(h, len(self.levels) - 1)

    def leaf(self, h, l):  # words of a leaf
        return h.e << self.levels[l][0] if l else self.rows + (h.e + self.salt if self.salt else 0)


class Count:
    """Hash calls, multiplications, equalities of words, spare words used and set free, and bytes read."""

    def __init__(self, h):
        self.h, self.calls, self.mul, self.eq, self.aux, self.free, self.alu, self.bytes = h, 0, 0, 0, 0, 0, 0, 0

    def call(self, n, wired, select=False):
        self.calls += n
        self.eq += wired + 2 * n + select * n * self.h.dw  # the tag and the control word are always wired
        self.free += (not select) * n * self.h.dw

    def muls(self, n, words=None):
        self.mul += n
        self.aux += n * (self.h.e if words is None else words)

    def absorb(self, w, wired=False):
        """The state takes w more words."""
        h = self.h
        if not h.block:
            n = up(w, h.inputs - h.dw)
            self.call(n, n * h.inputs - w * (not wired))
            return
        part = h.chunk - h.dw if h.chunk else max(w, 1)
        for x in [part] * (w // part) + [w % part] * (w % part > 0):
            n = up(h.dw + x, h.block)
            self.call(n, n * h.inputs - x * (not wired))

    def message(self, elements):
        self.absorb(elements * self.h.e)
        self.bytes += 8 * elements * self.h.e

    def digest(self, extra=0):
        self.absorb(self.h.dw + extra)
        self.bytes += self.h.sigma + 8 * extra

    def rounds(self, n, padded=False):
        for _ in range(n):
            self.message(2)
            self.muls(2 + padded)

    def squeeze(self, n):
        self.call(n, n * self.h.inputs)

    def leaf_calls(self, w):
        h = self.h
        return up(w, h.block) if h.block else max(1, up(w - h.dw, h.inputs - h.dw))

    def opening(self, w, d, binary, times):
        """times paths: a leaf of w words under d index bits."""
        h, n = self.h, self.leaf_calls(w)
        self.call(times * n, times * (n * h.inputs - w))
        self.bytes += times * 8 * w
        ar = 2 if binary else h.arity
        steps = {2: (0, d), 3: (d // 3, d % 3), 4: (d // 2, d % 2)}[ar]  # wide steps, then single bits
        wide_nodes, siblings = steps[0] * (2 if ar == 3 else 1), steps[0] * (4 if ar == 3 else 3)
        self.muls(times * wide_nodes, 1)
        self.call(times * wide_nodes, times * wide_nodes * (h.inputs - ar * h.dw), True)
        self.call(times * steps[1], times * steps[1] * (h.inputs - 2 * h.dw), True)
        self.bytes += times * (siblings + steps[1]) * h.sigma

    def lin(self):
        return up(self.eq, self.h.e)

    def weight(self):
        """Words that this work takes in a circuit; a block's idle adder gives three back."""
        return self.calls * (self.h.used - 3) + self.aux - self.free


def fold(n, rounds):
    total = 0
    for _ in range(rounds):
        n = up(n, 2)
        total += n
    return total


def eq_table(variables, n):
    total, size = 0, 1
    for b in reversed(range(variables)):
        total += size * (b + 1 < variables)
        size = min(2 * size, up(n, 1 << b))
    return total


def front(c, s):
    """Steps 0 to 9, and the part of the final weight that does not depend on the later levels."""
    h, z, ln, k0 = c.h, bool(s.salt), s.lanes, s.levels[0][0]
    ng, lb, pb, nv = s.nb + h.lw - 6, h.lw + 6, h.public.bit_length() - 1, h.lw + s.nb
    c.absorb(h.public, True)
    c.digest(s.leaf(h, 0) - 1 if z else 0)                       # step 0: root and the string a
    c.muls(ng + ln - 1)
    c.message(63); c.muls(6 + 62 + 1)                            # step 1
    for _ in range(6 + ng):
        c.message(2); c.muls(3)                                  # step 2
    if z:
        c.message(2); c.muls(3)                                  # step 3
    c.message(2 + 2 * ln)                                        # step 4
    c.muls(2 + 3 * ln + ln + 2 * (ln + 1) * (1 + z) + h.public)
    c.rounds(lb, z)                                              # step 5
    c.aux += h.e
    if z:
        c.message(1); c.muls(2)                                  # step 6
    c.message(64)                                                # step 7
    if h.block and not h.chunk:
        c.squeeze(1)  # BLAKE2b has no extended output: the challenge comes from a short call of its own
    c.squeeze(1); c.muls(64 + 127)
    c.rounds(k0, z); c.muls(eq_table(k0, s.rows))                # step 8
    if z:
        c.message(2); c.muls(2 + s.salt * (s.rows + h.e))        # step 9, and the salt's matrix
    c.aux += h.e                                                 # the final weight
    c.muls(pb - 1 + nv - pb - 1 + 2 + lb - 1 + 1)
    c.muls(31 * (nv + 2 * z + 2) + 32 * (nv + 2 * z + 1))
    if z:
        n2 = h.zp + k0
        rest = max(nv - n2 - 1, 0)
        pads = 2 * (6 + ng) + 2 + 2 * (ln + 1) + 2 * lb + 1 + 2 * k0
        assert 63 + pads < (1 << h.zp) - (3 << h.zp - 3), "too few pads"
        c.muls(2 * rest + 3 + 64 * (rest + n2 + 3))
        c.muls(eq_table(h.zp, 1 << h.zp) + 3 + pads + lb + k0 + 63 + 2)
    else:
        c.muls(64 * nv)
    c.muls(s.m(h, 0))
    c.mul += 1


def level(c, w, k, d, t, g, m, first, hiding, binary, next_k, n_fin):
    """The query round on one level and the rounds after it. next_k is 0 at the last level."""
    h = c.h
    if next_k:
        c.digest(); c.muls(m - 1)
    words = h.e * (1 if next_k else n_fin)
    c.bytes += 8 * words + 8
    if not h.block:
        mw = h.inputs - h.dw
        c.absorb(words - words % mw)
        c.call(1, h.inputs - words % mw - 1)
    elif h.dw + words < h.block:
        c.absorb(words + 1)
    else:
        c.absorb(words); c.absorb(1)
    n = up(g + t * d, 64)
    c.squeeze(up(max(0, n + h.e - h.out), h.out))
    c.muls(64 * n - g, 1); c.eq += n
    c.opening(w, d, binary, t)
    c.muls(t * (w - (h.e - 1) * hiding if first else (1 << k) - 1))
    c.absorb((t - 1) * h.dw, True); c.eq += h.dw
    points = t + bool(next_k)
    c.muls(points + points * (m - 1) + points + (next_k or m))
    c.rounds(next_k or m)
    if not next_k:
        c.muls(fold(n_fin, m))


def verify(h, s, c=None):
    c = c or Count(h)
    front(c, s)
    for l, (k, d, t, g) in enumerate(s.levels):
        nxt = s.levels[l + 1][0] if l + 1 < len(s.levels) else 0
        level(c, s.leaf(h, l), k, d, t, g, s.m(h, l), l == 0, bool(s.salt), s.binary, nxt, s.fin(h))
    return c


def claim_length(h, nb, ib):
    """Field elements of an accumulator: rows, matrix and circuit index, blocks, words, and the value."""
    return max(nb + h.lw - 6, h.lw + 6) + 4 + ib + nb + h.lw + 1


def merge(h, child, k, nb, ib, child_nb=None, child_ib=0, two=False):
    """A circuit that verifies k proofs of shape child; child_nb is set if they carry accumulators."""
    c, ng, lb = Count(h), max(nb + h.lw - 6, h.lw + 6), h.lw + 6
    size = claim_length(h, nb, ib)
    c.aux += h.dw + 1
    for _ in range(k):
        if two:
            c.muls(1, 1)
        if child_nb is None:
            c.aux += h.dw
        else:
            c.absorb(h.dw + h.e * claim_length(h, child_nb, child_ib))
            c.aux += 1; c.alu += 1; c.eq += 4
            c.muls(size - 1)                                     # the child's accumulator
        verify(h, child, c)
        c.muls(64 + 63 + fold(3, 4) + h.lw + 1 + ng - lb + 1 + ib + nb + h.lw)   # the hint v1
        c.muls(fold(4 * child.lanes, 4) + ng + 1 + ib + nb + h.lw)               # the hint v2
    c.absorb(k * (h.dw + 2 * h.e), True)
    c.muls(k * (2 + (child_nb is not None)) - 1)
    c.rounds(size - 1)
    c.aux += h.e; c.mul += 1
    c.absorb((k - 1) * h.dw, True)
    c.absorb(h.dw + h.e * size, True)
    c.eq += h.dw + 2
    return c


def code(n, degree, M):
    """Threshold A, list size L and the count B of Fact MCA (Section 4.1 there)."""
    A = ceil(sqrt(n * degree) * (1 + 1 / (2 * M)))
    while A * A <= n * degree:
        A += 1
    return A, n * (A - degree) // (A * A - n * degree), 8 / 3 * n * n * (M + 0.5) ** 3 / degree


def algebraic(h, s_nb, lanes, first, m_before, L, B):
    """The largest numerator, over the field size, among the rounds of Theorem 1 that a level's list enters."""
    q = 2.0 ** (64 * h.e)
    before = L * max((lanes + 1) << s_nb + h.lw - 6, 126, 3 * lanes + 3, 1 << 31) if first else comb(L, 2) << m_before
    return max(before, B * q / (q - 1) + 2 * L)


def round_error(h, s, Ms):
    """log2 of the largest round error of Theorem 1 there, with multiplicity Ms[l] at level l."""
    cs = [code(t << d, s.length(h, l) - 1, Ms[l]) for l, (_, d, t, _) in enumerate(s.levels)]
    worst = -1e9
    for l, ((k, d, t, g), (A, L, B)) in enumerate(zip(s.levels, cs)):
        assert A <= t << d
        after = cs[l + 1][1] if l + 1 < len(cs) else 1
        x, y = t * log2((A - 1) / (t << d)), log2((t + 1) * after) - 64 * h.e
        query = max(x, y) + log2(1 + 2.0 ** -abs(x - y)) - g
        other = log2(algebraic(h, s.nb, s.lanes, l == 0, s.m(h, l - 1) if l else 0, L, B)) - 64 * h.e
        worst = max(worst, query, other)
    return worst


def positions(h, s):
    """Positions and classes of a proof with binary trees: leaves, nodes, root chains and transcript."""
    c = Count(h)
    per_leaf = [1 if h.block else c.leaf_calls(s.leaf(h, l)) for l in range(len(s.levels))]
    trees = sum((t << d) * (x + 1) - t for x, (_, d, t, _) in zip(per_leaf, s.levels))
    paths = sum(t * (c.leaf_calls(s.leaf(h, l)) + d) for l, (_, d, t, _) in enumerate(s.levels))
    chain = verify(h, s).calls - paths  # an upper bound: every other call of the verifier
    return trees + chain, chain + sum(x + d for x, (_, d, _, _) in zip(per_leaf, s.levels))
