"""Messages, hash calls and helper values of the link (rounds X0 to X5, hiding form).

The protocol is that of lattice-digest-link.md, over E, and of local-merge-verifier.md, over F_Q.
A message is (words sent, words of challenge). Rounds that share a message are counted once.
"""

from dataclasses import dataclass
from math import comb, log2

from shapes import BLOCK_WORDS, Shape, step_calls, up


@dataclass
class Link:
    shape: Shape
    cells: int  # cells of U in use
    a: int  # log2 of the rows of U
    slots: int
    m_E: int
    prime_bits: int  # 0 for E
    digest_words: int  # public words that the first hash steps absorb beside x
    over_wallets: bool = False  # the children are wallet proofs, which have no link
    terms: int = 0  # terms of (X); 0 if the children have this link's dimensions
    idle_bits: int = 0  # bit planes of cells in use that are always zero

    def __post_init__(self):
        big = self.prime_bits > 0
        self.element = up(self.prime_bits, 64) if big else 2  # words of an element
        self.limbs = self.prime_bits // 32 + 1 if big else 1
        self.sum_words = self.limbs if big else 3  # words of one column's integer sums
        self.late = 4 * self.limbs if big else 12  # late columns
        self.nonce = 0 if big else 1  # rounds over E are ground
        self.hints_E = 3 if big else 2
        self.tree = 10 if big else 8  # log2 of the leaves of a joined tree
        self.columns = up(self.cells, 1 << self.a)
        self.terms = self.terms or self.slots * (not self.over_wallets) * ((1 << self.a) + self.columns + 400)
        # the trees of (X) must fit beside those of U
        self.c = max(
            (self.columns + self.late + 3).bit_length(),
            (self.terms + self.columns).bit_length() + self.tree - 4 - self.a,
        )
        self.n = self.a + self.c
        self.k = (self.hints_E * self.slots).bit_length()
        self.m_F = self.n - 2 + self.shape.b + 8 + 9
        self.tables = self.m_E // 6
        assert self.n >= self.shape.b + 2 and self.a + self.shape.b + 8 >= self.m_E - 3

    def prime_part(self):
        """X0 to X3, which also carry the fold over F and clause (Y)."""
        e, g, big = self.element, self.nonce, self.prime_bits > 0
        second = 19 if big else self.m_E // 2
        fold = [6] * (self.m_F - 4) + [15] * 4 + [0] * 99
        rounds = [2 * e] * (self.m_E - second) + [3 * e] * second + [2 * e] * self.n
        out = [(0, 3), (3 + g, (self.k + big) * e + 3 + g)]
        out += [(w + f + g, e + 3 + g) for w, f in zip(rounds, fold)]
        out += [((3 + big) * e + 15 + g, e + g)] + [(self.tables * e + g, e + g)] * (self.k - 1)
        return out + [(2 * self.tables * e + g, e + g)]

    def sums(self):
        """The integers mu, the value ka, and the sums, quotients and carries of the late columns."""
        words = (self.columns + self.late) * self.sum_words + self.element
        if self.prime_bits:
            return [(words + up(self.limbs, 2) + 1, 3 * self.limbs + 4)]
        return [(words + 1, 3)]

    def layer_sizes(self):
        """Variables of the layers of X4 below the two over j. The first joins the planes."""
        first = self.c + 4
        start = first + (1 if self.a % 2 else 2)
        return [first] + list(range(start, self.n + 3, 2))

    def forest(self):
        """X4, without the rounds that it shares with N2."""
        out = [(3 + 12, 3)] + [(12, 3)] * (self.c - 1) + [(12, 3)] + [(12, 3)] * self.c + [(48, 3)]
        sizes = self.layer_sizes()
        join = len(sizes) - self.tree // 2
        for i, v in enumerate(sizes):
            last = i == len(sizes) - 1
            degree = (3 if self.a % 2 else 5) if i == 0 else 5 if i == join else 4
            out += [(3 * degree, 3)] * (v - last * (self.shape.b + 2))
            if i == join:
                out[-5:] = [(21, 3)] * 5
            if not last:
                out.append((3 * ((2 if i == 0 and self.a % 2 else 4) + 8 * (i >= join) + 2 * (i == join)), 3))
        return out

    def handover(self):
        """X5 and X3': new messages, and (old, new) lengths of the base proof's messages that grow."""
        e, g, b, big = self.element, self.nonce, self.shape.b, self.prime_bits > 0
        keys = 28 if big else self.m_E - 3
        extra = [2 * e + g] * keys + [0] * 99
        new = [(6 + 3 * big + x, 3 + e + g) for x in extra[: self.a]] + [(3, 3)] * big
        new += [(6 + x, 3 + (e + g) * (x > 0)) for x in extra[self.a : self.a + b]]
        new += [(21, 3)] + [(6, 3)] * 17
        grown = [(6, 12)] * (b + 2) + [(18, 54)]
        grown += [(6, 6 + x) for x in extra[self.a + b : self.a + b + 8] if x]
        return new, grown

    def hint_words(self):
        """Hints that are not hashed: v_t, v_t', those of X3' and X5, and three of kind (Y)."""
        return 3 * (2 + 7 + 3) + (self.hints_E - 1) * self.element

    def messages(self):
        return self.prime_part() + self.sums() + self.forest() + self.handover()[0]

    def words(self):
        return sum(w for w, _ in self.messages()) + sum(y - x for x, y in self.handover()[1]) + self.hint_words()

    def calls(self):
        return (
            sum(step_calls(max(w, 1), c, 8) for w, c in self.messages())
            + step_calls(self.digest_words + 11)
            - step_calls(8)
            + sum(step_calls(y, 3) - step_calls(x, 3) for x, y in self.handover()[1])
        )

    def wires(self):
        """Products over the prime field in the verifier: the weights e_i; eq, late weights and copies for each
        column; the short tables of its hints; its rounds and carry automata."""
        rounds = self.m_E + self.k + self.n + self.m_E
        return (
            (1 << self.a)
            + 4 * self.columns
            + self.hints_E * self.tables * 64
            + 6 * rounds
            + (1000 if self.prime_bits else 500)
        )

    def helper_words(self):
        """Values over F that a parent writes down for one child: three words for each product of its verifier,
        copies of the points of (TF), the short tables of (X) and (Y), and the powers of the bases."""
        rounds = len(self.forest()) + self.m_F + self.a + 2 * self.shape.b + 17
        products = 6 * rounds + 16 * 2 * self.c + 13 * 64 + 14 * (self.shape.b + 8)
        half = 2 << (self.a + 1) // 2
        return 3 * (products + 8 * (self.m_F + 1) + 2 * half + 3 * 128 + (64 * self.limbs if self.prime_bits else 0))

    def child_blocks(self, data_words):
        """Blocks in a parent for one child of this kind: hash calls, then data, wires and helper values."""
        words = data_words + self.wires() * self.element + self.helper_words() + self.hint_words()
        return self.shape.calls() + self.calls() + up(words, BLOCK_WORDS)

    def mask_words(self):
        """XOR masks and offsets in the data region."""
        e = self.element
        return (
            (3 * self.m_E + 2 * self.n + self.tables * (self.k + 1)) * e
            + self.sums()[0][0]
            + 3 * 14 * len(self.layer_sizes())
            + 100
        )

    def additive_masks(self):
        own = sum(w for w, _ in self.forest()) + 6 * (self.m_F + self.a + 2 * self.shape.b + 10) + 9 * self.a
        return own // 3

    def tree_leaves(self):
        """Leaves that are not constant in the trees of (X): the children's weights and this proof's sums."""
        width = self.prime_bits or 126
        return self.terms * width + self.columns * 64 * self.sum_words

    def rounds(self, size, grind):
        """Bits of the link's rounds, for a list of this size at level 0."""
        over_F = lambda degree: 192 - log2(size * degree)
        out = {
            'pin': 192 - log2(comb(size, 2)) - self.shape.b - 8,
            'rho': over_F(1 << self.c),
            'N1': over_F(126),
            'N4': over_F(40),
            'L3': over_F(2**31),
        }
        if self.prime_bits:
            out.update({'theta': self.prime_bits - 32, 'bases': 192 - 48 - self.a + grind})
        else:
            out['over E'] = min(126 + g - log2(d) for d, g in ((3, 8), (6, 9), (12, 10)))
        return out
