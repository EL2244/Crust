#!/usr/bin/env python3
"""Chains of BLAKE3 calls, laid out as a statement of Theorem 1.

A chain is h_0 = 0, h_(n+1) = BLAKE3(h_n || s_n) for secret 32-byte strings s_n, and its last value is public.
Call n sits at exponent n, a row holds one bit of every call, and a column is one of the seven rounds.
Run as a program, this builds a witness, checks every claim and wire, compares the digest with the blake3
package, and checks that changed cells are caught. Needs numpy and scipy, and blake3 for the test."""

from collections import Counter
from math import ceil

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.linalg import svds

IV = [0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19]
START = IV + IV[:4] + [0, 0, 64, 11]  # counter 0, a block of 64 bytes, the flags of a one-block message
PERMUTATION = [2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8]
QUARTERS = [
    (0, 4, 8, 12),
    (1, 5, 9, 13),
    (2, 6, 10, 14),
    (3, 7, 11, 15),
    (0, 5, 10, 15),
    (1, 6, 11, 12),
    (2, 7, 8, 13),
    (3, 4, 9, 14),
]
ROUNDS = 7


def combine(*terms):
    """The sum of coefficient * form. A form maps (row, shift) to an integer."""
    out = Counter()
    for coefficient, form in terms:
        for key, value in form.items():
            out[key] += coefficient * value
    return out


class Round:
    """The rows of a column and the further rows of U. Rows from PUBLIC on are not committed: they make up u_i."""

    PUBLIC = 10**6

    def __init__(self):
        self.m, self.bits, self.zeros, self.steps = 0, [], [], []
        self.message, self.state = self.rows(512), self.rows(512)
        m = [[{(r, 0): 1} for r in self.message[32 * j : 32 * j + 32]] for j in range(16)]
        v = [
            [{(r, 0): 1, (self.PUBLIC + 32 * j + i, 0): 1} for i, r in enumerate(self.state[32 * j : 32 * j + 32])]
            for j in range(16)
        ]
        for g, (a, b, c, d) in enumerate(QUARTERS):
            for word, turn_d, turn_b in (m[2 * g], 16, 12), (m[2 * g + 1], 8, 7):
                last = g >= 4 and turn_d == 8  # the round's output must lie in rows, for the wire
                v[a] = self.add(v[a], v[b], word)
                v[d] = self.xor(v[d], v[a], turn_d, last)
                v[c] = self.add(v[c], v[d])
                v[b] = self.xor(v[b], v[c], turn_b, last)
        self.out = [next(iter(form))[0] for word in v for form in word]
        # The call's output, moved up one exponent to where the next call reads it.
        self.link = self.rows(256)
        for i, h in enumerate(self.link):
            form = self.parity(v[i // 32][i % 32], v[i // 32 + 8][i % 32])
            moved = {(r, 1): a for (r, _), a in form.items()}
            self.steps.append(("copy", h, combine((1, moved), (-1, {(self.PUBLIC + 512 + i, 0): 1}))))
            self.zeros.append(combine((1, self.steps[-1][2]), (-1, {(h, 0): 1})))
        permuted = [r for j in PERMUTATION for r in self.message[32 * j : 32 * j + 32]]
        self.selectors = {
            "in": self.state + self.message,
            "out": self.out + permuted,
            "link": self.link,
            "chain": self.message[:256],
        }

    def rows(self, n):
        self.m += n
        return list(range(self.m - n, self.m))

    def add(self, *words):
        """One equation over the integers: the sum of the words is s + 2^32 times the carry."""
        digits = self.rows(32 + len(words) - 1)
        total = combine(*((2**i, word[i]) for word in words for i in range(32)))
        self.steps.append(("digits", digits, total))
        self.zeros.append(combine((1, total), *((-(2**i), {(r, 0): 1}) for i, r in enumerate(digits))))
        return [{(r, 0): 1} for r in digits[:32]]

    def parity(self, x, y):
        """x + y - 2t for a new row t. If t and this form are bits, t is the product and the form is the xor."""
        (t,) = self.rows(1)
        self.steps.append(("half", t, combine((1, x), (1, y))))
        return combine((1, x), (1, y), (-2, {(t, 0): 1}))

    def xor(self, x, y, turn, commit):
        out = [self.parity(p, q) for p, q in zip(x, y)]
        if commit:
            for i, r in enumerate(self.rows(32)):
                self.steps.append(("copy", r, out[i]))
                self.zeros.append(combine((1, out[i]), (-1, {(r, 0): 1})))
                out[i] = {(r, 0): 1}
        else:
            self.bits += out
        return out[turn:] + out[:turn]

    def matrix(self, forms, shift, public=False):
        cells = [
            (g, r - self.PUBLIC * public, a)
            for g, form in enumerate(forms)
            for (r, s), a in form.items()
            if s == shift and (r >= self.PUBLIC) == public and a
        ]
        g, r, a = zip(*cells) if cells else ((), (), ())
        return csr_matrix((a, (g, r)), shape=(len(forms), 768 if public else self.m), dtype=np.int64)

    def shape(self):
        """Rows of a column, further rows of U that test bits and zeros, and |U|^2 on the rows where J can be 1."""
        norm = svds(self.matrix(self.bits, 0).astype(float), 1, return_singular_vectors=False, rng=1)[0]
        return dict(
            m=self.m,
            bits=len(self.bits),
            zeros=len(self.zeros),
            norm2=ceil(1 + norm**2),
            shift=1,
            selectors=len(self.selectors),
            m_pi=1024,
            columns=ROUNDS,
            wires=ROUNDS,
        )


def to_bits(words):
    return np.array([word >> i & 1 for word in words for i in range(32)], dtype=np.int64)


def statement(layout, i, L, digest):
    """J_i on the rows of column i, and the public rows that give u_i. The calls take exponents 0 to L - 2."""
    J, public = np.ones((layout.m, L), np.int64), np.zeros((768, L), np.int64)
    J[:, L - 1] = 0
    J[layout.link, 0], J[layout.link, L - 1] = 0, i < ROUNDS - 1
    if i == 0:
        J[layout.state] = 0
        public[:512, : L - 1] = to_bits(START)[:, None]
    if i == ROUNDS - 1:
        public[512:, L - 1] = digest
    return J, public


def fill(layout, w, public):
    """Completes a column from its message and state rows."""

    def value(form):
        return sum(
            a * np.roll(public[r - layout.PUBLIC] if r >= layout.PUBLIC else w[r], s) for (r, s), a in form.items()
        )

    for kind, target, form in layout.steps:
        x = value(form)
        if kind == "digits":
            w[target] = x >> np.arange(len(target))[:, None] & 1
        else:
            w[target] = x >> (kind == "half")


def holds(layout, columns, statements):
    """Every claim and every wire."""
    forms, L = layout.bits + layout.zeros, columns[0].shape[1]
    if not hasattr(layout, "U"):
        layout.U = layout.matrix(forms, 0), layout.matrix(forms, 1), layout.matrix(forms, 0, public=True)
    J_more = np.zeros((len(forms), L + 1), np.int64)
    J_more[: len(layout.bits), : L - 1] = 1
    for w, (J, public) in zip(columns, statements):
        x = np.zeros_like(J_more)
        x[:, :L] = layout.U[0] @ w + layout.U[2] @ public
        x[:, 1:] += layout.U[1] @ w
        if np.any((w != 0) & (w != J)) or np.any((x != 0) & (x != J_more)):
            return False
    pick = layout.selectors
    wires = [("out", i, "in", i + 1) for i in range(ROUNDS - 1)] + [("link", ROUNDS - 1, "chain", 0)]
    return all(np.array_equal(columns[i][pick[a]], columns[j][pick[b]]) for a, i, b, j in wires)


if __name__ == "__main__":
    from blake3 import blake3

    layout, L, rng = Round(), 257, np.random.default_rng(1)
    print(", ".join(f"{name} {value}" for name, value in layout.shape().items()))
    print(f"cells per call: {ROUNDS * layout.m}")

    def unpack(data):
        return np.unpackbits(np.frombuffer(data, np.uint8), bitorder="little").astype(np.int64)

    h, blocks = bytes(32), []
    for _ in range(L - 1):
        blocks.append(h + rng.bytes(32))
        h = blake3(blocks[-1]).digest()
    statements = [statement(layout, i, L, unpack(h)) for i in range(ROUNDS)]
    columns = []
    for i, (_, public) in enumerate(statements):
        w = np.zeros((layout.m, L), np.int64)
        if i == 0:
            w[layout.message, : L - 1] = np.array([unpack(block) for block in blocks]).T
        else:
            w[layout.selectors["in"]] = columns[-1][layout.selectors["out"]]
        fill(layout, w, public)
        columns.append(w)
    print(
        f"a chain of {L - 1} calls: the witness meets the statement for the blake3 digest:",
        holds(layout, columns, statements),
    )
    wrong = unpack(h)
    wrong[0] ^= 1
    print(
        "and for a digest with one bit changed:",
        holds(layout, columns, statements[:-1] + [statement(layout, ROUNDS - 1, L, wrong)]),
    )
    caught, trials = 0, 300
    for _ in range(trials):
        i, r, a = rng.integers(ROUNDS), rng.integers(layout.m), rng.integers(L)
        columns[i][r, a] ^= 1
        caught += not holds(layout, columns, statements)
        columns[i][r, a] ^= 1
    print(f"one cell changed: {caught} of {trials} rejected")
