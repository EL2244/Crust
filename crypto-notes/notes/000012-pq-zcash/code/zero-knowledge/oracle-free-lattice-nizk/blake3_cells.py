#!/usr/bin/env python3
"""BLAKE3 compressions as a relation of Section A: builds the wires, triples and linear equations, tests them, counts them.

A bit b is the cell value 1 - 2b. The triple (x, x, ONE) forces a wire to hold bits, and the triple (x, y, z) makes
z the XOR of x and y, slot by slot. A sum modulo 2^32 is three linear equations, on limbs of 11, 11 and 10 bits.
One call takes 128 slots of each aligned wire, so d / 128 calls share a group of such wires."""

import random
from math import log2, sqrt

p, MASK, LIMBS = 65537, 2**32 - 1, ((0, 11), (11, 11), (22, 10))
IV = (0x6A09E667, 0xBB67AE85, 0x3C6EF372, 0xA54FF53A, 0x510E527F, 0x9B05688C, 0x1F83D9AB, 0x5BE0CD19)
PERM = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)
ONE = 'one'


def compress(cv, m, tail):
    """The reference: eight output words of one compression. tail is the counter (two words), length and flags."""
    v = list(cv) + list(IV[:4]) + list(tail)
    for _ in range(7):
        for half in 0, 1:
            for j in range(4):
                a, b, c, d = j, 4 + (j + half) % 4, 8 + (j + 2 * half) % 4, 12 + (j + 3 * half) % 4
                for x, r, s in (m[8 * half + 2 * j], 16, 12), (m[8 * half + 2 * j + 1], 8, 7):
                    v[a] = v[a] + v[b] + x & MASK
                    v[d] = ((v[d] ^ v[a]) >> r | (v[d] ^ v[a]) << 32 - r) & MASK
                    v[c] = v[c] + v[d] & MASK
                    v[b] = ((v[b] ^ v[c]) >> s | (v[b] ^ v[c]) << 32 - s) & MASK
        m = [m[i] for i in PERM]
    return [v[i] ^ v[i + 8] for i in range(8)]


class Relation:
    """Cells are pairs (wire, slot). A word is a list of 32 cells, or an integer if it is a public constant."""

    def __init__(self, d):
        self.d, self.value, self.triples, self.equations, self.pool = d, {}, set(), [], 0

    def put(self, cell, bit):
        assert cell not in self.value  # no slot is used twice
        self.value[cell] = 1 - 2 * bit
        return cell

    def word(self, w):
        return w if isinstance(w, int) else sum((1 - self.value[c]) // 2 << i for i, c in enumerate(w))

    def bits(self, x, n, wire=None, slots=None):
        """n new cells that are forced to be bits: in the given slots of a wire, or wherever there is room."""
        if wire is None:
            cells = [(('pool', i // self.d), i % self.d) for i in range(self.pool, self.pool + n)]
            self.pool += n
        else:
            cells = [(wire, s) for s in slots]
        self.triples.update((c[0], c[0], ONE) for c in cells)
        return [self.put(c, x >> i & 1) for i, c in enumerate(cells)]

    def equation(self, terms, constant):
        """The sum of weight * bit over the terms, plus the constant, is 0. It is doubled, to be linear in 1 - 2b."""
        self.equations.append((terms, (2 * constant + sum(w for _, w in terms)) % p))

    def add(self, operands, wire, partner):
        """The sum modulo 2^32, laid out in the slots of the word that it will be XORed with."""
        out = self.bits(sum(map(self.word, operands)) & MASK, 32, wire, [s for _, s in partner])
        carry = []
        for low, n in LIMBS:
            total = sum(self.word(w) & (1 << low + n) - 1 for w in operands)
            new = self.bits(total >> low + n, len(operands) - 1)
            terms = [(c, 1 << i) for i, c in enumerate(carry)] + [(c, -(1 << n + i)) for i, c in enumerate(new)]
            terms += [(out[low + i], -(1 << i)) for i in range(n)]
            terms += [(w[low + i], 1 << i) for w in operands if not isinstance(w, int) for i in range(n)]
            self.equation(terms, sum(w >> low & (1 << n) - 1 for w in operands if isinstance(w, int)))
            carry = new
        return out

    def xor(self, x, y, wire, rotate=0):
        assert all(s[1] == t[1] for s, t in zip(x, y)) and len({c[0] for c in x}) == len({c[0] for c in y}) == 1
        self.triples.add((x[0][0], y[0][0], wire))
        z = [self.put((wire, s[1]), (1 - self.value[s] * self.value[t]) // 2) for s, t in zip(x, y)]
        return z[rotate:] + z[:rotate]

    def tie(self, x, y):
        """Two words of bits are equal."""
        for low, n in LIMBS:
            self.equation([(c, s << i) for w, s in ((x, 1), (y, -1)) for i, c in enumerate(w[low : low + n])], 0)

    def call(self, index, cv, m, tail):
        group, base = divmod(128 * index, self.d)

        def slots(j, shift):
            return [base + 32 * j + (i + shift) % 32 for i in range(32)]

        m = [self.bits(x, 32) for x in m]
        # The rotations add up to 10 on the second row of the state and to 16 on the fourth, so the shift by 6
        # makes the two rows end in the same slots.
        v = (
            [self.bits(x, 32) for x in cv[:4]]
            + [self.bits(x, 32, (group, 'b'), slots(j, 6)) for j, x in enumerate(cv[4:])]
            + list(IV[:4])
            + [self.bits(x, 32, (group, 'd'), slots(j, 0)) for j, x in enumerate(tail)]
        )
        inputs = m + v[:8] + v[12:]
        for rnd in range(7):
            for half in 0, 1:
                for j in range(4):
                    a, b, c, d = j, 4 + (j + half) % 4, 8 + (j + 2 * half) % 4, 12 + (j + 3 * half) % 4
                    for i, r, s in (0, 16, 12), (1, 8, 7):
                        step = (group, rnd, half, i)
                        v[a] = self.add([v[a], v[b], m[8 * half + 2 * j + i]], step + ('a',), v[d])
                        v[d] = self.xor(v[a], v[d], step + ('d',), r)
                        v[c] = self.add([v[c], v[d]], step + ('c',), v[b])
                        v[b] = self.xor(v[c], v[b], step + ('b',), s)
            m = [m[i] for i in PERM]
        out = []
        for j in range(4):  # the third row is one slot off from the first, so it is copied
            copy = [self.put(((group, 'copy'), s), (1 - self.value[c]) // 2) for (_, s), c in zip(v[j], v[8 + j])]
            for c, e in zip(copy, v[8 + j]):
                self.equation([(c, 1), (e, -1)], 0)
            out.append(self.xor(v[j], copy, (group, 'low')))
        return inputs, out + [self.xor(v[4 + j], v[12 + j], (group, 'high')) for j in range(4)]

    def holds(self):
        """Unused slots hold 1, as does the wire ONE."""

        def at(wire, s):
            return self.value.get((wire, s), 1)

        return all(
            (at(x, s) * at(y, s) - at(z, s)) % p == 0 for x, y, z in self.triples for s in range(self.d)
        ) and all((sum(w * self.value[c] for c, w in terms) - tau) % p == 0 for terms, tau in self.equations)


def shape(calls, d=8192):
    """(k, n_*, n_L) for a number of calls, when each of a call's 28 input words is tied to one other word."""
    groups, pool = -(-128 * calls // d), -(-1648 * calls // d)
    return 117 * groups + pool + 1, 116 * groups + pool, -(-(800 + 3 * 28) * calls // d) + 1


def sample(calls, d, rng):
    """A chain of calls on random inputs, in which each output is half of the next block."""
    rel, out = Relation(d), None
    for i in range(calls):
        cv, m, tail = ([rng.getrandbits(32) for _ in range(n)] for n in (8, 16, 4))
        if out:
            m[:8] = map(rel.word, out)
        inputs, new = rel.call(i, cv, m, tail)
        for x, y in zip(inputs, out or []):
            rel.tie(x, y)
        assert [rel.word(w) for w in new] == compress(cv, m, tail)
        out = new
    return rel


def norms():
    """Bounds on L: the largest row norm, the largest column norm, and the spectral norm, by Schur's test."""
    rel = sample(3, 256, random.Random(1))
    col1, col2 = {}, {}
    for terms, _ in rel.equations:
        for c, w in terms:
            col1[c], col2[c] = col1.get(c, 0) + abs(w), col2.get(c, 0) + w * w
    return (
        sqrt(max(sum(w * w for _, w in t) for t, _ in rel.equations)),
        sqrt(max(col2.values())),
        sqrt(max(sum(abs(w) for _, w in t) for t, _ in rel.equations) * max(col1.values())),
    )


if __name__ == '__main__':
    empty = b''.join(x.to_bytes(4, 'little') for x in compress(IV, [0] * 16, (0, 0, 0, 11))).hex()
    print('BLAKE3 of the empty string:', empty)
    assert empty == 'af1349b9f5f9a1a6a0404dea36dcc9499bcb25c9adc112b7cc9a93cae41f3262'
    rng = random.Random(2)
    rel = sample(5, 256, rng)
    wires = {c[0] for c in rel.value} | {ONE}
    print(
        '5 chained calls at d = 256: %d wires, %d triples, outputs match the reference, constraints hold: %s'
        % (len(wires), len(rel.triples), rel.holds())
    )
    assert rel.holds() and (len(wires), len(rel.triples)) == shape(5, 256)[:2]
    caught = 0
    for c in rng.sample(sorted(rel.value, key=str), 40):
        for wrong in -rel.value[c], rng.randrange(2, p - 1):
            right, rel.value[c] = rel.value[c], wrong
            caught += not rel.holds()
            rel.value[c] = right
    print('single changed cells that break a constraint: %d of 80' % caught)
    one = sample(1, 128, rng)
    print('one call: %d cells, %d linear equations before its inputs are tied' % (len(one.value), len(one.equations)))
    print('L: row norm 2^%.1f, column norm 2^%.1f, spectral norm at most 2^%.1f' % tuple(map(log2, norms())))
    for calls in 166, 184, 826:
        k, n_star, n_L = shape(calls)
        print('%d calls at d = 8192: k = %d, n_* = %d, n_L = %d, %d cells' % (calls, k, n_star, n_L, k * 8192))
