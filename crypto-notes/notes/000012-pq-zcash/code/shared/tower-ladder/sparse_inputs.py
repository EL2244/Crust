#!/usr/bin/env python3
# sparse_inputs.py: how many gates of the textbook circuits for BLAKE2b, BLAKE3 and Keccak-f remain if only 64 input
# bits vary and only 64 output bits are wanted.
# Gates have two inputs, and negation is free. We fold constants, share equal gates and drop gates that the wanted bits
# do not need.
# The counts bound the least cost of a call from above, for a caller who searches over such inputs.
import hashlib, random, struct
from itertools import combinations
from math import log2
import blake3


class Circuit:
    """A wire is 2 * index + negation. Index 0 is the constant, so wires 0 and 1 are the constants 0 and 1."""

    def __init__(self):
        self.gates, self.known = [None], {}

    def new(self, g):
        if g not in self.known or g[0] == 'in':
            self.known[g] = len(self.gates)
            self.gates.append(g)
        return 2 * self.known[g]

    def inputs(self, n):
        return [self.new(('in',)) for _ in range(n)]

    def xor(self, a, b):
        neg, a, b = (a ^ b) & 1, min(a, b) & ~1, max(a, b) & ~1
        return neg ^ (0 if a == b else b if a == 0 else self.new(('xor', a, b)))

    def and_(self, a, b):
        a, b = min(a, b), max(a, b)
        return 0 if a == 0 or a ^ b == 1 else b if a == 1 or a == b else self.new(('and', a, b))

    def add(self, x, y):
        """Ripple-carry sum, 5n - 6 gates; a constant bit leaves two gates in its place."""
        out, carry = [], 0
        for a, b in zip(x, y):
            p, q, r = sorted((a, b, carry))
            t = self.xor(p, q)
            out.append(self.xor(t, r))
            carry = (
                (self.and_(q, r) if p == 0 else self.and_(q ^ 1, r ^ 1) ^ 1)
                if p < 2
                else self.xor(self.and_(p, q), self.and_(t, r))
            )
        return out

    def count(self, wanted):
        seen, todo = set(), [w >> 1 for w in wanted]
        while todo:
            i = todo.pop()
            if i and i not in seen and self.gates[i][0] != 'in':
                seen.add(i)
                todo += [self.gates[i][1] >> 1, self.gates[i][2] >> 1]
        return len(seen)

    def run(self, bits, wanted):
        v, bits = [0], iter(bits)
        val = lambda w: v[w >> 1] ^ w & 1
        for g in self.gates[1:]:
            v.append(next(bits) if g[0] == 'in' else val(g[1]) ^ val(g[2]) if g[0] == 'xor' else val(g[1]) & val(g[2]))
        return [val(w) for w in wanted]


const = lambda x, n: [x >> i & 1 for i in range(n)]
IV = [
    0x6A09E667F3BCC908,
    0xBB67AE8584CAA73B,
    0x3C6EF372FE94F82B,
    0xA54FF53A5F1D36F1,
    0x510E527FADE682D1,
    0x9B05688C2B3E6C1F,
    0x1F83D9ABFB41BD6B,
    0x5BE0CD19137E2179,
]
# fmt: off
SIGMA = [[int(c, 16) for c in s] for s in (
    '0123456789abcdef', 'ea489fd61c02b753', 'b8c052fdae367194', '7931dcbe265a40f8', '905724afe1bc683d',
    '2c6a0b834d75fe19', 'c51fed4a0763928b', 'db7ec13950f4862a', '6fe9b308c2d714a5', 'a2847615fb9e3cd0',
)]
# fmt: on
PERM = [list(range(16))]
for _ in range(6):
    PERM.append([PERM[-1][i] for i in (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)])


def blake(c, v, m, rot, schedule):
    v, xor = v[:], lambda x, y, r: (lambda z: z[r:] + z[:r])([c.xor(a, b) for a, b in zip(x, y)])
    for s in schedule:
        for j, (a, b, e, d) in enumerate(
            (
                (0, 4, 8, 12),
                (1, 5, 9, 13),
                (2, 6, 10, 14),
                (3, 7, 11, 15),
                (0, 5, 10, 15),
                (1, 6, 11, 12),
                (2, 7, 8, 13),
                (3, 4, 9, 14),
            )
        ):
            for h in 0, 1:
                v[a] = c.add(c.add(v[a], m[s[2 * j + h]]), v[b])
                v[d] = xor(v[d], v[a], rot[2 * h])
                v[e] = c.add(v[e], v[d])
                v[b] = xor(v[b], v[e], rot[2 * h + 1])
    return [xor(v[i], v[i + 8], 0) for i in range(8)]


def blake2b(c, h, tail, m):
    return [
        [c.xor(a, b) for a, b in zip(x, y)]
        for x, y in zip(blake(c, h + tail, m, (32, 24, 16, 63), SIGMA + SIGMA[:2]), h)
    ]


def keccak(c, A):
    A, R = A[:], 1
    rot = lambda x, r: x[-r % 64 :] + x[: -r % 64]
    xor = lambda x, y: [c.xor(a, b) for a, b in zip(x, y)]
    for _ in range(24):
        C = [xor(xor(xor(xor(A[x], A[x + 5]), A[x + 10]), A[x + 15]), A[x + 20]) for x in range(5)]
        D = [xor(C[x - 1], rot(C[(x + 1) % 5], 1)) for x in range(5)]
        A = [xor(A[i], D[i % 5]) for i in range(25)]
        B, x, y = A[:], 1, 0
        for t in range(24):
            x, y, i = y, (2 * x + 3 * y) % 5, x + 5 * y
            B[x + 5 * y] = rot(A[i], (t + 1) * (t + 2) // 2)
        A = [
            xor(B[i], [c.and_(a ^ 1, b) for a, b in zip(B[i - i % 5 + (i + 1) % 5], B[i - i % 5 + (i + 2) % 5])])
            for i in range(25)
        ]
        for j in range(7):
            A[0][(1 << j) - 1] ^= R & 1
            R = (R << 1 ^ (R >> 7) * 0x71) & 255
    return A


flat = lambda words: [b for w in words for b in w]
tobytes = lambda bits: sum(b << i for i, b in enumerate(bits)).to_bytes(len(bits) // 8, 'little')
rnd = random.Random(1)
word = lambda n: const(rnd.getrandbits(n), n)


WHOLE = []


def whole():
    """All inputs vary. Returns the gate counts, after comparing each circuit with a library on a random message."""
    c = Circuit()
    h, tail, m = ([c.inputs(64) for _ in range(n)] for n in (8, 8, 16))
    o, msg = flat(blake2b(c, h, tail, m)), rnd.randbytes(128)
    st = (
        [IV[0] ^ 0x01010040]
        + IV[1:]
        + IV[:4]
        + [IV[4] ^ 128, IV[5], IV[6] ^ 2**64 - 1, IV[7]]
        + list(struct.unpack('<16Q', msg))
    )
    assert tobytes(c.run(flat(const(x, 64) for x in st), o)) == hashlib.blake2b(msg).digest()
    n2 = c.count(o)
    WHOLE.append((c, o))
    c = Circuit()
    v, m = ([c.inputs(32) for _ in range(16)] for _ in range(2))
    o, msg = flat(blake(c, v, m, (16, 12, 8, 7), PERM)), rnd.randbytes(64)
    st = [x >> 32 for x in IV + IV[:4]] + [0, 0, 64, 11] + list(struct.unpack('<16I', msg))
    assert tobytes(c.run(flat(const(x, 32) for x in st), o)) == blake3.blake3(msg).digest()
    n3 = c.count(o)
    WHOLE.append((c, o))
    c = Circuit()
    o, msg = flat(keccak(c, [c.inputs(64) for _ in range(25)])), rnd.randbytes(100)
    st = msg + b'\x1f' + bytes(66) + b'\x80' + bytes(32)
    assert tobytes(c.run(const(int.from_bytes(st, 'little'), 1600), o))[:168] == hashlib.shake_128(msg).digest(168)
    WHOLE.append((c, o))
    return n2, n3, c.count(o)


def agree(k, c, words, o):
    """The sparse circuit c, with input wires words and output words o, gives what the whole circuit gives on one random value of the free bits."""
    free = const(rnd.getrandbits(64), 64)
    assert c.run(free, flat(o)) == WHOLE[k][0].run(c.run(free, flat(words)), WHOLE[k][1])


def sparse():
    """The least count over the places of the varying words and of the wanted words."""
    best = [[], [], []]
    for i in range(16):
        c = Circuit()
        w = [word(64) for _ in range(16)] + [c.inputs(64) if j == i else word(64) for j in range(16)]
        o = blake2b(c, w[:8], w[8:16], w[16:])
        agree(0, c, w, o)
        best[0] += [(c.count(y), 'message word %d, output word %d' % (i, j)) for j, y in enumerate(o)]
    for i in combinations(range(16), 2):
        c = Circuit()
        w = [word(32) for _ in range(16)] + [c.inputs(32) if j in i else word(32) for j in range(16)]
        o = blake(c, w[:16], w[16:], (16, 12, 8, 7), PERM)
        agree(1, c, w, o)
        best[1] += [
            (c.count(o[j] + o[k]), 'message words %d %d, output words %d %d' % (*i, j, k))
            for j, k in combinations(range(8), 2)
        ]
    for i in range(21):
        # the same bits in two lanes of one column keep its parity constant
        for twice in (0, 1) if i < 5 else (0,):
            c = Circuit()
            x = c.inputs(64)
            w = [
                [a ^ b for a, b in zip(x, word(64))] if j == i or twice and j == i + 5 else word(64) for j in range(25)
            ]
            o = keccak(c, [v[:] for v in w])
            agree(2, c, w, o)
            best[2] += [
                (c.count(o[j]), 'lane %d%s, output lane %d' % (i, ' and %d' % (i + 5) * twice, j)) for j in range(21)
            ]
    return map(min, best)


if __name__ == '__main__':
    for name, n, (s, where) in zip(('BLAKE2b', 'BLAKE3', 'Keccak-f'), whole(), sparse()):
        print(
            '%-8s whole %d = 2^%.2f; sparse %d = %.2f of the whole, sc = %.2f (%s)'
            % (name, n, log2(n), s, s / n, log2(n / s), where)
        )
