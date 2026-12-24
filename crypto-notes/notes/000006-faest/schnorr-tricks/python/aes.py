"""AES-128, both in the clear and as FAEST v3's constraints of degree seven.

The constraints are written once, for two algebras. In the prover's, a wire is a
polynomial in the last challenge Delta whose top coefficient is the wire's value. In the
verifier's, a wire is that polynomial's value at Delta together with its degree.
"""

import functools

from common import chunks, combine, multiply, powers, to_int, xor

# The image in K of the basis 1, x, ..., x^7 of the AES field.
BYTE_BASIS = powers(to_int(bytes.fromhex("0dce6055ace83fa11c9a97a955853d05")), 8)
ROUND_CONSTANTS = (1, 2, 4, 8, 16, 32, 64, 128, 27, 54)


def embed_byte(byte):
    return combine(BYTE_BASIS, byte)


# In the clear

def _double(byte):
    return byte << 1 ^ (0x11B if byte & 0x80 else 0)


def _make_sbox():
    cycle = [1]  # the powers of the generator x + 1
    for _ in range(254):
        cycle.append(cycle[-1] ^ _double(cycle[-1]))
    inverse = {0: 0} | {byte: cycle[-i] for i, byte in enumerate(cycle)}
    affine = [(0x1F << i | 0x1F >> (8 - i)) & 0xFF for i in range(8)]
    return bytes(combine(affine, inverse[byte]) ^ 0x63 for byte in range(256))


SBOX = _make_sbox()


def shift_rows(state):
    return [state[(i + 4 * (i % 4)) % 16] for i in range(16)]


def unshift_rows(state):
    return [state[(i - 4 * (i % 4)) % 16] for i in range(16)]


def mix_columns(state):
    return bytes(_double(a[r] ^ a[r - 3]) ^ a[r - 3] ^ a[r - 2] ^ a[r - 1]
                 for a in chunks(state, 4) for r in range(4))


def round_keys(key):
    keys = [key]
    for constant in ROUND_CONSTANTS:
        last = keys[-1]
        word = xor((last[13:] + last[12:13]).translate(SBOX), [constant, 0, 0, 0])
        keys.append(b"".join(word := xor(word, old) for old in chunks(last, 4)))
    return keys


def sbox_outputs(key, block):
    """The outputs of the first nine layers of S-boxes."""
    layers = []
    for round_key in round_keys(key)[:9]:
        layers.append(xor(block, round_key).translate(SBOX))
        block = mix_columns(shift_rows(layers[-1]))
    return layers


def key_schedule_witness(key):
    """320 bits: the first word of each later round key."""
    return b"".join(round_key[:4] for round_key in round_keys(key)[1:])


def block_witness(key, block):
    """512 bits: the state after ShiftRows in rounds 2, 4, 6 and 8."""
    return b"".join(bytes(shift_rows(layer)) for layer in sbox_outputs(key, block)[1::2])


# As constraints

class Algebra:
    """The gadgets. A subclass supplies constant, add, add_constant, scale and product."""

    SQUARE = ((0, 4, 6), (4, 6, 7), (1, 5), (4, 5, 6, 7), (2, 4, 7), (5, 6), (3, 5), (6, 7))
    AFFINE = [embed_byte(c) for c in (0x05, 0x09, 0xF9, 0x25, 0xF4, 0x01, 0xB5, 0x8F, 0x63)]

    def sum(self, *wires):
        return functools.reduce(self.add, wires)

    def xor(self, left, right):
        return [self.add(a, b) for a, b in zip(left, right, strict=True)]

    def public(self, data):
        return [self.constant(byte >> i & 1) for byte in data for i in range(8)]

    def booleans(self, wires):
        return [self.product(wire, self.add_constant(wire, 1)) for wire in wires]

    def _byte(self, bits):
        return self.sum(*map(self.scale, bits, BYTE_BASIS))

    def _conjugates(self, bits, count=8):
        result = []
        for _ in range(count):
            result.append(self._byte(bits))
            bits = [self.sum(*(bits[i] for i in row)) for row in self.SQUARE]
        return result

    def _undo_affine(self, bits):
        return [self.add_constant(self.sum(bits[j - 1], bits[j - 3], bits[j - 6]), 5 >> j & 1)
                for j in range(8)]

    def _sbox(self, bits):
        """The sum over i of AFFINE[i] times the product of all conjugates but the ith."""
        c = self._conjugates(bits)
        products = [self.product(c[i], c[i + 1]) for i in (0, 2, 4, 6)]
        sums = [self.add(self.scale(c[i + 1], self.AFFINE[i]),
                         self.scale(c[i], self.AFFINE[i + 1])) for i in (0, 2, 4, 6)]

        def merge(i):
            return self.add(self.product(sums[i], products[i + 1]),
                            self.product(sums[i + 1], products[i]))

        sums = [merge(0), merge(2)]
        products = [self.product(*pair) for pair in chunks(products, 2)]
        return self.add_constant(merge(0), self.AFFINE[8])

    def _inverse_sbox(self, bits):
        return functools.reduce(self.product, self._conjugates(self._undo_affine(bits))[1:])

    def _mix_bits(self, bits):
        result = []
        for a in chunks(chunks(bits, 8), 4):
            twice = [[x[7], self.add(x[0], x[7]), x[1], self.add(x[2], x[7]),
                      self.add(x[3], x[7]), x[4], x[5], x[6]] for x in a]
            for r in range(4):
                result += map(self.sum, twice[r], twice[r - 3], a[r - 3], a[r - 2], a[r - 1])
        return result

    def key_schedule(self, key, witness):
        """The constraints of a secret key schedule, and its round keys."""
        constraints, keys = [], [key]
        for constant, word in zip(ROUND_CONSTANTS, chunks(witness, 32), strict=True):
            last = keys[-1]
            outputs = self.xor(self.xor(word, last[:32]), self.public([constant, 0, 0, 0]))
            for before, after in zip(chunks(last[104:] + last[96:104], 8), chunks(outputs, 8)):
                x, x_squared = self._conjugates(before, 2)
                y, y_squared = self._conjugates(self._undo_affine(after), 2)
                constraints.append(self.add(self.product(x_squared, y), x))
                constraints.append(self.add(self.product(x, y_squared), y))
            for old in chunks(last[32:], 32):
                word = word + self.xor(word[-32:], old)
            keys.append(word)
        return constraints, keys

    def block(self, keys, plaintext, ciphertext, witness):
        """The constraints of one encryption: a round forwards meets a round backwards."""
        constraints, state = [], self.xor(plaintext, keys[0])
        two, three = embed_byte(2), embed_byte(3)
        for r, later in enumerate(chunks(witness, 128) + [self.xor(ciphertext, keys[10])]):
            shifted = shift_rows([self._sbox(bits) for bits in chunks(state, 8)])
            mixed = [self.sum(self.scale(a[i], two), self.scale(a[i - 3], three),
                              a[i - 2], a[i - 1]) for a in chunks(shifted, 4) for i in range(4)]
            forwards = self.xor(mixed, [self._byte(bits) for bits in chunks(keys[2 * r + 1], 8)])
            backwards = [self._inverse_sbox(bits) for bits in unshift_rows(chunks(later, 8))]
            constraints += self.xor(backwards, forwards)
            if r < 4:
                state = self.xor(self._mix_bits(later), keys[2 * r + 2])
        return constraints

    def even_mansour(self, key, public_key, witness):
        """The constraints of y = AES_x(key) + key."""
        keys = [self.public(round_key) for round_key in round_keys(public_key[:16])]
        return self.block(keys, key, self.xor(key, self.public(public_key[16:])), witness)


class ProverAlgebra(Algebra):
    def constant(self, bit):
        return [0, bit]

    def add_constant(self, a, constant):
        return a[:-1] + [a[-1] ^ constant]

    def scale(self, a, constant):
        return [multiply(x, constant) for x in a]

    def add(self, a, b):
        if len(a) < len(b):
            a, b = b, a
        gap = len(a) - len(b)
        return a[:gap] + [x ^ y for x, y in zip(a[gap:], b)]

    def product(self, a, b):
        result = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            for j, y in enumerate(b):
                result[i + j] ^= multiply(x, y)
        return result


class VerifierAlgebra(Algebra):
    def __init__(self, delta):
        self.powers = powers(delta, 8)

    def lift(self, a, degree):
        """The value of a as a wire of this degree, which must be at least its own."""
        return a[0] if a[1] == degree else multiply(a[0], self.powers[degree - a[1]])

    def constant(self, bit):
        return self.powers[1] * bit, 1

    def add_constant(self, a, constant):
        return a[0] ^ multiply(self.powers[a[1]], constant), a[1]

    def scale(self, a, constant):
        return multiply(a[0], constant), a[1]

    def add(self, a, b):
        degree = max(a[1], b[1])
        return self.lift(a, degree) ^ self.lift(b, degree), degree

    def product(self, a, b):
        return multiply(a[0], b[0]), a[1] + b[1]
