"""FAEST v3.0 and FAEST′, for the four 128-bit sets.

This is a Python implementation, for checking the Rust code. It follows the
v3.0 specification, whose figures are cited below, and docs/faest-prime.md.
It shares the CRT tables of crt_tables.py with the Rust code, so their
agreement does not rule out a common misreading. For v3.0, both also agree
with the FAEST team's reference code, version 3.0.3.

This code is slow and not constant-time: never give it a real secret key.

    p = PARAMETER_SETS["EM-128f"]
    pk = public_key(p, k, x)
    signature = sign("prime", p, k, pk, message, rho)
    assert verify("prime", p, pk, message, signature)

It needs Python 3.10 and its standard library. AES is faster if the
'cryptography' package is installed.

A bit string is either bytes or an integer, converted in little-endian order.
Field elements are integers in which bit i is the coefficient of x^i.
"""

import dataclasses
import functools
import hashlib
import itertools
import operator

import crt_tables
from crt_tables import apply_rows, combine, concatenate, poly_mod, transpose

try:
    from cryptography.hazmat.primitives import ciphers
except ImportError:
    ciphers = None


# Parameters (Tables 3.1 to 3.3 and 5.1)

V3, PRIME = VARIANTS = ("v3", "prime")

LAMBDA = 128
ROUNDS = 10  # of AES
GATES = 312  # in the product of a mask and Delta (n_mult)
DEGREE = 7  # of the constraints (d_zk)
PROOF_MASKS = DEGREE - 1  # field masks that hide the QuickSilver proof
MASKS = PROOF_MASKS + 4  # those, then four that hide the VOLE hash (n_mask)


@dataclasses.dataclass(frozen=True)
class Parameters:
    row: int  # in Table 3.2
    even_mansour: bool
    tau: int
    w_grind: int
    t_open: int

    @property
    def witness_bits(self):
        return 640 if self.even_mansour else 960

    @property
    def leaf_commitment_bytes(self):
        return 32 if self.even_mansour else 48

    @property
    def n_delta(self):
        """The number of bits of chall_3 that need not be zero."""
        return LAMBDA - self.w_grind

    @functools.cached_property
    def depths(self):
        """Repetition i has 2^depths[i] leaves."""
        depth, deeper = divmod(self.n_delta, self.tau)
        return [depth + 1] * deeper + [depth] * (self.tau - deeper)

    @functools.cached_property
    def leaves(self):
        return sum(1 << depth for depth in self.depths)

    @property
    def tables(self):
        return crt_tables.derive(self.tau, self.w_grind)

    def mask_row(self, m):
        """Return the first of the VOLE rows that make field mask m."""
        return self.witness_bits + m * max(self.depths)

    @property
    def vole_rows(self):
        return self.mask_row(MASKS)

    def opening_bytes(self, nodes):
        """Return the length of an opening that reveals this many nodes."""
        return self.tau * self.leaf_commitment_bytes + 16 * nodes


PARAMETER_SETS = {
    "128s": Parameters(1, even_mansour=False, tau=11, w_grind=7, t_open=102),
    "128f": Parameters(2, even_mansour=False, tau=17, w_grind=8, t_open=108),
    "EM-128s": Parameters(7, even_mansour=True, tau=11, w_grind=7, t_open=103),
    "EM-128f": Parameters(8, even_mansour=True, tau=17, w_grind=8, t_open=105),
}


# Bits and bytes

def to_int(data):
    return int.from_bytes(data, "little")


def to_bytes(value, length):
    return value.to_bytes(length, "little")


def bit_slice(value, start, width):
    return value >> start & ((1 << width) - 1)


def split_bits(value, widths):
    """Cut an integer into pieces of the given widths, lowest bits first."""
    starts = itertools.accumulate(widths, initial=0)
    return [bit_slice(value, start, n) for start, n in zip(starts, widths)]


def split(data, lengths):
    """Cut a sequence into pieces of the given lengths."""
    starts = itertools.accumulate(lengths, initial=0)
    return [data[start:start + n] for start, n in zip(starts, lengths)]


def chunks(data, length):
    return [data[i:i + length] for i in range(0, len(data), length)]


def pack(values, length=16):
    return b"".join(to_bytes(value, length) for value in values)


def unpack(data, length=16):
    return [to_int(chunk) for chunk in chunks(data, length)]


def xor(left, right):
    return [a ^ b for a, b in zip(left, right, strict=True)]


def xor_all(terms):
    return functools.reduce(operator.xor, terms)


# Finite fields (Section 3.2)

# GF(2^n) is defined by x^n plus the powers of x listed here.
FIELD_TERMS = {8: (4, 3, 1, 0), 128: (7, 2, 1, 0), 384: (12, 3, 2, 0)}

DIGIT_TO_BYTE = bytes.maketrans(b"01", b"\0\1")
BYTE_TO_PARITY_DIGIT = b"01" * 128


def carryless_mul(a, b):
    """Multiply polynomials over GF(2), one with under 256 coefficients.

    With each coefficient in a byte of its own, one integer multiplication adds
    up all the partial products, and no sum is large enough to carry.
    """
    def spread(value):
        digits = f"{value:b}".encode()
        return int.from_bytes(digits.translate(DIGIT_TO_BYTE), "big")

    sums = spread(a) * spread(b)
    sums = sums.to_bytes(sums.bit_length() // 8 + 1, "big")
    return int(sums.translate(BYTE_TO_PARITY_DIGIT), 2)


def field_mul(a, b, n=LAMBDA):
    """Multiply in GF(2^n)."""
    product = carryless_mul(a, b)
    while high := product >> n:
        product ^= high << n
        for exponent in FIELD_TERMS[n]:
            product ^= high << exponent
    return product


def powers(base, count, n=LAMBDA):
    """Return base^0, ..., base^(count - 1) in GF(2^n)."""
    result = [1]
    while len(result) < count:
        result.append(field_mul(result[-1], base, n))
    return result


def horner(coefficients, point):
    """Evaluate a polynomial over GF(2^128), highest coefficient first."""
    result = 0
    for coefficient in coefficients:
        result = field_mul(result, point) ^ coefficient
    return result


# AES-128 (Section 4.1)
#
# A state is a sequence of 16 bytes, column by column. The linear steps also
# work on commitments to bytes.

def make_sbox():
    units = powers(3, 255, 8)  # 3 generates the multiplicative group.
    sbox = [0x63] * 256
    for exponent, unit in enumerate(units):
        twice = units[-exponent] * 0x101  # Shifting this rotates the inverse.
        sbox[unit] ^= xor_all(bit_slice(twice, 8 - i, 8) for i in range(5))
    return bytes(sbox)


SBOX = make_sbox()
ROUND_CONSTANTS = powers(2, ROUNDS, 8)


def sub_bytes(state):
    return bytes(state).translate(SBOX)


def shift_rows(state):
    return [state[(i + 4 * (i % 4)) % 16] for i in range(16)]


def inverse_shift_rows(state):
    return [state[(i - 4 * (i % 4)) % 16] for i in range(16)]


def double_byte(byte):
    return field_mul(byte, 2, 8)


def mix_columns(state, double=double_byte):
    """Apply MixColumns, given the multiplication of one byte by {02}."""
    return [double(c[r] ^ c[r - 3]) ^ c[r - 3] ^ c[r - 2] ^ c[r - 1]
            for c in chunks(state, 4) for r in range(4)]


def expand_key(key):
    """Return the eleven round keys (Figure 4.2)."""
    round_keys = [key]
    for constant in ROUND_CONSTANTS:
        words = unpack(key, 4)
        words[0] ^= to_int(sub_bytes(key[13:] + key[12:13])) ^ constant
        key = pack(itertools.accumulate(words, operator.xor), 4)
        round_keys.append(key)
    return round_keys


@functools.cache
def round_tables():
    """Tabulate what each byte of the state contributes to a full round."""
    def contribution(position, byte):
        state = [0] * 16
        state[position] = SBOX[byte]
        return to_int(mix_columns(shift_rows(state)))

    return [[contribution(position, byte) for byte in range(256)]
            for position in range(16)]


def aes_encrypt(key, blocks):
    """Encrypt each of the concatenated 16-byte blocks (Figure 4.3)."""
    if ciphers is not None:
        aes = ciphers.Cipher(ciphers.algorithms.AES(key), ciphers.modes.ECB())
        return aes.encryptor().update(blocks)

    tables = round_tables()
    first_key, *middle_keys, last_key = map(to_int, expand_key(key))
    output = []
    for block in unpack(blocks):
        state = to_bytes(block ^ first_key, 16)
        for round_key in middle_keys:
            mixed = xor_all(map(operator.getitem, tables, state))
            state = to_bytes(mixed ^ round_key, 16)
        output.append(to_int(shift_rows(sub_bytes(state))) ^ last_key)
    return pack(output)


# The PRG and the hash functions (Sections 3.3 and 4.2)

# The domain bytes.
H_LEAF_KEY = 0
H_COMMITMENT = 1
H_COINS = 3
H_IV = 4
H_GATE = 5
H_IV_PRE = 7  # not in v3.0
H_MESSAGE = 8
H_CHALL_1 = 9
H_CHALL_2 = 10
H_CHALL_3 = 11
H_LABEL = 12  # not in v3.0


def shake(domain, data, length):
    """Compute what docs/faest-prime.md calls H(domain, data, length)."""
    return hashlib.shake_128(data + bytes([domain])).digest(length)


def prg(seed, iv, tweak, length):
    """Expand a seed to 'length' bytes by AES in counter mode (Figure 3.6)."""
    counter = to_int(iv[:4])
    rest = iv[4:12] + to_bytes((to_int(iv[12:]) + tweak) % 2**32, 4)
    blocks = b"".join(to_bytes((counter + i) % 2**32, 4) + rest
                      for i in range((length + 15) // 16))
    return aes_encrypt(seed, blocks)[:length]


def vole_hash(chall_1, values, masks):
    """Hash one side of the VOLE to four field elements (Figure 4.4)."""
    keys = unpack(chall_1)  # The last key has only 64 bits.
    r, points = keys[:4], keys[4:]
    y = [horner(values + masks[:PROOF_MASKS], point) for point in points]
    return [field_mul(r[j], y[0]) ^ y[j + 1] ^ masks[PROOF_MASKS + j]
            for j in range(4)]


def zk_hash(chall_2, values):
    """Hash one value per constraint (Figure 4.4). The caller adds the mask."""
    r0, r1, s, t = unpack(chall_2)  # t has only 64 bits.
    return field_mul(r0, horner(values, s)) ^ field_mul(r1, horner(values, t))


# The all-but-one vector commitment (Section 5)
#
# All repetitions share one binary tree, in which node n has the children
# 2n + 1 and 2n + 2. 'hidden' lists the unopened leaf of each repetition.

def leaf_node(p, i, j):
    """Return the node that is leaf j of repetition i (Figure 5.2)."""
    depth, deeper = divmod(p.n_delta, p.tau)
    common = 1 << depth  # Every repetition has at least this many leaves.
    if j < common:
        return p.leaves - 1 + p.tau * j + i
    return p.leaves - 1 + p.tau * common + deeper * (j - common) + i


def revealed_nodes(p, hidden):
    """List the nodes that an opening reveals, in order (Figure 5.4)."""
    on_path, siblings = set(), set()
    for i, j in enumerate(hidden):
        node = leaf_node(p, i, j)
        while node > 0:
            on_path.add(node)
            siblings.add(node + 1 if node % 2 else node - 1)
            node = (node - 1) // 2
    return sorted(siblings - on_path, reverse=True)


class Tree:
    """All that follows from some known nodes (Figures 5.3 to 5.5).

    The signer starts from the root. The verifier starts from an opening, which
    also gives it the commitments of the hidden leaves. Their seeds are None.
    """

    def __init__(self, p, iv, known_nodes, hidden_commitments=None):
        self.p = p
        self.nodes = nodes = dict(known_nodes)
        for n in range(p.leaves - 1):
            if n in nodes:
                children = prg(nodes[n], iv, n, 32)
                nodes[2 * n + 1], nodes[2 * n + 2] = chunks(children, 16)

        leaf_key = to_int(shake(H_LEAF_KEY, iv, 48))

        def seed_and_commitment(i, j):
            leaf = nodes.get(leaf_node(p, i, j))
            if leaf is None:
                return None, hidden_commitments[i]
            tweak = p.leaves - 1 + i
            if p.even_mansour:
                return leaf, prg(leaf, iv, tweak, 32)
            seed, pad = split(prg(leaf, iv, tweak, 64), [16, 48])
            product = field_mul(to_int(seed), leaf_key, 384)
            return seed, to_bytes(product ^ to_int(pad), 48)

        self.seeds, self.commitments = [], []
        for i, depth in enumerate(p.depths):
            pairs = [seed_and_commitment(i, j) for j in range(1 << depth)]
            self.seeds.append([seed for seed, _ in pairs])
            self.commitments.append([commitment for _, commitment in pairs])
        digests = [shake(H_COMMITMENT, b"".join(commitments), 32)
                   for commitments in self.commitments]
        self.com = shake(H_COMMITMENT, b"".join(digests), 32)

    def open(self, hidden):
        """Return the opening of all but the hidden leaves, without padding."""
        commitments = [self.commitments[i][j] for i, j in enumerate(hidden)]
        nodes = [self.nodes[n] for n in revealed_nodes(self.p, hidden)]
        return b"".join(commitments + nodes)

    @classmethod
    def from_opening(cls, p, iv, hidden, opening):
        """Expand an unpadded opening, whose length the caller has checked."""
        start = p.opening_bytes(0)
        commitments = chunks(opening[:start], p.leaf_commitment_bytes)
        nodes = chunks(opening[start:], 16)
        known_nodes = zip(revealed_nodes(p, hidden), nodes, strict=True)
        return cls(p, iv, known_nodes, commitments)


# VOLE correlations (Section 6)
#
# The signer ends up with u and v, and the verifier with Delta and
# q = v + u * Delta. There is one such correlation for each witness bit, where
# u is a bit, and one for each mask, where u is a field element. They are made
# from a bit matrix with one column for each bit of the challenge.

def convert_to_vole(p, iv, i, seeds):
    """Return u and the columns of repetition i (Figure 5.6)."""
    length = (p.vole_rows + 7) // 8
    level = [0 if seed is None else to_int(prg(seed, iv, 2**31 + i, length))
             for seed in seeds]
    columns = []
    while len(level) > 1:
        columns.append(xor_all(level[1::2]))
        level = xor(level[0::2], level[1::2])
    return level[0], columns


def gate_pads(p, iv, columns, offset=0):
    """Hash each gate's label plus an offset. Row m has the bits of mask m."""
    pads = []
    for gate, form in enumerate(p.tables.g):
        label = bit_slice(combine(columns, form) ^ offset, 0, LAMBDA)
        data = iv + to_bytes(gate, 4) + to_bytes(label, 16)
        pads.append(to_int(shake(H_GATE, data, 2)))
    return transpose(pads, MASKS)


def lift_to_field(p, columns, gate_shares):
    """Return v or q for the witness bits, and v or q for the masks."""
    tables = p.tables
    rows = transpose(columns, p.vole_rows)
    masks = []
    for m in range(MASKS):
        # Repetition i gives a share of mask * Delta modulo its tree modulus.
        block = [split_bits(row, p.depths)
                 for row in rows[p.mask_row(m):p.mask_row(m + 1)]]
        residues = []
        for i, depth in enumerate(p.depths):
            product = xor_all(block[t][i] << t for t in range(depth))
            residues.append(poly_mod(product, tables.moduli[i]))
        masks.append(apply_rows(tables.w_tree, concatenate(residues, p.depths))
                     ^ apply_rows(tables.w_gate, gate_shares[m]))
    return [combine(tables.w_crt, row) for row in rows[:p.witness_bits]], masks


def vole_commit(p, iv, r, tree):
    """Return c, c_mult and the signer's correlations (Figure 6.2)."""
    us, columns = [], []
    for i, seeds in enumerate(tree.seeds):
        u_i, columns_i = convert_to_vole(p, iv, i, seeds)
        us.append(u_i)
        columns += columns_i
    u = bit_slice(us[0], 0, p.witness_bits)
    c = pack((u ^ bit_slice(u_i, 0, p.witness_bits) for u_i in us[1:]),
             p.witness_bits // 8)

    # The repetitions fix a mask's residues, and u_hi supplies the other bits.
    u_hi = to_int(prg(r, iv, 2**31 - 1, (MASKS * p.w_grind + 7) // 8))
    u_masks = []
    for m, high in enumerate(split_bits(u_hi, [p.w_grind] * MASKS)):
        residues = [bit_slice(u_i, p.mask_row(m), depth)
                    for u_i, depth in zip(us, p.depths)]
        low = concatenate(residues, p.depths)
        u_masks.append(combine(p.tables.mask_basis, low | high << p.n_delta))

    # The verifier will know one of each gate's two labels, which differ by u.
    pads_0 = gate_pads(p, iv, columns)
    pads_1 = gate_pads(p, iv, columns, offset=u)
    gate_inputs = [apply_rows(p.tables.f, mask) for mask in u_masks]
    c_mult = pack(xor(xor(pads_0, pads_1), gate_inputs), GATES // 8)
    v, v_masks = lift_to_field(p, columns, pads_0)
    return c, c_mult, u, v, u_masks, v_masks


def vole_reconstruct(p, iv, hidden, tree, c, c_mult):
    """Return Delta and the verifier's correlations (Figure 6.3)."""
    corrections = [0] + unpack(c, p.witness_bits // 8)
    columns = []
    for i, seeds in enumerate(tree.seeds):
        permuted = [seeds[j ^ hidden[i]] for j in range(len(seeds))]
        _, columns_i = convert_to_vole(p, iv, i, permuted)
        columns += [column ^ corrections[i] if hidden[i] >> t & 1 else column
                    for t, column in enumerate(columns_i)]

    delta_residues = concatenate(hidden, p.depths)
    gate_inputs = apply_rows(p.tables.g, delta_residues)
    gate_corrections = [gate_inputs & row
                        for row in unpack(c_mult, GATES // 8)]
    gate_shares = xor(gate_pads(p, iv, columns), gate_corrections)
    q, q_masks = lift_to_field(p, columns, gate_shares)
    return combine(p.tables.w_crt, delta_residues), q, q_masks


# Commitments to field elements (Figures 7.1 and 7.3)
#
# A commitment is a polynomial whose leading coefficient is the committed
# value. The signer knows the polynomial, and the verifier its value at Delta.
# '^' adds, after aligning the leading coefficients, and '*' multiplies. An
# integer operand is a public constant, that is, a polynomial of degree 0.

class SignerCommitment:
    def __init__(self, coefficients):
        self.coefficients = coefficients  # highest first

    @staticmethod
    def _coefficients(operand):
        return [operand] if isinstance(operand, int) else operand.coefficients

    def __xor__(self, other):
        pairs = itertools.zip_longest(
            self.coefficients, self._coefficients(other), fillvalue=0)
        return SignerCommitment([a ^ b for a, b in pairs])

    __rxor__ = __xor__

    def __mul__(self, other):
        left, right = self.coefficients, self._coefficients(other)
        product = [0] * (len(left) + len(right) - 1)
        for i, a in enumerate(left):
            for j, b in enumerate(right):
                product[i + j] ^= field_mul(a, b)
        return SignerCommitment(product)

    def lifted(self, degree):
        """Raise to a degree and return the coefficients, lowest first."""
        padding = [0] * (degree + 1 - len(self.coefficients))
        return padding + self.coefficients[::-1]


class VerifierCommitment:
    def __init__(self, value, degree, delta_powers):
        self.value = value
        self.degree = degree
        self.delta_powers = delta_powers

    def _new(self, value, degree):
        return VerifierCommitment(value, degree, self.delta_powers)

    def _commitment(self, operand):
        return self._new(operand, 0) if isinstance(operand, int) else operand

    def __xor__(self, other):
        other = self._commitment(other)
        degree = max(self.degree, other.degree)
        return self._new(self.lifted(degree) ^ other.lifted(degree), degree)

    __rxor__ = __xor__

    def __mul__(self, other):
        other = self._commitment(other)
        return self._new(field_mul(self.value, other.value),
                         self.degree + other.degree)

    def lifted(self, degree):
        """Raise to a degree and return the value at Delta."""
        if degree == self.degree:
            return self.value
        return field_mul(self.value, self.delta_powers[degree - self.degree])


# The constraints of the one-way function (Section 7)

# The image of {02} under the embedding of GF(2^8) in GF(2^128) (Appendix A.1).
ALPHA = to_int(bytes.fromhex("0dce6055ace83fa11c9a97a955853d05"))
ALPHA_POWERS = powers(ALPHA, 8)

# The S-box's affine map is ZETA[8] + sum of ZETA[i] * x^(2^i) (Appendix A.2).
ZETA = [combine(ALPHA_POWERS, byte)
        for byte in (0x05, 0x09, 0xf9, 0x25, 0xf4, 0x01, 0xb5, 0x8f, 0x63)]

# Bit i of a square in GF(2^8) is the sum of the bits SQUARE_TERMS[i].
SQUARE_TERMS = ((0, 4, 6), (4, 6, 7), (1, 5), (4, 5, 6, 7),
                (2, 4, 7), (5, 6), (3, 5), (6, 7))


class Byte(tuple):
    """Eight bits, lowest first, each a commitment or a public 0 or 1."""

    @classmethod
    def public(cls, value):
        return cls(split_bits(value, [1] * 8))

    def __xor__(self, other):
        return Byte(xor(self, other))

    def double(self):
        """Multiply by {02} (Figure 7.9)."""
        b0, b1, b2, b3, b4, b5, b6, b7 = self
        return Byte([b7, b0 ^ b7, b1, b2 ^ b7, b3 ^ b7, b4, b5, b6])

    def square(self):
        """Square in GF(2^8) (Figure 7.5)."""
        return Byte(xor_all(self[i] for i in terms) for terms in SQUARE_TERMS)

    def inverse_affine(self):
        """Undo the affine map of the S-box (Figure 7.6)."""
        linear = (self[i - 1] ^ self[i - 3] ^ self[i - 6] for i in range(8))
        return Byte(linear) ^ Byte.public(0x05)

    def embed(self):
        """Combine the bits into one element of GF(2^128) (Figure 7.4)."""
        return xor_all(bit * power for bit, power in zip(self, ALPHA_POWERS))

    def conjugates(self, count=8):
        """Return x, x^2, x^4, ... as elements of GF(2^128) (Figure 7.5)."""
        squares = [self]
        while len(squares) < count:
            squares.append(squares[-1].square())
        return [byte.embed() for byte in squares]


def public_state(data):
    return [Byte.public(value) for value in data]


def sbox_output(byte):
    """Commit in degree 7 to the S-box's output on a byte (Figure 7.7)."""
    # Conjugate i of the inverse is the product of all the byte's conjugates
    # but number i. The affine map weights that product with ZETA[i].
    conjugates = byte.conjugates()
    total, product = ZETA[0], conjugates[0]
    for i in range(1, 8):
        total = conjugates[i] * total ^ product * ZETA[i]
        product *= conjugates[i]
    return total ^ ZETA[8]


def sbox_input(byte):
    """Commit in degree 7 to the S-box's preimage of a byte (Figure 7.7)."""
    conjugates = byte.inverse_affine().conjugates()
    return functools.reduce(operator.mul, conjugates[1:])


def extend_witness(p, k, x):
    """Return the witness as bytes (Figure 7.13).

    It is k, then the first word of each later round key if the round keys are
    secret, then the state after ShiftRows in rounds 2, 4, 6 and 8.
    """
    key, block = (x, k) if p.even_mansour else (k, x)
    round_keys = expand_key(key)
    witness = k
    if not p.even_mansour:
        witness += b"".join(round_key[:4] for round_key in round_keys[1:])
    state = xor(block, round_keys[0])
    for r in range(1, ROUNDS - 1):
        state = shift_rows(sub_bytes(state))
        if r % 2 == 0:
            witness += bytes(state)
        state = xor(mix_columns(state), round_keys[r])
    return witness


def key_schedule_constraints(key, first_words):
    """Return the constraints and the round keys (Figures 7.14 to 7.16)."""
    constraints, round_keys = [], [key]
    for word, constant in zip(first_words, ROUND_CONSTANTS, strict=True):
        previous = round_keys[-1]
        sbox_inputs = previous[13:] + previous[12:13]
        sbox_outputs = xor(word, previous[:4])
        sbox_outputs[0] ^= Byte.public(constant)
        for before, after in zip(sbox_inputs, sbox_outputs):
            # a and b are inverses of each other, or both are zero.
            a, a_squared = before.conjugates(2)
            b, b_squared = after.inverse_affine().conjugates(2)
            constraints += [a_squared * b ^ a, a * b_squared ^ b]
        round_key = list(word)
        for i in range(4, 16):
            round_key.append(round_key[i - 4] ^ previous[i])
        round_keys.append(round_key)
    return constraints, round_keys


def encryption_constraints(round_keys, plaintext, ciphertext, states):
    """Return 16 constraints for each pair of rounds (Figure 7.17).

    The input of the pair's second S-box layer is computed forwards from one
    committed state and backwards from the next, and the two must be equal.
    """
    states = states + [xor(ciphertext, round_keys[ROUNDS])]
    inputs = [plaintext] + [mix_columns(s, Byte.double) for s in states[:-1]]
    constraints = []
    for r, before, after in zip(range(0, ROUNDS, 2), inputs, states):
        forward = [sbox_output(byte) for byte in xor(before, round_keys[r])]
        forward = mix_columns(shift_rows(forward), lambda byte: byte * ALPHA)
        forward = xor(forward, [byte.embed() for byte in round_keys[r + 1]])
        backward = [sbox_input(byte) for byte in inverse_shift_rows(after)]
        constraints += xor(forward, backward)
    return constraints


def owf_constraints(p, pk, bits):
    """Return commitments that a valid witness makes zero (Figure 7.18)."""
    constraints = [bit * (bit ^ 1) for bit in bits]  # from Figure 7.19
    constraints.append(bits[0] * bits[1])

    x, y = chunks(pk, 16)
    witness = [Byte(byte) for byte in chunks(bits, 8)]
    k, key_words, states = witness[:16], witness[16:-64], witness[-64:]
    if p.even_mansour:
        round_keys = [public_state(round_key) for round_key in expand_key(x)]
        plaintext, ciphertext = k, xor(k, public_state(y))
    else:
        more, round_keys = key_schedule_constraints(k, chunks(key_words, 4))
        constraints += more
        plaintext, ciphertext = public_state(x), public_state(y)
    return constraints + encryption_constraints(
        round_keys, plaintext, ciphertext, chunks(states, 16))


def owf_prove(p, pk, chall_2, witness, v, u_masks, v_masks):
    """Return the QuickSilver coefficients a_0 to a_6 (Figure 7.19)."""
    bits = [SignerCommitment([witness >> i & 1, v_i])
            for i, v_i in enumerate(v)]
    constraints = [z.lifted(DEGREE) for z in owf_constraints(p, pk, bits)]
    if any(z[DEGREE] for z in constraints):
        raise ValueError("k is not a valid secret key for this public key")
    # Mask j is the polynomial (v + u * X) * X^j.
    masks = xor(v_masks[:PROOF_MASKS] + [0], [0] + u_masks[:PROOF_MASKS])
    return [zk_hash(chall_2, [z[j] for z in constraints]) ^ masks[j]
            for j in range(DEGREE)]


def owf_verify(p, pk, chall_2, d, delta, q, q_masks, a_1_to_6):
    """Return the only a_0 with which the proof is correct (Figure 7.19)."""
    delta_powers = powers(delta, DEGREE + 1)
    bits = [VerifierCommitment(q_i ^ delta * (d >> i & 1), 1, delta_powers)
            for i, q_i in enumerate(q)]
    constraints = [z.lifted(DEGREE) for z in owf_constraints(p, pk, bits)]
    return (zk_hash(chall_2, constraints)
            ^ horner(reversed(q_masks[:PROOF_MASKS]), delta)
            ^ horner(reversed([0] + a_1_to_6), delta))


# The two variants (Section 8 and docs/faest-prime.md)

def variant_id(p):
    return bytes([1, p.row])


def derive_coins(variant, p, k, mu, rho):
    """Return r and iv_pre."""
    if variant == V3:
        return chunks(shake(H_COINS, k + mu + rho, 32), 16)
    r, s = split(shake(H_COINS, variant_id(p) + k + mu + rho, 48), [16, 32])
    return r, shake(H_IV_PRE, s + mu, 16)


def derive_binding(variant, p, pk, mu):
    """Return what iv and chall_1 are bound to: mu in v3.0, otherwise lbl."""
    if variant == V3:
        return mu
    return shake(H_LABEL, variant_id(p) + pk, 32)


def mask_coefficients(variant, mu, a_1_to_6):
    """In FAEST′, add mu to a_1 || a_2. Doing so again removes it."""
    if variant != PRIME:
        return a_1_to_6
    return xor(a_1_to_6[:2], unpack(mu)) + a_1_to_6[2:]


class LastChallenge:
    """The last challenge, whose digest is chall_3."""

    def __init__(self, variant, p, mu):
        self.p = p
        self.suffix = mu if variant == PRIME else b""

    def digest(self, chall_2, a, ctr):
        return shake(H_CHALL_3, chall_2 + pack(a) + self.suffix + ctr, 16)

    def hidden_leaves(self, digest):
        """Decode a digest (Figure 5.7), or return None if it is not valid."""
        chall_3 = to_int(digest)
        if chall_3 >> self.p.n_delta:
            return None
        return split_bits(chall_3, self.p.depths)


def signature_layout(p):
    """Map the names of the fields, in order, to their lengths."""
    return dict(c=(p.tau - 1) * p.witness_bits // 8,
                c_mult=MASKS * GATES // 8,
                u_tilde=4 * 16,
                d=p.witness_bits // 8,
                a=(DEGREE - 1) * 16,
                decom=p.opening_bytes(p.t_open),
                digest=16, iv_pre=16, ctr=4)


@dataclasses.dataclass(frozen=True)
class Signature:
    c: bytes
    c_mult: bytes
    u_tilde: bytes
    d: bytes
    a: bytes  # a_1 to a_6, after mask_coefficients
    decom: bytes  # padded with zeros
    digest: bytes  # chall_3
    iv_pre: bytes
    ctr: bytes

    def encode(self, p):
        return b"".join(getattr(self, name) for name in signature_layout(p))

    @classmethod
    def decode(cls, p, data):
        """Split a signature into its fields, or return None."""
        layout = signature_layout(p)
        if len(data) != sum(layout.values()):
            return None
        return cls(**dict(zip(layout, split(data, layout.values()))))


def public_key(p, k, x):
    """Return x || y (Figure 8.1). Bits 0 and 1 of k must not both be set."""
    if p.even_mansour:
        return x + bytes(xor(aes_encrypt(x, k), k))
    return x + aes_encrypt(k, x)


def sign(variant, p, k, pk, message, rho):
    """Sign as a single signer, with the randomness rho (Figure 8.2)."""
    if (len(k), len(pk), len(rho)) != (16, 32, 16):
        raise ValueError("k, pk and rho must have 16, 32 and 16 bytes")
    mu = shake(H_MESSAGE, pk + message, 32)
    binding = derive_binding(variant, p, pk, mu)
    r, iv_pre = derive_coins(variant, p, k, mu, rho)
    iv = shake(H_IV, iv_pre + binding, 16)

    # Commit to the VOLE.
    tree = Tree(p, iv, {0: r})
    c, c_mult, u, v, u_masks, v_masks = vole_commit(p, iv, r, tree)
    chall_1 = shake(H_CHALL_1, binding + tree.com + c + c_mult + iv_pre, 136)

    # Show that it is consistent, and commit to the witness.
    u_bits = split_bits(u, [1] * p.witness_bits)
    u_tilde = pack(vole_hash(chall_1, u_bits, u_masks))
    v_tilde = pack(vole_hash(chall_1, v, v_masks))
    witness = to_int(extend_witness(p, k, x=pk[:16]))
    d = to_bytes(witness ^ u, p.witness_bits // 8)
    chall_2 = shake(H_CHALL_2, chall_1 + u_tilde + v_tilde + d, 56)

    a = owf_prove(p, pk, chall_2, witness, v, u_masks, v_masks)

    # Grind for a valid challenge with a short opening.
    challenge = LastChallenge(variant, p, mu)
    for counter in range(2**32):
        ctr = to_bytes(counter, 4)
        digest = challenge.digest(chall_2, a, ctr)
        hidden = challenge.hidden_leaves(digest)
        if hidden is not None and len(revealed_nodes(p, hidden)) <= p.t_open:
            break
    else:
        raise RuntimeError("no counter gives an acceptable challenge")

    decom = tree.open(hidden).ljust(p.opening_bytes(p.t_open), b"\0")
    a_sent = pack(mask_coefficients(variant, mu, a[1:]))
    signature = Signature(c, c_mult, u_tilde, d, a_sent, decom, digest,
                          iv_pre, ctr)
    return signature.encode(p)


def verify(variant, p, pk, message, signature):
    """Return whether a signature is valid (Figure 8.3)."""
    s = Signature.decode(p, signature)
    if s is None or len(pk) != 32:
        return False
    mu = shake(H_MESSAGE, pk + message, 32)
    binding = derive_binding(variant, p, pk, mu)
    iv = shake(H_IV, s.iv_pre + binding, 16)
    a_1_to_6 = mask_coefficients(variant, mu, unpack(s.a))

    challenge = LastChallenge(variant, p, mu)
    hidden = challenge.hidden_leaves(s.digest)
    if hidden is None:
        return False

    # The opening must fit in its field, which enforces T_open, and be padded
    # with zeros.
    length = p.opening_bytes(len(revealed_nodes(p, hidden)))
    opening, padding = s.decom[:length], s.decom[length:]
    if len(opening) < length or any(padding):
        return False

    tree = Tree.from_opening(p, iv, hidden, opening)
    delta, q, q_masks = vole_reconstruct(p, iv, hidden, tree, s.c, s.c_mult)
    chall_1 = shake(
        H_CHALL_1, binding + tree.com + s.c + s.c_mult + s.iv_pre, 136)

    shifts = [field_mul(delta, u) for u in unpack(s.u_tilde)]
    v_tilde = pack(xor(vole_hash(chall_1, q, q_masks), shifts))
    chall_2 = shake(H_CHALL_2, chall_1 + s.u_tilde + v_tilde + s.d, 56)

    a_0 = owf_verify(p, pk, chall_2, to_int(s.d), delta, q, q_masks, a_1_to_6)
    return challenge.digest(chall_2, [a_0] + a_1_to_6, s.ctr) == s.digest
