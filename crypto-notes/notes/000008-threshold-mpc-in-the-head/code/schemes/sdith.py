"""SDitH 3.0 at level 1 as a selection signature.

The last hash is H = Hash_piop, its input is iota = (pk, h_lines, alpha_1, ...,
alpha_4) and the message itself, and the hidden value is a = (alpha_1, ...,
alpha_4). The table lists the nodes of the one tree, or their sketch. Names
follow the specification. Where it leaves an encoding open, or differs from the
known answers, the known answers decide.

Bit strings are numpy arrays of bytes, with bit i in byte i // 8 at position
i % 8. Arrays of elements of K have a last axis of 16 bytes (see field.py).
"""
import hashlib
from dataclasses import dataclass

import numpy as np

from . import cipher, field, tree
from .selection import Challenge, SelectionSignature


@dataclass(frozen=True)
class Parameters:
    kappa: int            # N = 2^kappa leaves in each repetition
    tau: int              # repetitions
    t_open: int           # greatest number of opened nodes
    w_pow: int            # bits of grinding
    cipher_grinding: bool


SETS = {
    "sdith-fast": Parameters(7, 18, 107, 4, False),
    "sdith-fast-cipherpow": Parameters(7, 17, 101, 11, True),
    "sdith-short": Parameters(11, 11, 109, 9, False),
    "sdith-short-cipherpow": Parameters(11, 11, 109, 9, True),
}

# The regular syndrome decoding instance, common to all sets of level 1.
LENGTH, WEIGHT, CODIMENSION = 10360, 56, 432
CHUNK = LENGTH // WEIGHT               # each chunk of the solution has one nonzero bit
ARITIES = (4, 4, 4, 3)                 # a position in a chunk has one digit for each arity
DEGREE = len(ARITIES)
CHUNK_BITS = sum(mu - 1 for mu in ARITIES)
SYNDROME_BYTES = CODIMENSION // 8
LIMBS = -(-CODIMENSION // 128)         # elements of K that hold a syndrome

# The stream of a leaf has three parts, in this order: check, witness, masks.
CHECK_BYTES = (128 + 16) // 8
WITNESS_BYTES = WEIGHT * CHUNK_BITS // 8
MASK_BYTES = 16 * (DEGREE - 1)
STREAM_BYTES = CHECK_BYTES + WITNESS_BYTES + MASK_BYTES
STREAM_BLOCKS = -(-STREAM_BYTES // 16)
CHECK = slice(0, 8 * CHECK_BYTES)
WITNESS = slice(CHECK.stop, CHECK.stop + 8 * WITNESS_BYTES)
MASKS = slice(WITNESS.stop, 8 * STREAM_BYTES)

HASH_BAVC, HASH_AUX, HASH_LINES, HASH_PIOP, GRIND_KEYS, GRIND_INDICES = (
    bytes([i]) for i in range(1, 7))


def shake(*parts, length=32):
    return hashlib.shake_128(b"".join(bytes(p) for p in parts)).digest(length)


def as_array(data):
    return np.frombuffer(bytes(data), np.uint8)


def bits(data):
    """Unpack the last axis of an array of bytes into bits."""
    return np.unpackbits(data, axis=-1, bitorder="little")


def pack(bit_array):
    return np.packbits(bit_array.astype(np.uint8), axis=-1, bitorder="little")


def element(value):
    return field.from_ints([value])[0]


def multiply(u, v):
    """Entrywise product of two arrays of elements of K, with broadcasting."""
    u, v = np.broadcast_arrays(u, v)
    shape = u.shape
    u = np.ascontiguousarray(u).reshape(-1, 16)
    v_bits = bits(np.ascontiguousarray(v).reshape(-1, 16))
    result = np.zeros((len(u), 2), np.uint64)
    for i in range(128):
        result ^= u.view(np.uint64) * v_bits[:, i:i + 1]
        u = field.times_x(u)
    return result.view(np.uint8).reshape(shape)


def weighted_sum(v, step):
    """The sum over k of X^(step k) v[..., k, :]."""
    powers = field.from_ints([1 << (step * k) for k in range(v.shape[-2])])
    return np.bitwise_xor.reduce(multiply(v, powers), axis=-2)


def counter_mode(seed, block_count):
    """The generator of the key pair: AES under seed at the blocks 0, 1, 2, ..."""
    return cipher.encrypt(seed, field.from_ints(range(block_count)))


def gray(i):
    return i ^ (i >> 1)


# ---- The instance and the constraints


def expand_matrix(seed):
    """The columns of H', each cut from LIMBS whole blocks and padded with zeros."""
    count = LENGTH - CODIMENSION
    columns = counter_mode(seed, count * LIMBS).reshape(count, 16 * LIMBS).copy()
    columns[:, SYNDROME_BYTES:] = 0
    return columns


def expand_positions(seed):
    """The position of the nonzero bit in each chunk, by rejection sampling."""
    limit = 2**32 - 2**32 % CHUNK
    block_count = WEIGHT // 4
    while True:
        words = counter_mode(seed, block_count).reshape(-1).view("<u4")
        accepted = words[words < limit]
        if len(accepted) >= WEIGHT:
            return [int(v) % CHUNK for v in accepted[:WEIGHT]]
        block_count += 1


def encode_witness(positions):
    """Each digit p of a position becomes mu - 1 bits: all zero for p = 0, else bit p - 1."""
    witness = []
    for position in positions:
        for mu in ARITIES:
            position, digit = divmod(position, mu)
            witness += [int(digit == k) for k in range(1, mu)]
    return pack(np.array(witness))


class Constraints:
    """The batched constraints f for a public key and a digest h_lines: a polynomial
    of degree 4 in the bits of the witness that vanishes at the witness."""

    def __init__(self, pk, h_lines):
        gammas = field.vector(shake(h_lines, length=16 * (LIMBS + WEIGHT)))
        gamma, self.gamma_unitary = field.to_ints(gammas[:LIMBS]), gammas[LIMBS:]
        identity = np.zeros((CODIMENSION, 128 * LIMBS), np.uint8)
        identity[np.arange(CODIMENSION), np.arange(CODIMENSION)] = 1
        syndrome = as_array(pk[16:] + bytes(16 * LIMBS - SYNDROME_BYTES))
        columns = np.concatenate([pack(identity), expand_matrix(pk[:16]), syndrome[None]])
        batched = np.zeros((len(columns), 16), np.uint8)
        for j in range(LIMBS):
            batched ^= field.scale(gamma[j], columns[:, 16 * j:16 * j + 16])
        self.columns = batched[:-1].reshape(WEIGHT, CHUNK, 16)
        self.syndrome = batched[-1]

    def at(self, values):
        """f at each row of values, an array of shape (points, witness bits, 16)."""
        values = values.reshape(len(values), WEIGHT, CHUNK_BITS, 16)
        nodes = np.broadcast_to(self.columns, (len(values),) + self.columns.shape)
        checks, start = [], 0
        for mu in ARITIES:
            digit = values[:, :, start:start + mu - 1]
            start += mu - 1
            # At most one bit of the digit is set.
            checks.append(multiply(weighted_sum(digit, 1), weighted_sum(digit[:, :, :-1], mu - 1))
                          ^ weighted_sum(digit[:, :, :-1], mu))
            # One level of multiplexers. A gate with missing inputs repeats its first one.
            count = nodes.shape[2]
            index = np.arange(-(-count // mu) * mu).reshape(-1, mu)
            index = np.where(index < count, index, index[:, :1])
            inputs = nodes[:, :, index]
            steps = multiply(inputs[:, :, :, 1:] ^ inputs[:, :, :, :1], digit[:, :, None])
            nodes = inputs[:, :, :, 0] ^ np.bitwise_xor.reduce(steps, axis=3)
        unitary = multiply(weighted_sum(np.stack(checks, axis=2), 32), self.gamma_unitary)
        return np.bitwise_xor.reduce(nodes[:, :, 0] ^ unitary, axis=1) ^ self.syndrome

    def on_line(self, witness, slope):
        """The coefficients of X^0 to X^4 in f(witness + X slope), by interpolation
        from the values at five points."""
        points = list(range(DEGREE + 1))
        constant = np.zeros_like(slope)
        constant[:, 0] = bits(witness)
        values = self.at(np.stack([constant ^ field.scale(p, slope) for p in points]))
        coefficients = [0] * len(points)
        for p, value in zip(points, field.to_ints(values)):
            basis, denominator = [1], 1
            for other in points:
                if other != p:
                    basis = [a ^ field.mul(b, other) for a, b in zip([0] + basis, basis + [0])]
                    denominator = field.mul(denominator, p ^ other)
            factor = field.mul(value, field.inverse(denominator))
            coefficients = [c ^ field.mul(factor, b) for c, b in zip(coefficients, basis)]
        return coefficients


def fold_masks(lines):
    """For each of the three masks, the sum over j of X^j times its coordinate j."""
    return field.to_ints(weighted_sum(lines[MASKS].reshape(DEGREE - 1, 128, 16), 1))


def consistency(h_aux, columns):
    """[I | M] times an array of bits with one row for each bit of a stream."""
    rows = CHECK.stop
    matrix = as_array(shake(h_aux, length=rows * (STREAM_BYTES - CHECK_BYTES))).reshape(rows, -1)
    product = bits(matrix).astype(np.int32) @ columns[rows:].astype(np.int32)
    return (product & 1).astype(np.uint8) ^ columns[:rows]


# ---- The scheme


class SDitH(SelectionSignature):
    hidden_length = DEGREE

    def __init__(self, name, compact=False):
        self.name, self.compact = name, compact
        self.p = p = SETS[name]
        self.leaves_each = 1 << p.kappa
        self.leaf_count = p.tau * self.leaves_each
        self.sketch = tree.Sketch(self.leaf_count, p.tau, half=False) if compact else None
        self.table_length = self.sketch.length if compact else 2 * self.leaf_count - 2
        self.answer_length = p.t_open
        self.signature_bytes = (16 + 16 * p.t_open + 32 * p.tau + STREAM_BYTES * (p.tau - 1)
                                + CHECK_BYTES + WITNESS_BYTES + 16 * (DEGREE - 1) + 32 + 4)
        self.last_tree = None      # all nodes of the latest run of pre
        self.last_dropped = None   # the unused bytes of its streams, by repetition and leaf

    # Calls of the cipher: the key is a node, the inputs are its labels.

    def labels(self, salt, tweaks, family):
        """TweakSalt for an array of tweaks; family is 1 for the tree, 0 for streams."""
        tweaks = np.asarray(tweaks)
        blocks = np.tile(as_array(salt), tweaks.shape + (1,))
        for i in range(3):
            blocks[..., i] = (tweaks >> (8 * i)) & 255
        if self.p.cipher_grinding:
            blocks[..., 15] = blocks[..., 15] & 0x3F | family << 6
        else:
            blocks[..., 15] = blocks[..., 15] & 0x7F | family << 7
        return blocks

    def tree_labels(self, salt, nodes):
        """The two labels of a node: for its children, or for the commitment of a leaf."""
        return self.labels(salt, 2 * np.asarray(nodes)[..., None] + np.arange(2), 1)

    def stream_labels(self, salt, repetitions):
        tweaks = (np.asarray(repetitions)[..., None] << 16) + np.arange(STREAM_BLOCKS)
        return self.labels(salt, tweaks, 0)

    def _expander(self, salt):
        def expand(nodes, parents):
            children = cipher.encrypt_each(parents, self.tree_labels(salt, nodes))
            return children[:, 0], children[:, 1]
        return expand

    def leaf_node(self, e, i):
        return self.leaf_count + i * self.p.tau + e

    def hidden_leaves(self, ch):
        return [self.leaf_node(e, i) for e, i in enumerate(ch.hidden)]

    def _by_repetition(self, per_leaf):
        """Reorder an array over all leaves into shape (tau, N, ...)."""
        shape = (self.leaves_each, self.p.tau) + per_leaf.shape[1:]
        return per_leaf.reshape(shape).swapaxes(0, 1)

    def _leaves(self, salt, values, known, streams=True):
        """Commitments and streams of the known leaves, zero for the others."""
        nodes = self.leaf_count + np.flatnonzero(known[self.leaf_count:])
        inputs = self.tree_labels(salt, nodes)
        if streams:
            repetitions = (nodes - self.leaf_count) % self.p.tau
            inputs = np.concatenate([inputs, self.stream_labels(salt, repetitions)], axis=1)
        out = np.zeros((self.leaf_count, 16 * inputs.shape[1]), np.uint8)
        out[nodes - self.leaf_count] = cipher.encrypt_each(values[nodes], inputs).reshape(len(nodes), -1)
        out = self._by_repetition(out)
        return out[:, :, :32].copy(), out[:, :, 32:]

    # The line commitment.

    def _fold(self, streams, weights):
        """The vector over K whose entry l is the sum over (e, i) of bit l of stream
        (e, i) times the point with the bits of weights[e, i] at places e kappa and up."""
        rows = np.zeros((128, STREAM_BYTES), np.uint8)
        for e in range(self.p.tau):
            for t in range(self.p.kappa):
                chosen = (weights[e] >> t) & 1 == 1
                rows[e * self.p.kappa + t] = np.bitwise_xor.reduce(streams[e][chosen], axis=0)
        return pack(bits(rows).T)

    def delta_inverse(self, ch):
        return sum(gray(i) << (e * self.p.kappa) for e, i in enumerate(ch.hidden))

    def aux_digest(self, salt, commitments, aux):
        digests = [shake(HASH_BAVC, c.tobytes()) for c in commitments]
        return shake(HASH_AUX, shake(HASH_BAVC, salt, *digests), aux.tobytes())

    def _public_part(self, pk, salt, commitments, masked, h_aux, alpha_base):
        aux, alpha_plain, delta_wit = masked
        pub = {"pk": pk, "salt": salt, "aux": aux, "alpha_plain": alpha_plain,
               "delta_wit": delta_wit,
               "h_lines": shake(HASH_LINES, h_aux, alpha_plain.tobytes(), alpha_base.tobytes(),
                                delta_wit.tobytes())}
        if self.compact:
            pub["commitment_sums"] = np.bitwise_xor.reduce(commitments, axis=1)
        else:
            pub["commitments"] = commitments
        return pub

    # The interface.

    def gen(self, rng):
        coins = rng(32)
        seed_pk, seed_sk = coins[:16], coins[16:]
        positions = expand_positions(seed_sk)
        matrix = expand_matrix(seed_pk)
        syndrome = np.zeros(SYNDROME_BYTES, np.uint8)
        for i, position in enumerate(positions):
            column = i * CHUNK + position   # the parity-check matrix is [I | H']
            if column < CODIMENSION:
                syndrome[column // 8] ^= 1 << (column % 8)
            else:
                syndrome ^= matrix[column - CODIMENSION, :SYNDROME_BYTES]
        pk = seed_pk + syndrome.tobytes()
        return pk + encode_witness(positions).tobytes(), pk

    def pre(self, sk, rng):
        pk, witness = sk[:16 + SYNDROME_BYTES], as_array(sk[16 + SYNDROME_BYTES:])
        coins = rng(32)
        salt = coins[:16]
        values = np.zeros((2 * self.leaf_count, 16), np.uint8)
        known = np.zeros(2 * self.leaf_count, bool)
        values[1], known[1] = as_array(coins[16:]), True
        tree.fill(values, known, self._expander(salt))
        commitments, blocks = self._leaves(salt, values, known)
        streams = blocks[:, :, :STREAM_BYTES]
        self.last_tree, self.last_dropped = values, blocks[:, :, STREAM_BYTES:]

        sums = np.bitwise_xor.reduce(streams, axis=1)
        u, aux = sums[0], sums[1:] ^ sums[0]
        points = gray(np.arange(self.leaves_each))
        v = self._fold(streams, np.tile(points, (self.p.tau, 1)))
        h_aux = self.aux_digest(salt, commitments, aux)
        alpha_plain = pack(consistency(h_aux, bits(u)[:, None])[:, 0])
        alpha_base = pack(consistency(h_aux, bits(v)))
        delta_wit = witness ^ pack(bits(u)[WITNESS])
        pub = self._public_part(pk, salt, commitments, (aux, alpha_plain, delta_wit),
                                h_aux, alpha_base)

        # P_alpha = X sum_k (u_k + v_k X) X^(d - 2 - k) + f(witness + X v_wit)
        alpha = Constraints(pk, pub["h_lines"]).on_line(witness, v[WITNESS])
        constants = field.to_ints(field.vector(pack(bits(u)[MASKS])))
        for k, (constant, slope) in enumerate(zip(constants, fold_masks(v))):
            alpha[DEGREE - 1 - k] ^= constant
            alpha[DEGREE - k] ^= slope
        x = self.sketch.compress(values) if self.compact else values[2:].copy()
        return pub, field.from_ints(alpha[1:]), x

    def sign_reference(self, sk, msg, rng):
        return self.sign(sk, msg, rng)

    def stored(self, pub):
        return pub["h_lines"]

    def inp(self, pk, stored, a):
        return pk + stored + a.tobytes()

    def digest(self, msg):
        return msg

    def last_hash(self, iota, mu):
        return shake(HASH_PIOP, iota, mu)

    def grinding_inputs(self, row, counters):
        """The two keys and the two arrays of inputs of grinding by the cipher."""
        p0, p1, k0, k1 = field.vector(shake(GRIND_KEYS, row, length=64))
        k0[0] &= 0xFE
        k1[0] |= 1
        inputs = []
        for base in (p0, p1):
            blocks = np.tile(base, (len(counters), 1))
            blocks[:, :4] = np.array(counters, "<u4").view(np.uint8).reshape(-1, 4)
            blocks[:, 15] |= 0x80
            inputs.append(blocks)
        return (k0, k1), inputs

    def _grind(self, row, counters):
        """The counters that pass the grinding test, each with the bits of its indices."""
        index_bits, w = self.p.tau * self.p.kappa, self.p.w_pow
        length = (index_bits + w + 7) // 8
        if not self.p.cipher_grinding:
            for counter in counters:
                out = shake(row, counter.to_bytes(4, "little"), length=length)
                value = int.from_bytes(out, "little")
                if (value >> index_bits) % (1 << w) == 0:
                    yield counter, value
            return
        keys, inputs = self.grinding_inputs(row, counters)
        c0, c1 = (cipher.encrypt(k, blocks) for k, blocks in zip(keys, inputs))
        for i in np.flatnonzero(~bits(c0 ^ c1)[:, :w - 1].any(axis=1)):
            out = shake(GRIND_INDICES, row, counters[i].to_bytes(4, "little"),
                        c0[i].tobytes(), c1[i].tobytes(), length=length)
            yield counters[i], int.from_bytes(out, "little")

    def first_admissible(self, row, start, stop):
        for counter, value in self._grind(row, range(start, stop)):
            hidden = [(value >> (e * self.p.kappa)) % self.leaves_each for e in range(self.p.tau)]
            ch = Challenge(row, counter, hidden)
            if any(hidden) and len(tree.cover(self.hidden_leaves(ch))) <= self.p.t_open:
                return ch
        return None

    def sel(self, row, batch=256):
        for start in range(0, 2**32, batch):
            ch = self.first_admissible(row, start, start + batch)
            if ch:
                return ch
        return None

    def phi(self, ch, x):
        leaves = self.hidden_leaves(ch)
        if self.compact:
            return self.sketch.pick(leaves, x)
        return x[np.array(tree.cover(leaves)) - 2]

    def _open_tree(self, salt, ch, z, compact):
        """The values of all open nodes, and the array that marks them."""
        leaves = self.hidden_leaves(ch)
        if compact:
            return self.sketch.recover(leaves, z, self._expander(salt))
        values = np.zeros((2 * self.leaf_count, 16), np.uint8)
        known = np.zeros(2 * self.leaf_count, bool)
        cover = tree.cover(leaves)
        values[cover], known[cover] = z, True
        tree.fill(values, known, self._expander(salt))
        return values, known

    def _opening(self, pub, ch, z):
        """The nodes of the cover and the hidden commitments, by repetition."""
        if not self.compact:
            return z, pub["commitments"][np.arange(self.p.tau), ch.hidden]
        values, known = self._open_tree(pub["salt"], ch, z, True)
        commitments, _ = self._leaves(pub["salt"], values, known, streams=False)
        hidden = pub["commitment_sums"] ^ np.bitwise_xor.reduce(commitments, axis=1)
        return values[tree.cover(self.hidden_leaves(ch))], hidden

    def enc(self, pub, a, ch, z):
        nodes, hidden = self._opening(pub, ch, z)
        path = np.zeros((self.p.t_open, 16), np.uint8)
        path[:len(nodes)] = nodes[::-1]                       # decreasing node numbers
        order = np.argsort(self.hidden_leaves(ch))            # increasing node numbers
        parts = (path, hidden[order], pub["aux"], pub["alpha_plain"], pub["delta_wit"], a[1:])
        return (pub["salt"] + b"".join(p.tobytes() for p in parts)
                + ch.row + ch.counter.to_bytes(4, "little"))

    def evaluate(self, salt, ch, nodes, aux):
        """From the opened nodes: the commitments and streams of the open leaves, and
        q = v + Delta_inv u, the value of the lines that the verifier can compute."""
        values, known = self._open_tree(salt, ch, nodes, False)
        commitments, blocks = self._leaves(salt, values, known)
        streams = blocks[:, :, :STREAM_BYTES]
        # Each repetition gets one more row, aux, with the weight of the hidden leaf.
        hidden_points = gray(np.array(ch.hidden))[:, None]
        weights = gray(np.arange(self.leaves_each))[None] ^ hidden_points
        rows = np.concatenate([np.zeros((1, STREAM_BYTES), np.uint8), aux])[:, None]
        q = self._fold(np.concatenate([streams, rows], axis=1),
                       np.concatenate([weights, hidden_points], axis=1))
        return commitments, streams, q

    def rec(self, pk, salt, ch, nodes, commitments, masked, free):
        """masked is (aux, alpha_plain, delta_wit) and free is (alpha_2, ..., alpha_4)."""
        aux, alpha_plain, delta_wit = masked
        all_commitments, _, q = self.evaluate(salt, ch, nodes, aux)
        all_commitments[np.arange(self.p.tau), ch.hidden] = commitments
        delta_inv = self.delta_inverse(ch)
        delta = field.inverse(delta_inv)
        h_aux = self.aux_digest(salt, all_commitments, aux)
        alpha_base = (pack(consistency(h_aux, bits(q)))
                      ^ bits(alpha_plain)[:, None] * element(delta_inv))
        pub = self._public_part(pk, salt, all_commitments, masked, h_aux, alpha_base)

        # The value of P_alpha at Delta fixes alpha_1.
        p_wit = field.scale(delta, q[WITNESS])
        p_wit[:, 0] ^= bits(delta_wit)
        value = field.to_ints(Constraints(pk, pub["h_lines"]).at(p_wit[None]))[0]
        alpha_1 = field.mul(value, delta_inv)
        power = delta
        for alpha, mask in zip(field.to_ints(free), reversed(fold_masks(q)), strict=True):
            alpha_1 ^= field.mul(alpha ^ mask, power)
            power = field.mul(power, delta)
        return pub, np.concatenate([element(alpha_1)[None], free])

    def rec_inputs(self, pub, a, ch, z):
        """The arguments of rec for an honest session."""
        nodes, hidden = self._opening(pub, ch, z)
        masked = (pub["aux"], pub["alpha_plain"], pub["delta_wit"])
        return pub["pk"], pub["salt"], ch, nodes, hidden, masked, a[1:]

    def sim(self, pk, ch, rng):
        def uniform(*shape):
            return as_array(rng(int(np.prod(shape)))).reshape(shape)
        z = uniform(len(tree.cover(self.hidden_leaves(ch))), 16)
        masked = (uniform(self.p.tau - 1, STREAM_BYTES), uniform(CHECK_BYTES),
                  uniform(WITNESS_BYTES))
        plain = SDitH(self.name) if self.compact else self
        pub, a = plain.rec(pk, rng(16), ch, z, uniform(self.p.tau, 32), masked,
                           uniform(DEGREE - 1, 16))
        return pub, a, z

    def verify(self, pk, mu, sig):
        if len(sig) != self.signature_bytes or len(pk) != 16 + SYNDROME_BYTES:
            return False
        p = self.p
        sizes = (16, 16 * p.t_open, 32 * p.tau, STREAM_BYTES * (p.tau - 1), CHECK_BYTES,
                 WITNESS_BYTES, 16 * (DEGREE - 1), 32, 4)
        parts = np.split(as_array(sig), np.cumsum(sizes)[:-1])
        salt, path, hidden, aux, alpha_plain, delta_wit, free, row, counter = parts
        ch = self.challenge_at(row.tobytes(), int.from_bytes(counter.tobytes(), "little"))
        if ch is None:
            return False
        leaves = self.hidden_leaves(ch)
        path, count = path.reshape(-1, 16), len(tree.cover(leaves))
        if path[count:].any():
            return False
        commitments = np.zeros((p.tau, 32), np.uint8)
        commitments[np.argsort(leaves)] = hidden.reshape(-1, 32)
        masked = (aux.reshape(-1, STREAM_BYTES), alpha_plain, delta_wit)
        pub, a = self.rec(pk, salt.tobytes(), ch, path[:count][::-1], commitments, masked,
                          free.reshape(-1, 16))
        return self.last_hash(self.inp(pk, self.stored(pub), a), mu) == ch.row
