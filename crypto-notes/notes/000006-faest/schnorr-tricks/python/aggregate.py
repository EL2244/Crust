"""An interactive aggregate signature under ordinary FAEST-EM-128 keys.

Each signer's witness is one row of a Reed-Solomon matrix, and almost every message of
the proof is a sum over the signers. A coordinator, who holds no secret and whom nobody
trusts, adds the messages and computes the challenges.

What is signed is a list of entries (public key, message). A key can appear twice, so a
policy that counts signers must count distinct keys.

A row is a polynomial over K whose 12 low coefficients are its slots. A signer has
    row 0       its own row: the witness in ten slots, and two random slots
    rows 1-5    pads: 16 slots for round 7, then 38 for rounds 3 to 5
    rows 6, 7   Z1 and Z0, where Z = Z0 + X^11 Z1 has no X^11 term and masks round 8
    rows 8-10   masks for the degree test of round 2
Only the sums of rows 1 to 10 over all signers are ever checked.
"""

import functools
import hashlib
import itertools
import os
from typing import NamedTuple

import aes
import native
from common import (add_vectors, apply_rows, are_bytes, chunks, decode, dot, encode, evaluate,
                    multiply, power, powers, require, to_bytes, to_int, total)
from subfield import BASIS, DUAL, embed, linear_map, pack, symbols, unpack

TAG = b"faest aggregate"
SLOTS = 12
PAD_ROWS, TEST_ROWS, MASK_ROWS = 5, 3, 10
Z1, Z0, FIRST_TEST = 6, 7, 8
FOLD, FOLD_LENGTHS = 7, (12, 12, 14)
SBOXES, WITNESS_BITS = 160, 1280
UPLOAD_PER_POINT = 32 + 16 * MASK_ROWS
LOW_BITS = sum(1 << 16 * a for a in range(8))


class Parameters(NamedTuple):
    log_points: int  # the rows are evaluated at N = 2^log_points points
    opened: int  # t of which are opened
    first_work: int  # bits of proof of work before round 2
    last_work: int  # and before round 9

    @property
    def points(self):
        return 2**self.log_points

    @property
    def row_length(self):
        return SLOTS + self.opened + 1

    def message_lengths(self, signers):
        """The number of field elements in each of the messages of rounds 2 to 8."""
        k = self.row_length
        return [TEST_ROWS * k, *FOLD_LENGTHS, 2 * signers, 16, k + SLOTS - 2]


FAST = Parameters(11, 19, 0, 15)
SHORT = Parameters(14, 12, 20, 19)


def point(e):
    return embed(e + 1)


# Hashes, and the weights that each challenge stands for

def xof(domain, data, length):
    return hashlib.shake_128(data + bytes([0x80 + domain])).digest(length)


def expand(domain, challenge, count, position=None):
    suffix = b"" if position is None else to_bytes(position, 4)
    return decode(xof(domain, challenge + suffix, 16 * count))


def sbox_weights(challenge, position):
    # With the same weights for all signers, a false witness listed twice would cancel.
    return expand(2, challenge, 2 * SBOXES, position)


def degree_weights(challenge, positions):
    """For each of the three tests, the weights of these own rows and of rows 1 to 7."""
    own = zip(*(expand(3, challenge, TEST_ROWS, position) for position in positions))
    masks = chunks(expand(4, challenge, TEST_ROWS * Z0), Z0)
    return [[*first, *second] for first, second in zip(own, masks)]


def fold_point(challenge):
    return expand(5, challenge, 1)[0]


def pair_weights(challenge, position):
    # With the same weights for all signers, the errors in two false pairs could cancel.
    return expand(6, challenge, 2, position)


def form_weights(challenge):
    # All 129 must be random, because the conditions on the masks are never checked.
    return expand(7, challenge, 129)


def well_formed(entries):
    return len(entries) > 0 and all(are_bytes(public_key, message) and len(public_key) == 32
                                    for public_key, message in entries)


def session_id(parameters, entries):
    require(well_formed(entries), "malformed list")
    listed = b"".join(key + to_bytes(len(message), 8) + message for key, message in entries)
    return xof(0, TAG + bytes(parameters) + to_bytes(len(entries), 4) + listed, 32)


def entry_hash(session, position, salt, e, own_entry):
    """A commitment to an entry of an own row, then a cover for the mask entries beside it."""
    data = session + to_bytes(position, 4) + salt + to_bytes(e, 2) + own_entry
    return xof(1, data, UPLOAD_PER_POINT)


def next_challenge(challenge, index, message):
    return xof(8, challenge + bytes([index]) + message, 32)


def check_work(challenge, counter, bits):
    output = xof(9, challenge + counter, 36)
    return None if to_int(output[32:]) % 2**bits else output[:32]


def do_work(challenge, bits):
    counters = (to_bytes(n, 4) for n in range(2**32))
    return next((c, result) for c in counters if (result := check_work(challenge, c, bits)))


def opened_points(parameters, challenge):
    chosen = set()
    for i in itertools.count():
        chosen.add(to_int(xof(10, challenge + to_bytes(i, 4), 2)) % parameters.points)
        if len(chosen) == parameters.opened:
            return sorted(chosen)


def merkle_leaf(e, uploads, masks=0):
    """Hashes every signer's commitment at e with the sum of the covered mask entries."""
    covered = to_bytes(masks ^ total(to_int(upload[32:]) for upload in uploads), 16 * MASK_ROWS)
    return xof(11, to_bytes(e, 2) + b"".join(upload[:32] for upload in uploads) + covered, 32)


def merkle_fill(tree, nodes):
    for node in sorted(nodes, reverse=True):
        tree[node] = xof(12, tree[2 * node] + tree[2 * node + 1], 32)


def merkle_paths(parameters, opened):
    """The nodes that the proof contains, and those that the verifier derives. The root is 1."""
    paths = {(parameters.points + e) >> d for e in opened for d in range(parameters.log_points)}
    return sorted({node ^ 1 for node in paths} - paths), {node >> 1 for node in paths}


# The relation

def witness(key, public_key):
    return key + b"".join(aes.sbox_outputs(public_key[:16], key))


def sbox_forms(public_key):
    """The input x of each S-box, then each inverse y, as eight affine forms in the witness.

    A form is a bit mask, and its bit WITNESS_BITS is the constant term.
    """
    def add_bytes(state, data):
        return [[form ^ (byte >> b & 1) << WITNESS_BITS for b, form in enumerate(forms)]
                for forms, byte in zip(state, data, strict=True)]

    def double(x):
        return [x[7], x[0] ^ x[7], x[1], x[2] ^ x[7], x[3] ^ x[7], x[4], x[5], x[6]]

    keys = aes.round_keys(public_key[:16])
    state, *outputs = chunks(chunks([1 << i for i in range(WITNESS_BITS)], 8), 16)
    outputs.append(aes.unshift_rows(add_bytes(add_bytes(state, public_key[16:]), keys[10])))
    inputs, inverses = [], []
    for round_key, output in zip(keys, outputs):
        inputs += add_bytes(state, round_key)
        inverses += add_bytes([[x[j - 1] ^ x[j - 3] ^ x[j - 6] for j in range(8)] for x in output],
                              [5] * 16)
        state = [add_vectors(double(a[r]), double(a[r - 3]), a[r - 3], a[r - 2], a[r - 1])
                 for a in chunks(aes.shift_rows(output), 4) for r in range(4)]
    return inputs + inverses


def sbox_values(witness_bytes, public_key):
    bits = to_int(witness_bytes) | 1 << WITNESS_BITS
    return [aes.embed_byte(apply_rows(forms, bits)) for forms in sbox_forms(public_key)]


def swap_halves(values):
    return values[SBOXES:2 * SBOXES] + values[:SBOXES]


# The linear claims that are left after folding

def folded_form(public_key, weights, fold_points, pair):
    """pair[0] * a + pair[1] * b, for a signer's folded values, as an affine form: one
    coefficient in K for each bit of the slots of its own row, and a constant."""
    left, right = [pair[0]], [pair[1]]
    for r in fold_points:
        left = [multiply(x, y) for x in left for y in powers(r, FOLD)]
        right = [multiply(x, y) for x in right for y in powers(r, FOLD)[::-1]]
    coefficients = [0] * WITNESS_BITS + [dot(left[:2 * SBOXES], swap_halves(weights))]
    squared = map(multiply, left, weights)
    for forms, of_square, of_value in zip(sbox_forms(public_key), squared, swap_halves(right)):
        for form, element in zip(forms, aes.BYTE_BASIS):
            value = multiply(multiply(of_square, element) ^ of_value, element)
            while form:
                top = form.bit_length() - 1
                coefficients[top] ^= value
                form ^= 1 << top
    blinding = [multiply(weight, power(fold_points[-1], FOLD)) for weight in pair]
    constant = coefficients.pop()
    return coefficients + [multiply(x, element) for x in blinding for element in BASIS], constant


def own_row_weights(coefficients, weights):
    """For each slot of an own row, the weights in round 8 of its eight symbols."""
    weigh = linear_map(weights[:128])
    return chunks([dot(DUAL, map(weigh, bits)) for bits in chunks(coefficients, 16)], 8)


def fold_weights(fold_points):
    """The final claim of the folds, as a linear form in the 38 coefficients that are sent."""
    result = []
    for length, r in zip(FOLD_LENGTHS, fold_points):
        terms = powers(r, length + 1)
        previous = terms.pop(FOLD - 1)
        result = [multiply(x, previous) for x in result] + terms
    return result


def pad_row_weights(fold_points, weights):
    """As own_row_weights, for each of the five rows of pads."""
    slots = chunks(weights[:128], 8)
    for weight in fold_weights(fold_points):
        slots.append([multiply(multiply(weights[128], weight), 1 << a) for a in range(8)])
    return chunks(slots + [[0] * 8] * (SLOTS * PAD_ROWS - len(slots)), SLOTS)


def weigh_symbols(row_weights, element):
    """A polynomial of degree 11, whose coefficient 11 - i applies the weights of slot i."""
    embedded = [embed(symbol) for symbol in symbols(element)]
    return [dot(weights, embedded) for weights in reversed(row_weights)]


class Signer:
    """One session of one signer. Its state must never be copied or rolled back.

    The public key is the one stored with the secret key, and approved is the set of
    messages that the signer will sign. The entries and position come from the coordinator.
    The rows come straight from random, so a weak or repeating generator reveals the key.
    """

    def __init__(self, parameters, entries, position, key, public_key, approved, random=os.urandom):
        self.session = session_id(parameters, entries)
        require(0 <= position < len(entries) and entries[position][0] == public_key,
                "not our entry")
        require({message for listed, message in entries if listed == public_key} <= set(approved),
                "not approved")
        self.parameters, self.position, self.public_key = parameters, position, public_key
        witness_bytes = witness(key, public_key)
        self.values = sbox_values(witness_bytes, public_key)
        self.check_relation()
        self.rows, self.salt = draw_rows(parameters, witness_bytes, random), random(16)
        self.rounds = [self.upload, self.degree_test, self.first_fold, self.next_fold,
                      self.next_fold, self.folded_pair, self.masked_forms, self.product, self.open]

    def check_relation(self):
        """Only the proof of a true statement hides its witness."""
        require(all(multiply(multiply(x, x), y) == x
                    for x, y in zip(self.values, swap_halves(self.values))), "not our key")

    def answer(self, request=None):
        """Answers the next of the nine requests. A failure ends the session."""
        rounds, self.rounds = self.rounds, []
        require(rounds, "session used")
        reply = rounds[0](request)
        self.rounds = rounds[1:]
        return reply

    def upload(self, _):
        """Round 1: the salt, and for each point a commitment and the covered mask entries."""
        points = _encoded_points(self.parameters.points)
        values = native.evaluate_rows(encode(sum(self.rows, [])), len(self.rows), points)
        uploads = []
        for e, column in enumerate(chunks(values, 16 * len(self.rows))):
            hashed = entry_hash(self.session, self.position, self.salt, e, column[:16])
            uploads.append(to_bytes(to_int(hashed) ^ to_int(column[16:]) << 256, len(hashed)))
        return self.salt, uploads

    def degree_test(self, challenge):
        """Round 2: three random combinations of rows 0 to 7, each masked."""
        return [dot(weights, column[:FIRST_TEST]) ^ column[FIRST_TEST + j]
                for j, weights in enumerate(degree_weights(challenge, [self.position]))
                for column in zip(*self.rows)]

    def first_fold(self, challenge):
        """Round 3. Here <a, b> is a random sum of terms x^2 y + x and x y^2 + y."""
        self.weights, self.fold_points = sbox_weights(challenge, self.position), []
        padding = [0] * (FOLD**3 - 2 * SBOXES)
        self.a = [multiply(c, multiply(x, x)) ^ other for c, other, x
                  in zip(self.weights, swap_halves(self.weights), self.values)] + padding
        self.b = swap_halves(self.values) + padding
        self.pads = iter(self._pad_slots()[16:])
        return self._fold_message()

    def next_fold(self, challenge):
        """Rounds 4 and 5."""
        self._fold_at(challenge)
        return self._fold_message()

    def folded_pair(self, challenge):
        """Round 6: the two folded values, which are not summed."""
        self._fold_at(challenge)
        return self.a + self.b

    def masked_forms(self, challenge):
        """Round 7: 128 masked symbols, whose low bits show that the pair is right."""
        pair = pair_weights(challenge, self.position)
        self.coefficients, _ = folded_form(self.public_key, self.weights, self.fold_points, pair)
        # For each bit of the slots, a multiple of its symbol whose low bit is that bit.
        carriers = [unpack(multiply(dual, embed(symbol)))
                    for slot in self.rows[0][:SLOTS] for symbol in symbols(slot) for dual in DUAL]
        forms = [total(carrier for carrier, c in zip(carriers, self.coefficients) if c >> j & 1)
                 for j in range(128)]
        return add_vectors(map(pack, decode(encode(forms, 2))), self._pad_slots()[:16])

    def product(self, challenge):
        """Round 8: the polynomial Q without its X^11 term, which the verifier computes."""
        weights = form_weights(challenge)
        tests = [own_row_weights(self.coefficients, weights)]
        tests += pad_row_weights(self.fold_points, weights)
        zeros = [0] * (SLOTS - 1)
        q = add_vectors(self.rows[Z0] + zeros, zeros + self.rows[Z1])
        for row_weights, row in zip(tests, self.rows):
            for j, element in enumerate(row):
                q[j:j + SLOTS] = add_vectors(q[j:j + SLOTS], weigh_symbols(row_weights, element))
        return q[:SLOTS - 1] + q[SLOTS:]

    def open(self, opened):
        """Round 9: the own row at t points. Opening more can reveal the witness."""
        require(len(opened) == self.parameters.opened
                and all(e in range(self.parameters.points) for e in opened), "points")
        return [evaluate(self.rows[0], point(e)) for e in opened]

    def _pad_slots(self):
        return [slot for row in self.rows[1:Z1] for slot in row[:SLOTS]]

    def _fold_message(self):
        """The padded coefficients of <sum a_i X^i, sum b_i X^(6-i)>, but for that of X^6."""
        size = len(self.a) // FOLD
        self.a, self.b = chunks(self.a, size), chunks(self.b, size)[::-1]
        if size == 1:  # the two random slots hide the folded values
            self.a.append([self.rows[0][10]])
            self.b.append([self.rows[0][11]])
        product = [0] * (2 * len(self.a) - 1)
        for (i, a), (j, b) in itertools.product(enumerate(self.a), enumerate(self.b)):
            product[i + j] ^= dot(a, b)
        del product[FOLD - 1]
        return [coefficient ^ next(self.pads) for coefficient in product]

    def _fold_at(self, challenge):
        r = fold_point(challenge)
        require(r != 0, "zero challenge")
        self.fold_points.append(r)
        self.a = [evaluate(entries, r) for entries in zip(*self.a)]
        self.b = [evaluate(entries, r) for entries in zip(*self.b)]


def draw_rows(parameters, witness_bytes, random=os.urandom):
    def fill(start=()):
        return [*start, *decode(random(16 * (parameters.row_length - len(start))))]

    slots = [pack(bits & ~LOW_BITS) for bits in decode(random(16 * 16))]
    slots += decode(random(16 * (SLOTS * PAD_ROWS - 16)))
    rows = [fill([pack(bits) for bits in decode(witness_bytes)])]
    rows += [fill(part) for part in chunks(slots, SLOTS)] + [fill() for _ in range(2 + TEST_ROWS)]
    rows[Z0][SLOTS - 1] = rows[Z1][0]
    return rows


@functools.cache
def _encoded_points(count):
    return encode(map(point, range(count)))


def coordinate(parameters, entries, signers):
    """Runs the nine rounds with one signer for each entry, and returns the signature."""
    session = session_id(parameters, entries)
    salts, uploads = zip(*(signer.answer() for signer in signers))
    columns = list(zip(*uploads, strict=True))
    tree = {parameters.points + e: merkle_leaf(e, column) for e, column in enumerate(columns)}
    merkle_fill(tree, range(1, parameters.points))
    signature = b"".join(salts) + tree[1]
    counter, challenge = do_work(next_challenge(session, 0, signature), parameters.first_work)
    signature += counter

    for number in range(2, 9):
        replies = [signer.answer(challenge) for signer in signers]
        message = encode(sum(replies, []) if number == 6 else add_vectors(*replies))
        signature += message
        challenge = next_challenge(challenge, number - 1, message)

    counter, challenge = do_work(challenge, parameters.last_work)
    signature += counter
    opened = opened_points(parameters, challenge)
    for e, own in zip(opened, zip(*(signer.answer(opened) for signer in signers))):
        hashes = [entry_hash(session, p, salts[p], e, encode([x])) for p, x in enumerate(own)]
        masks = add_vectors(*(decode(data[32:]) for data in (*columns[e], *hashes)))
        signature += encode([*own, *masks[:Z1]])
    return signature + b"".join(tree[node] for node in merkle_paths(parameters, opened)[0])


class Equations:
    """What the challenges and messages of rounds 2 to 8 say about some signers' rows.

    keys maps each of their positions to its public key.
    """

    def __init__(self, parameters, keys, challenges, messages):
        for_degree, for_sboxes, *for_folds, for_pairs, for_forms = challenges
        degree_tests, *folds, pairs, forms, product = messages
        pairs, forms = chunks(pairs, 2), [symbol for x in forms for symbol in symbols(x)]
        fold_points, weights = [fold_point(c) for c in for_folds], form_weights(for_forms)

        self.low_bit_error = sum((symbol & 1) << j for j, symbol in enumerate(forms))
        self.tests = []
        for (position, public_key), values in zip(keys.items(), pairs, strict=True):
            pair = pair_weights(for_pairs, position)
            coefficients, constant = folded_form(
                public_key, sbox_weights(for_sboxes, position), fold_points, pair)
            self.low_bit_error ^= constant ^ dot(pair, values)
            self.tests.append(own_row_weights(coefficients, weights))
        self.tests += pad_row_weights(fold_points, weights)

        pads = dot(fold_weights(fold_points), sum(folds, [])) ^ total(multiply(*x) for x in pairs)
        claim = dot(weights, [*map(embed, forms), pads])
        self.q = product[:SLOTS - 1] + [claim] + product[SLOTS - 1:]
        self.degree_tests = list(zip(chunks(degree_tests, parameters.row_length),
                                     degree_weights(for_degree, keys)))

    def mask_entries(self, e, sent):
        """All ten mask entries at e, from the own entries and those of rows 1 to 6."""
        x = point(e)
        z0 = evaluate(self.q, x) ^ multiply(power(x, SLOTS - 1), sent[-1])
        z0 ^= total(evaluate(weigh_symbols(*pair), x) for pair in zip(self.tests, sent))
        known = sent + [z0]
        return known[-Z0:] + [evaluate(row, x) ^ dot(weights, known)
                              for row, weights in self.degree_tests]


def verify(parameters, entries, signature):
    if not well_formed(entries):
        return False
    count, session, offset = len(entries), session_id(parameters, entries), 0

    def read(length):
        nonlocal offset
        offset += length
        return signature[offset - length:offset]

    salts, root = read(16 * count), read(32)
    challenge = check_work(next_challenge(session, 0, salts + root), read(4), parameters.first_work)
    if challenge is None:
        return False
    challenges, messages = [], []
    for index, length in enumerate(parameters.message_lengths(count), 1):
        message = read(16 * length)
        challenges.append(challenge)
        messages.append(decode(message))
        challenge = next_challenge(challenge, index, message)
    challenge = check_work(challenge, read(4), parameters.last_work)
    if challenge is None:
        return False
    columns = {e: decode(read(16 * (count + Z1))) for e in opened_points(parameters, challenge)}
    given, derived = merkle_paths(parameters, columns)
    tree = {node: read(32) for node in given}
    if offset != len(signature):
        return False

    keys = {position: public_key for position, (public_key, _) in enumerate(entries)}
    equations = Equations(parameters, keys, challenges, messages)
    for e, sent in columns.items():
        hashes = [entry_hash(session, p, salt, e, encode([sent[p]]))
                  for p, salt in enumerate(chunks(salts, 16))]
        masks = to_int(encode(equations.mask_entries(e, sent)))
        tree[parameters.points + e] = merkle_leaf(e, hashes, masks)
    merkle_fill(tree, derived)
    return equations.low_bit_error == 0 and tree[1] == root
