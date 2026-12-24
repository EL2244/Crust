"""Honest groups, cheating signers, and the simulator of the security proof.

Where a test removes a check, it is a control: the same attack must then succeed.
"""

import itertools
from types import SimpleNamespace
from unittest import mock

import aggregate
import estimates
from aggregate import (FAST, FIRST_TEST, LOW_BITS, SHORT, SLOTS, Z0, Z1, Equations, Signer,
                       coordinate, verify)
from common import (Refused, add_vectors, chunks, decode, divide, dot, encode, evaluate, multiply,
                    power, xor)
from faest import Faest
from subfield import pack, unpack
from tests import TestCase, flip, wide

# Without proofs of work, every rejection comes from the proof itself.
NO_WORK = FAST._replace(last_work=0)


class Liar(Signer):
    """Follows the protocol with a wrong key."""

    def check_relation(self):
        pass


class CorrectingLiar(Liar):
    """Also changes its folded value so that round 8 passes. Only round 7 can catch this."""

    def first_fold(self, challenge):
        self.accomplice_pair = [0, 0]
        message = super().first_fold(challenge)
        self.error = dot(sum(self.a, []), sum(self.b[::-1], []))
        return message

    def folded_pair(self, challenge):
        a, b = super().folded_pair(challenge)
        for r in self.fold_points:
            self.error = multiply(self.error, power(r, aggregate.FOLD - 1))
        # An accomplice that has already answered changes its own value by the same amount.
        change = divide(self.error, b ^ self.accomplice_pair[1])
        self.accomplice_pair[0] ^= change
        return [a ^ change, b]


class Simulator:
    """A signer without a key. It programs entry_hash at the t opened points and nothing else."""

    def __init__(self, entries, position, random):
        self.entries, self.position, self.random = entries, position, random
        self.challenges, self.messages, self.columns, self.programmed = [], [], {}, {}
        rounds = self.rounds()
        self.answer = lambda request=None: rounds.send(request)

    def equations(self):
        challenges = self.challenges + [b""] * (7 - len(self.challenges))
        keys = {self.position: self.entries[self.position][0]}
        return Equations(NO_WORK, keys, challenges, self.messages)

    def rounds(self):
        salt = self.random(16)
        uploads = [self.random(aggregate.UPLOAD_PER_POINT) for _ in range(NO_WORK.points)]
        self.messages = [decode(self.random(16 * n)) for n in NO_WORK.message_lengths(1)]
        request = yield salt, uploads
        for number, message in enumerate(self.messages, 2):
            self.challenges.append(request)
            if number == 7:
                error = self.equations().low_bit_error
                for j in range(128):
                    message[j // 8] ^= pack((error >> j & 1) << 16 * (j % 8))
            request = yield message
        session, equations = aggregate.session_id(NO_WORK, self.entries), self.equations()
        for e in request:
            own, *sent = decode(self.random(16 * (1 + Z1)))
            masks = equations.mask_entries(e, [own, *sent])
            self.columns[e] = [own, *masks]
            self.programmed[session, self.position, salt, e, encode([own])] = xor(
                uploads[e], bytes(32) + encode(masks))
        yield [column[0] for column in self.columns.values()]


def fit(row, start, points, values):
    """Changes the coefficients from start on, so that the row takes these values."""
    basis = [0] * start + [1]
    for x, y in zip(points, values):
        factor = divide(y ^ evaluate(row, x), evaluate(basis, x))
        row[:len(basis)] = [old ^ multiply(factor, b) for old, b in zip(row, basis)]
        basis = add_vectors([0] + basis, [multiply(x, b) for b in basis] + [0])


def explains(key, view):
    """Whether an honest signer with this key has coins that give the simulator's messages
    and opened columns. The coins are solved for in the order of the proof."""
    public_key, message = view.entries[view.position]
    rows = aggregate.draw_rows(NO_WORK, aggregate.witness(key, public_key), view.random)
    points, values = [aggregate.point(e) for e in view.columns], list(zip(*view.columns.values()))

    def gaps():
        signer = Liar(NO_WORK, view.entries, view.position, key, public_key, {message})
        signer.rows, signer.rounds = rows, signer.rounds[1:]
        return {number: add_vectors(signer.answer(challenge), sent)
                for number, challenge, sent in zip(range(2, 9), view.challenges, view.messages)}

    top = power(aggregate.fold_point(view.challenges[4]), aggregate.FOLD)
    rows[0][10:12] = add_vectors(rows[0][10:12], [divide(gap, top) for gap in gaps()[6]])
    gap = gaps()
    legal = not any(unpack(x) & LOW_BITS for x in gap[7])
    for i, x in enumerate(gap[7] + gap[3] + gap[4] + gap[5]):
        rows[1 + i // SLOTS][i % SLOTS] ^= x
    for i in range(Z1):
        fit(rows[i], SLOTS, points, values[i])
    rows[Z1][1 - SLOTS:] = add_vectors(rows[Z1][1 - SLOTS:], gaps()[8][1 - SLOTS:])
    fit(rows[Z1], 1, points, values[Z1])
    gap = gaps()[8]
    rows[Z0] = add_vectors(rows[Z0], gap[:SLOTS - 1] + [0] + gap[SLOTS - 1:1 - SLOTS])
    for i, gap in enumerate(chunks(gaps()[2], NO_WORK.row_length), FIRST_TEST):
        rows[i] = add_vectors(rows[i], gap)
    return (legal and rows[Z0][SLOTS - 1] == rows[Z1][0] and not any(sum(gaps().values(), []))
            and values == [tuple(evaluate(row, x) for x in points) for row in rows])


class AggregateTest(TestCase):
    def setUp(self):
        super().setUp()
        self.make_group(2)

    def make_group(self, count):
        self.keys, public_keys = zip(*(Faest().generate_keys(self.random) for _ in range(count)))
        self.entries = [(public_key, b"input %d" % p) for p, public_key in enumerate(public_keys)]

    def honest(self, parameters=NO_WORK):
        return [Signer(parameters, self.entries, p, key, public_key, {message}, self.random)
                for p, (key, (public_key, message)) in enumerate(zip(self.keys, self.entries))]

    def liar(self, position, key, kind=Liar):
        public_key, message = self.entries[position]
        return kind(NO_WORK, self.entries, position, key, public_key, {message}, self.random)

    def accepted(self, signers):
        return verify(NO_WORK, self.entries, coordinate(NO_WORK, self.entries, signers))

    def test_real_parameters(self):
        for parameters, count, mean in ((FAST, 1, 8895), (FAST, 3, 9599), (SHORT, 16, 11338)):
            self.make_group(count)
            signature = coordinate(parameters, self.entries, self.honest(parameters))
            self.assertTrue(verify(parameters, self.entries, signature))
            nodes = range(estimates.most_merkle_nodes(parameters) + 1)
            self.assertIn(len(signature),
                          [estimates.aggregate_bytes(parameters, count, n) for n in nodes])
            self.assertAlmostEqual(len(signature), mean, delta=500)
        scheme, public_key = Faest("EM-128s", "v3"), self.entries[0][0]
        signature = scheme.sign(self.keys[0], public_key, b"alone", self.random(16))
        self.assert_verdict(True, scheme, public_key, b"alone", signature)

    def test_altered_signatures_and_lists(self):
        first, second = self.entries
        signature = coordinate(NO_WORK, self.entries, self.honest())
        self.assertTrue(verify(NO_WORK, self.entries, signature))
        flips = [flip(signature, i) for i in (32, 64, 68, *range(0, len(signature), 241))]
        for bad in (b"", signature[:-1], signature + b"\0", *flips):
            self.assertFalse(verify(NO_WORK, self.entries, bad))
        for bad in ([], [first], [second, first], [first, (second[0], b"another")],
                    [first, (second[0] + b"i", second[1][1:])]):
            self.assertFalse(verify(NO_WORK, bad, signature))

    def test_the_signer_checks_its_list(self):
        public_key, message = own = self.entries[0]
        for reason, entries in (("not our entry", [(flip(public_key, 20), message)]),
                                ("malformed", [own, (bytes(76), message)]),
                                ("malformed", [own, (bytes(32), wide(bytes(64)))]),
                                ("not approved", [own, (public_key, b"another")])):
            with self.assertRaisesRegex(Refused, reason):
                Signer(NO_WORK, entries, 0, self.keys[0], public_key, {message})
        for position in (-2, 2):
            with self.assertRaisesRegex(Refused, "not our entry"):
                Signer(NO_WORK, self.entries, position, self.keys[0], public_key, {message})
        with self.assertRaisesRegex(Refused, "not our key"):
            Signer(NO_WORK, self.entries, 0, self.keys[1], public_key, {message})

    def test_what_the_hashes_cover(self):
        (first, _), (second, _) = self.entries
        self.assert_distinct([aggregate.session_id(FAST, [(first, b""), (second, second)]),
                              aggregate.session_id(FAST, [(first, second), (second, b"")]),
                              aggregate.session_id(SHORT, [(first, second), (second, b"")])])
        self.assert_distinct(aggregate.entry_hash(b"", p, b"", 0, b"") for p in range(2))
        self.assert_distinct(sum(aggregate.degree_weights(b"", range(2)), []))
        self.assert_distinct(aggregate.form_weights(b"a") + aggregate.form_weights(b"b"))

    def test_both_proofs_of_work(self):
        self.make_group(1)
        parameters, real = FAST._replace(first_work=14), aggregate.do_work
        for skipped in (14, 15, None):
            with mock.patch.object(aggregate, "do_work",
                                   lambda c, bits: real(c, 0 if bits == skipped else bits)):
                signature = coordinate(parameters, self.entries, self.honest(parameters))
            self.assertEqual(verify(parameters, self.entries, signature), skipped is None)

    def test_the_unopened_columns_stay_hidden(self):
        """What the proof needs beyond the simulator's test: covers, a spare coefficient, and
        no evaluation at zero."""
        signer = self.honest()[0]
        salt, uploads = signer.answer()
        own, *masks = (evaluate(row, aggregate.point(0)) for row in signer.rows)
        hashed = aggregate.entry_hash(signer.session, 0, salt, 0, encode([own]))
        self.assertEqual(uploads[0], xor(hashed, bytes(32) + encode(masks)))
        self.assertNotIn(encode(masks[:1]), uploads[0])
        self.assertEqual(len(signer.rows[0]), SLOTS + NO_WORK.opened + 1)
        self.assert_distinct([0, *map(aggregate.point, range(SHORT.points))])

    @mock.patch.object(aggregate, "fold_point", lambda challenge: 0)
    def test_the_signer_refuses_to_fold_at_zero(self):
        self.assertRaisesRegex(Refused, "zero challenge", self.accepted, self.honest())

    def test_the_signer_opens_t_points_once(self):
        allowed = list(range(NO_WORK.opened))
        for request in (allowed, allowed + [99], allowed[1:] + [-1]):
            signer = self.honest()[0]
            for _ in range(8):
                signer.answer(self.random(32))
            if request == allowed:
                signer.answer(request)
            else:
                self.assertRaisesRegex(Refused, "points", signer.answer, request)
            self.assertRaisesRegex(Refused, "session used", signer.answer, allowed)

    def test_a_wrong_key_in_each_position(self):
        for position in range(2):
            signers = self.honest()
            signers[position] = self.liar(position, self.random(16))
            self.assertFalse(self.accepted(signers))

    def test_a_corrected_fold(self):
        def attack():
            return self.accepted([self.liar(0, bytes(16), CorrectingLiar), self.honest()[1]])

        def without_round_seven(*arguments):
            equations = Equations(*arguments)
            equations.low_bit_error = 0
            return equations

        self.assertFalse(attack())
        with mock.patch.object(aggregate, "Equations", without_round_seven):
            self.assertTrue(attack())

    def test_a_correction_shared_with_an_accomplice(self):
        def attack():
            accomplice, liar = self.honest()[0], self.liar(1, bytes(16), CorrectingLiar)

            def answer(request=None):
                liar.accomplice_pair = accomplice.answer(request)
                return liar.accomplice_pair

            return self.accepted([SimpleNamespace(answer=answer), liar])

        weights = aggregate.pair_weights
        self.assertFalse(attack())
        with mock.patch.object(aggregate, "pair_weights", lambda c, position: weights(c, 0)):
            self.assertTrue(attack())

    def test_a_victim_listed_twice(self):
        def attack():
            return self.accepted([self.liar(0, bytes(16)), self.liar(1, bytes(16))])

        self.entries[1], weights = self.entries[0], aggregate.sbox_weights
        self.assertFalse(attack())
        with mock.patch.object(aggregate, "sbox_weights", lambda c, position: weights(c, 0)):
            self.assertTrue(attack())

    def test_challenges_relayed_from_another_list(self):
        """Only the session identifier in round 1 ties a signer's answers to its message."""
        def attack():
            self.make_group(1)
            signers = self.honest()
            self.entries = [(self.entries[0][0], b"never approved")]
            return self.accepted(signers)

        real = aggregate.entry_hash
        self.assertFalse(attack())
        with mock.patch.object(aggregate, "entry_hash", lambda session, *rest: real(b"", *rest)):
            self.assertTrue(attack())

    def test_a_round_taken_from_a_concurrent_session(self):
        self.make_group(1)
        for spliced in range(1, 11):  # there is no round 10, so the last run is honest
            sessions, rounds = self.honest() + self.honest(), itertools.count(1)

            def answer(request=None):
                return [signer.answer(request) for signer in sessions][next(rounds) == spliced]

            self.assertEqual(self.accepted([SimpleNamespace(answer=answer)]), spliced == 10)

    def test_the_simulator(self):
        real = aggregate.entry_hash
        for position in range(2):
            signers = self.honest()
            signers[position] = view = Simulator(self.entries, position, self.random)
            with mock.patch.object(aggregate, "entry_hash",
                                   lambda *query: view.programmed.get(query) or real(*query)):
                self.assertTrue(self.accepted(signers))
            self.assertTrue(explains(self.keys[position], view))
            self.assertFalse(explains(self.keys[1 - position], view))
