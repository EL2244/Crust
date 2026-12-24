"""Honest voters, and cheating voters whose votes are accepted and who still lose the key."""

import itertools
from unittest import mock

import votes
from common import Refused, apply_rows, combine, multiply, solver, to_bytes, to_int
from faest import MASKS, Faest
from tests import TestCase, first_commit, flip


class ShortChallenges(Faest):
    """A toy with only 2^16 last challenges, so that a voter can find two messages for one."""

    def hash(self, domain, data, length):
        if domain != 11:
            return super().hash(domain, data, length)
        seed = super().hash(domain, data, 2)
        for n in itertools.count():
            digest = super().hash(domain, seed + to_bytes(n, 4), 15) + bytes(1)
            if self.challenge(digest):
                return digest


class VotesTest(TestCase):
    def setUp(self):
        super().setUp()
        self.scheme = Faest("EM-128f", "prime")
        self.key, self.public_key = self.scheme.generate_keys(self.random)
        self.state = votes.commit(self.scheme, self.key, self.public_key, b"slot")

    def test_double_vote_in_every_set(self):
        for name, size in {"EM-128f": 4225, "EM-128s": 3521, "128s": 4121, "128f": 5225}.items():
            scheme, ledger = Faest(name, "prime"), Faest(name, "v3")
            key, public_key = scheme.generate_keys(self.random)
            nonce = votes.make_nonce(scheme, key, public_key, b"slot")
            yes, again, no = (votes.make_vote(scheme, key, public_key, b"slot", message)
                              for message in (b"yes", b"yes", b"no"))
            self.assertEqual((len(yes), yes), (size, again))
            self.assertIsNone(votes.extract(scheme, public_key, nonce, b"yes", yes, b"yes", again))
            found = votes.extract(scheme, public_key, nonce, b"yes", yes, b"no", no)
            self.assertEqual(found, key)
            penalty = ledger.sign(found, public_key, b"slash", self.random(16))
            self.assert_verdict(True, ledger, public_key, b"slash", penalty)

    def test_a_vote_contains_an_ordinary_signature(self):
        vote = votes.make_vote(self.scheme, self.key, self.public_key, b"slot", b"yes")
        state = votes.presign(self.scheme, self.key, self.state)
        string = votes.signed_string(*votes.respond(self.key, state, b"yes"))
        self.assert_verdict(True, self.scheme, self.public_key, string, vote[:-votes.EXTRA_BYTES])

    def test_altered_votes(self):
        nonce = votes.make_nonce(self.scheme, self.key, self.public_key, b"slot")
        vote, other = (votes.make_vote(self.scheme, self.key, self.public_key, slot, b"yes")
                       for slot in (b"slot", b"another slot"))
        self.assertTrue(votes.check(self.scheme, self.public_key, nonce, b"yes", vote))
        self.assertIsNone(votes.check(self.scheme, self.public_key, nonce, b"no", vote))
        votes.presign(self.scheme, self.key, self.state)
        flips = [flip(vote, i) for i in (*range(0, 4170, 200), 4170, 4208, 4209, 4224)]
        for bad in (other, vote[:-1], vote + b"\0", self.cheating_vote(b"yes", z_error=1), *flips):
            self.assertIsNone(votes.check(self.scheme, self.public_key, nonce, b"yes", bad))

    def test_what_the_hashes_cover(self):
        def root(scheme=self.scheme, key=self.key, public_key=self.public_key, slot=b"slot"):
            with mock.patch.object(scheme, "is_key"):
                return first_commit(scheme, lambda: votes.commit(scheme, key, public_key, slot))[2]

        self.assert_distinct([root(), root(Faest("EM-128s", "prime")), root(key=bytes(16)),
                              root(public_key=bytes(32)), root(slot=b"another slot")])
        g = votes.respond(self.key, votes.presign(self.scheme, self.key, self.state), b"yes")[0]
        self.state.nonce = bytes(32)
        self.assertNotEqual(votes.respond(self.key, self.state, b"yes")[0], g)
        self.assert_distinct(tuple(votes.weights(each)) for each in (g, flip(g, 0), flip(g, 31)))

    def test_votes_need_the_variant_that_hashes_the_message_last(self):
        v3 = Faest("EM-128f", "v3")
        self.assertRaises(Refused, votes.make_nonce, v3, self.key, self.public_key, b"slot")
        self.assertRaises(Refused, votes.check, v3, self.public_key, bytes(32), b"yes", b"")

    def cheating_vote(self, message, lucky=lambda challenge: True, z_error=0):
        """Takes the first counter whose challenge does not expose the cheat."""
        g, z, v = votes.respond(self.key, self.state, message)
        mu = self.scheme.digest(self.public_key, votes.signed_string(g, z ^ z_error, v))
        found = next(pair for pair in self.scheme.challenges(self.state, mu) if lucky(pair[1]))
        signature = self.scheme.assemble(self.state, mu, *found)
        return signature + self.state.e + to_bytes(z ^ z_error, 16)

    def assert_loses_key(self, lucky, z_error=0):
        nonce = votes.presign(self.scheme, self.key, self.state).nonce
        yes, no = (self.cheating_vote(message, lucky, z_error) for message in (b"yes", b"no"))
        found = votes.extract(self.scheme, self.public_key, nonce, b"yes", yes, b"no", no)
        self.assertEqual(found, self.key)

    def spoil_gates(self, masks):
        gates = sum(1 << 39 * i for i in range(8))
        for t in masks:
            self.state.c_mult[t] ^= gates
        rows = self.scheme.tables.g
        self.assert_loses_key(lambda c: not apply_rows(rows, to_int(c.digest)) & gates)

    def test_cheat_with_a_junk_correction(self):
        self.state.c[0] = to_int(self.random(80))
        self.assert_loses_key(lambda challenge: challenge.hidden[1] == 0)

    def test_cheat_with_a_leaf_that_cannot_be_opened(self):
        self.state.tree.commitments[0][5] = self.random(32)
        self.assert_loses_key(lambda challenge: challenge.hidden[0] == 5)

    def test_cheat_with_wrong_gates(self):
        self.spoil_gates(range(MASKS))

    def test_cheat_with_wrong_gates_in_the_extra_mask(self):
        self.spoil_gates([MASKS])

    def test_cheat_with_planted_subtrees(self):
        planted = {20: self.random(16), 27: self.random(16)}
        self.state = self.scheme.commit(
            self.public_key, None, self.random(16), self.random(16), planted, masks=MASKS + 1)
        self.assert_loses_key(lambda challenge: planted.keys() <= set(challenge.opened))

    def test_cheat_with_a_decoy_witness_in_one_group(self):
        junk = to_int(self.random(64)) << 128
        self.state.u ^= junk
        self.state.c = [correction ^ junk for correction in self.state.c]
        self.assert_loses_key(lambda challenge: challenge.hidden[0] == 0)

    def test_cheat_with_a_mask_that_is_shifted_for_some_challenges(self):
        """Wrong gates add shift * Delta whenever Delta < 2^116, which lets a false z pass."""
        tables, bits = self.scheme.tables, 116
        shift, residues = multiply(tables.m_tree, 1 << 8), solver(tables.w_crt)[0]
        selected = [apply_rows(tables.g, residues(1 << i)) for i in range(bits)]
        effects = [apply_rows(tables.w_gate, 1 << e)
                   * sum((gates >> e & 1) << 128 * i for i, gates in enumerate(selected))
                   for e in range(len(tables.g))]
        wanted = sum(multiply(shift, 1 << i) << 128 * i for i in range(bits))
        self.state.c_mult[MASKS] ^= solver(effects)[0](wanted)
        self.assert_loses_key(lambda c: combine(tables.w_crt, to_int(c.digest)) < 2**bits, shift)

    def test_two_messages_with_one_challenge(self):
        """The second signature opens nothing new. A true z gives the key; a false one fails."""
        self.scheme = ShortChallenges("EM-128f", "prime")
        nonce = votes.presign(self.scheme, self.key, self.state).nonce
        for lying in (False, True):
            seen = {}
            for n in itertools.count():
                message = to_bytes(n, 4)
                vote = self.cheating_vote(message, z_error=lying * to_int(self.random(16)))
                nodes = self.scheme.parse(vote[:-votes.EXTRA_BYTES]).nodes
                if nodes in seen:
                    break
                seen[nodes] = message, vote
            for pair in (seen[nodes], (message, vote)):
                self.assertEqual(votes.check(self.scheme, self.public_key, nonce, *pair) is None,
                                 lying)
            found = votes.extract(self.scheme, self.public_key, nonce, *seen[nodes], message, vote)
            self.assertEqual(found, None if lying else self.key)
