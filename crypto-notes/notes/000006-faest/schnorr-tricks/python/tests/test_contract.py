"""Signatures that commit to a document."""

from unittest import mock

import contract
from common import Refused
from faest import Faest
from tests import TestCase, first_commit, flip, wide

MESSAGE, DATA = b"message", b"document"


class ContractTest(TestCase):
    def test_commit_and_open(self):
        for scheme in (Faest("EM-128f", "v3"), Faest("EM-128f", "prime"), Faest("128f", "v3"),
                       Faest("128f", "prime")):
            key, public_key = scheme.generate_keys(self.random)
            signature, salt = contract.sign(scheme, key, public_key, MESSAGE, DATA, self.random(16))
            self.assert_verdict(True, scheme, public_key, MESSAGE, signature)
            self.assertTrue(contract.check(scheme, public_key, MESSAGE, signature, DATA, salt))
            plain = scheme.sign(key, public_key, MESSAGE, self.random(16))
            for bad in ((signature, b"another document", salt), (signature, DATA, flip(salt, 0)),
                        (flip(signature, 0), DATA, salt), (plain, DATA, salt), (b"", DATA, salt),
                        (signature, wide(DATA), salt), (signature, DATA, wide(8 * salt))):
                self.assertFalse(contract.check(scheme, public_key, MESSAGE, *bad))

    def test_every_challenge_has_a_tag(self):
        scheme, seen = Faest(), set()
        self.assertEqual(scheme.groups[0][-2:], [4605, 4606])
        for _ in range(40_000):
            if challenge := scheme.challenge(self.random(15) + bytes(1)):
                seen.add(contract.tag_node(scheme, challenge))
        self.assertEqual(len(contract.candidates(scheme)), 13)
        self.assertLessEqual({4605, 4606}, seen)

    def test_a_dead_generator_never_repeats_a_tree(self):
        v3, prime = Faest("EM-128f", "v3"), Faest("EM-128f", "prime")
        (key, public_key), values, guesses = v3.generate_keys(self.random), [], set()
        for scheme, data in ((v3, DATA), (v3, b"another document"), (prime, DATA)):
            with mock.patch.object(scheme, "commit", wraps=scheme.commit) as commit:
                contract.sign(scheme, key, public_key, MESSAGE, data, bytes(16))
            values += [value for call in commit.mock_calls for value in call.args[2:4]]
            guesses.update(*(call.args[4] for call in commit.mock_calls))
        self.assert_distinct(values)  # every attempt's root and iv_pre
        self.assertGreater(len(guesses), 1)

    def test_what_the_hashes_cover(self):
        def root(name="EM-128f", key=bytes(16), message=MESSAGE, rho=bytes(16)):
            scheme = Faest(name)
            with mock.patch.object(scheme, "is_key"):
                return first_commit(
                    scheme, lambda: contract.sign(scheme, key, bytes(32), message, DATA, rho))[2]

        self.assert_distinct([root(), root("128f"), root(key=self.random(16)),
                              root(message=b"another"), root(rho=self.random(16))])
        self.assert_distinct(contract.commitment(self.random(32), bytes(32), DATA) for _ in "ab")

    def test_half_of_the_tag_is_not_enough(self):
        scheme, salt = Faest(), self.random(32)
        key, public_key = scheme.generate_keys(self.random)
        mu = scheme.digest(public_key, MESSAGE)
        iv_pre = contract.commitment(mu, salt, DATA)[:16]
        state = scheme.commit(public_key, mu, self.random(16), iv_pre)
        signature = scheme.finish(scheme.prove(state, key), mu)
        self.assertTrue(scheme.verify(public_key, MESSAGE, signature))
        self.assertFalse(contract.check(scheme, public_key, MESSAGE, signature, DATA, salt))

    def test_a_fault_releases_nothing(self):
        scheme = Faest()
        key, public_key = scheme.generate_keys(self.random)

        def stuck_iv(public_key, mu, root, iv_pre, planted):
            return Faest.commit(scheme, public_key, mu, root, bytes(16), planted)

        with mock.patch.object(scheme, "commit", stuck_iv):
            with self.assertRaisesRegex(Refused, "self-check"):
                contract.sign(scheme, key, public_key, MESSAGE, DATA, self.random(16))

    def test_the_s_sets_are_refused(self):
        scheme = Faest("EM-128s")
        with self.assertRaisesRegex(Refused, "only the f sets"):
            contract.sign(scheme, *scheme.generate_keys(self.random), MESSAGE, DATA)
