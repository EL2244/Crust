"""Keys that commit to a script."""

import itertools
from unittest import mock

import taproot
from common import tagged_hash, to_bytes
from faest import Faest
from tests import TestCase, flip, wide

SCRIPT = b"a script"


class TaprootTest(TestCase):
    def test_both_paths(self):
        for scheme in (Faest("EM-128f", "v3"), Faest("EM-128f", "prime"), Faest("128s", "v3")):
            key, public_key, opening = taproot.generate_keys(scheme, SCRIPT, self.random)
            self.assertTrue(taproot.check(public_key, SCRIPT, opening))
            self.assertEqual(len(opening), 36)
            signature = scheme.sign(key, public_key, b"spend", self.random(16))
            self.assert_verdict(True, scheme, public_key, b"spend", signature)

    def test_false_openings(self):
        scheme = Faest()
        _, public_key, opening = taproot.generate_keys(scheme, SCRIPT, self.random)
        self.assertFalse(taproot.check(public_key, b"another script", opening))
        for bad in (b"", opening[:-1], opening + b"\0", flip(opening, 0), flip(opening, 32)):
            self.assertFalse(taproot.check(public_key, SCRIPT, bad))
        self.assertFalse(taproot.check(public_key, wide(SCRIPT), opening))
        self.assertFalse(taproot.check(public_key[:18], SCRIPT, opening))
        for index in range(18):
            self.assertFalse(taproot.check(flip(public_key, index), SCRIPT, opening))
        same_x = scheme.public_key(scheme.random_key(self.random), public_key[:16])
        self.assertFalse(taproot.check(same_x, SCRIPT, opening))

    def test_the_nonce_is_bounded(self):
        salt = self.random(32)
        nonces = (to_bytes(n, 4) for n in itertools.count(taproot.NONCE_LIMIT))
        nonce = next(nonce for nonce in nonces if taproot.required_prefix(salt, nonce, SCRIPT))
        public_key = taproot.required_prefix(salt, nonce, SCRIPT) + bytes(14)
        self.assertFalse(taproot.check(public_key, SCRIPT, salt + nonce))
        with mock.patch.object(taproot, "NONCE_LIMIT", 2**32):
            self.assertTrue(taproot.check(public_key, SCRIPT, salt + nonce))

    def test_the_hash_must_start_with_zeros(self):
        salt, nonce = self.random(32), bytes(4)
        digest = tagged_hash(20, b"key commitment", salt, nonce, SCRIPT)
        self.assertFalse(taproot.check(digest[2:] + bytes(14), SCRIPT, salt + nonce))
        with mock.patch.object(taproot, "ZEROS", digest[:2]):
            self.assertTrue(taproot.check(digest[2:] + bytes(14), SCRIPT, salt + nonce))

    def test_the_constants_are_those_of_the_paper(self):
        self.assertEqual((taproot.ZEROS, taproot.PREFIX_BYTES, taproot.SALT_BYTES,
                          taproot.NONCE_LIMIT, taproot.KEYS_PER_SALT),
                         (bytes(2), 2, 32, 2**22, 2**16))

    def test_each_candidate_key_is_drawn_afresh(self):
        draws = []

        def random(length):
            draws.append(self.random(length))
            return draws[-1]

        self.assertEqual(taproot.generate_keys(Faest(), SCRIPT, random)[0], draws[-1])

    def test_a_failed_search_gets_a_new_salt(self):
        for name in ("find_nonce", "find_key"):
            fail_once = itertools.chain([None], itertools.repeat(mock.DEFAULT))
            with mock.patch.object(taproot, name, wraps=getattr(taproot, name),
                                   side_effect=fail_once) as search:
                _, public_key, opening = taproot.generate_keys(Faest(), SCRIPT, self.random)
            self.assertTrue(taproot.check(public_key, SCRIPT, opening))
            self.assert_distinct(call.args for call in search.call_args_list)
