"""The library signs exactly as Potluck's implementations do."""

import hashlib

from common import Refused
from faest import POTLUCK, Faest
from tests import TestCase, flip


class FaestTest(TestCase):
    def test_known_answers(self):
        lines = (POTLUCK / "crates" / "faest" / "tests" / "vectors.txt").read_text().splitlines()
        vectors = [line.split() for line in lines if not line.startswith("#")]
        self.assertEqual(len(vectors), 24)
        for variant, name, *fields in vectors:
            key, x, y, rho, digest, message = (bytes.fromhex(f.strip("-")) for f in fields)
            scheme = Faest(name, variant)
            signature = scheme.sign(key, x + y, message, rho)
            self.assertEqual(hashlib.shake_128(signature).digest(32), digest)
            self.assertTrue(scheme.verify(x + y, message, signature))

    def test_every_field_matters(self):
        for variant in ("v3", "prime"):
            scheme, end = Faest("EM-128f", variant), 0
            key, public_key = scheme.generate_keys(self.random)
            signature = scheme.sign(key, public_key, b"message", self.random(16))
            self.assert_verdict(True, scheme, public_key, b"message", signature)
            self.assert_verdict(False, scheme, public_key, b"another", signature)
            for length in scheme.layout.values():
                end += length
                self.assertFalse(scheme.verify(public_key, b"message", flip(signature, end - 1)))
            self.assertFalse(scheme.verify(public_key, b"message", bytearray(signature)))

    def test_wrong_keys(self):
        scheme = Faest()
        key, public_key = scheme.generate_keys(self.random)
        with self.assertRaisesRegex(Refused, "false statement"):
            scheme.sign(key, flip(public_key, 20), b"message")
        self.assertFalse(scheme.verify(public_key + b"m", b"", scheme.sign(key, public_key, b"m")))
        excluded = b"\3" + key[1:]
        self.assertFalse(scheme.is_key(excluded, scheme.public_key(excluded, public_key[:16])))
