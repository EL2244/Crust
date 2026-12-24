"""Shared by the tests: repeatable randomness, and verifiers that know none of these tricks."""

import contextlib
import ctypes
import os
import pathlib
import random
import subprocess
import sys
import tempfile
import unittest
from unittest import mock

from faest import POTLUCK


def flip(data, index):
    changed = bytearray(data)
    changed[index] ^= 1
    return bytes(changed)


def wide(data):
    """The same bytes in a buffer whose len() is eight times too small."""
    return memoryview(data).cast("Q")


def first_commit(scheme, action):
    """The arguments of the first tree that action starts: statement, mu, root, iv_pre, ..."""
    with mock.patch.object(scheme, "commit", side_effect=InterruptedError) as commit:
        with contextlib.suppress(InterruptedError):
            action()
    return commit.call_args.args


def outside_verdicts(scheme, public_key, message, signature):
    """The verdict of Potluck's Python verifier, of its Rust one if TFAEST names it, and on v3
    of the reference code if FAEST_REF names a directory where it is built."""
    if "FAEST_REF" in os.environ and scheme.variant == "v3":
        library = ctypes.CDLL(os.path.join(os.environ["FAEST_REF"], "build", "libfaest.so"))
        verify = getattr(library, f"faest_{scheme.name.lower().replace('-', '_')}_verify")
        message, signature, size = bytes(message), bytes(signature), ctypes.c_size_t
        assert len(public_key) == 32
        yield verify(bytes(public_key), message, size(len(message)), signature, size(len(signature))) == 0
    with tempfile.TemporaryDirectory() as directory:
        files = {"public-key": public_key, "message": message, "signature": signature}
        for name, data in files.items():
            pathlib.Path(directory, name).write_bytes(data)
        commands = [[sys.executable, "-B", POTLUCK / "tools" / "verify.py", scheme.variant,
                     scheme.name, public_key.hex(), "message", "signature"]]
        if "TFAEST" in os.environ:
            commands.append([os.path.abspath(os.environ["TFAEST"]), "verify",
                             "--params", scheme.name, "--variant", scheme.variant,
                             *(word for name in files for word in ("--" + name, name))])
        for command in commands:
            run = subprocess.run(command, cwd=directory, capture_output=True, text=True)
            output = (run.stdout + run.stderr).strip()
            if output != "valid" and not output.endswith("invalid"):
                raise RuntimeError(f"the verifier gave no verdict: {output}")
            yield output == "valid"


class TestCase(unittest.TestCase):
    def setUp(self):
        self.random = random.Random(self._testMethodName).randbytes

    def assert_distinct(self, values):
        values = list(values)
        self.assertEqual(len(set(values)), len(values))

    def assert_verdict(self, expected, scheme, public_key, message, signature):
        verdicts = {scheme.verify(public_key, message, signature),
                    *outside_verdicts(scheme, public_key, message, signature)}
        self.assertEqual(verdicts, {expected})
