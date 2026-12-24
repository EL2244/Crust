"""The signers that the misuses are run on: ../first/faest.py, or a build of faest-ref."""

import ctypes
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "first"))

from faest import Faest

REFERENCE = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else None
library = REFERENCE and ctypes.CDLL(str(REFERENCE / "build" / "libfaest.so"))


class Unchecked(Faest):
    """Signs as Figure 8.2 does, without testing that the constraints hold."""

    def prove(self, *arguments):
        return super().prove(*arguments, check=False)


def sign(name, msg, k, pk, rho):
    """A signature with the key k, by a signer that believes its public key to be pk."""
    if not library:
        return Unchecked(name).sign(msg, k, pk, rho)
    prefix, size = f"faest_{name.lower().replace('-', '_')}_", ctypes.c_size_t
    x, y = pk
    # The unpacked key is x || k || y || witness.
    unpacked = ctypes.create_string_buffer(1024)
    assert getattr(library, prefix + "unpack_private_key")(unpacked, x + k) == 0
    unpacked[len(x + k) : len(x + k + y)] = y
    out, length = ctypes.create_string_buffer(1 << 15), size(1 << 15)
    arguments = (unpacked, msg, size(len(msg)), rho, size(len(rho)), out, ctypes.byref(length))
    assert getattr(library, prefix + "unpacked_sign_with_randomness")(*arguments) == 0
    return out.raw[: length.value]
