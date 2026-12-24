"""The parts of _mldsa65, with the verifier of the package cryptography as the judge, also inside forges()."""
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65
from _mldsa65 import *


def verify(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


_mldsa65.verify = verify
