"""The judge of plays that claim s1 of an ML-DSA-65 key: a signature on a new message, read by OpenSSL's verifier.

Under a false s1 no signature forms, so the judge says no before it calls the verifier.
"""
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as m
from _mldsa65 import GAMMA1, K, L, N


def stock_takes(pk, s1):
    """Signs from s1 and public values alone, and tells whether the stock verifier accepts."""
    if s1 is None or np.abs(s1).max() > 5000:
        return False
    rng, message = np.random.default_rng(1), b"never signed"
    A, t1, mu = m.expand_a(pk[:32]), m.unpack(pk[32:], 10).reshape(K, N), m.message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)) // 2
        w1 = m.high(m.apply(A, y))
        ct, c = m.challenge(mu, w1)
        if sig := m.finish(A, t1, w1, ct, c, y + m.zmul(c, s1)):
            try:
                return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message) is None
            except InvalidSignature:
                return False
    return False
