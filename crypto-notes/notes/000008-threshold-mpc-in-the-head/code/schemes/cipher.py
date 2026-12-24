"""AES-128 on arrays of blocks, with an optional record of every call.

Blocks are rows of numpy arrays of shape (n, 16) and type uint8. Inside
"with record() as calls:", each encryption is appended to the list calls as a
triple (key, input, output) of byte strings.
"""
from contextlib import contextmanager

import numpy as np
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms, modes

_records = []


@contextmanager
def record():
    calls = []
    _records.append(calls)
    try:
        yield calls
    finally:
        _records.remove(calls)


def _ecb(key, data):
    out = Cipher(algorithms.AES(key), modes.ECB()).encryptor().update(data)
    for calls in _records:
        calls.extend((key, data[i:i + 16], out[i:i + 16]) for i in range(0, len(data), 16))
    return out


def encrypt(key, blocks):
    """All blocks under one key."""
    out = _ecb(bytes(key), np.ascontiguousarray(blocks, np.uint8).tobytes())
    return np.frombuffer(out, np.uint8).reshape(-1, 16)


def encrypt_each(keys, blocks):
    """For keys of shape (n, 16) and blocks of shape (n, b, 16): blocks[i] under keys[i]."""
    out = b"".join(_ecb(k.tobytes(), p.tobytes()) for k, p in zip(keys, blocks, strict=True))
    return np.frombuffer(out, np.uint8).reshape(blocks.shape)
