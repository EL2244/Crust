"""An ordinary public key x || y that secretly commits to data, such as a script.

An opening is a salt and a nonce with

    H(salt, nonce, data) = 16 zero bits || x || the first 16 bits of y.

The owner first searches for the nonce, which fixes x, and then for the secret key. The
two searches add for the owner, while an outsider must match all 160 bits at once.

The owner always draws the salt, from a sound generator: nobody else may choose x. The
owner itself can find two openings with about 2^88 hashes, so two parties who both depend
on a script must toss the salt together, which this module does not offer.
"""

import os

from common import are_bytes, tagged_hash, to_bytes, to_int

ZEROS = bytes(2)
PREFIX_BYTES = 2
SALT_BYTES, NONCE_BYTES = 32, 4
NONCE_LIMIT = 2**22
KEYS_PER_SALT = 2**16


def required_prefix(salt, nonce, data):
    """What the public key must start with, or None if the hash lacks its zeros."""
    digest = tagged_hash(len(ZEROS) + 16 + PREFIX_BYTES, b"key commitment", salt, nonce, data)
    return digest[len(ZEROS):] if digest.startswith(ZEROS) else None


def find_nonce(salt, data):
    nonces = (to_bytes(n, NONCE_BYTES) for n in range(NONCE_LIMIT))
    return next((nonce for nonce in nonces if required_prefix(salt, nonce, data)), None)


def find_key(scheme, prefix, random=os.urandom):
    """Tries independent keys, so that the one found is uniform among those that fit."""
    keys = (scheme.random_key(random) for _ in range(KEYS_PER_SALT))
    return next((k for k in keys if scheme.public_key(k, prefix[:16]).startswith(prefix)), None)


def generate_keys(scheme, data, random=os.urandom):
    """A secret key, its public key, and the opening, which is secret until it is used."""
    while True:
        salt = random(SALT_BYTES)
        if nonce := find_nonce(salt, data):
            prefix = required_prefix(salt, nonce, data)
            if key := find_key(scheme, prefix, random):
                return key, scheme.public_key(key, prefix[:16]), salt + nonce


def check(public_key, data, opening):
    """Whether the key commits to data. This says nothing about who holds the secret key."""
    if not are_bytes(public_key, data, opening):
        return False
    salt, nonce = opening[:SALT_BYTES], opening[SALT_BYTES:]
    if len(public_key) != 32 or len(nonce) != NONCE_BYTES or to_int(nonce) >= NONCE_LIMIT:
        return False
    prefix = required_prefix(salt, nonce, data)
    return prefix is not None and public_key.startswith(prefix)
