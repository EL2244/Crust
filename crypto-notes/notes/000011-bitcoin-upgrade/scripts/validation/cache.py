#!/usr/bin/env python3
"""With ECDSA, one input can make more distinct valid checks than its stack has items (Appendix E).

A small interpreter runs the script, with a cache of valid checks. OpenSSL verifies the signatures.
The model's sighash covers what matters here: the script, and the position of the last OP_CODESEPARATOR.
"""

from hashlib import sha256
from itertools import combinations

from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives import hashes
from cryptography.hazmat.primitives.asymmetric import ec, utils

CURVE = ec.SECP521R1()
ORDER = int("1" + "F" * 65 + "A51868783BF2F966B7FCC0148F709A5D03BB5C9B8899C47AEBB6FB71E91386409", 16)
ECDSA = ec.ECDSA(utils.Prehashed(hashes.SHA256()))
MESSAGES, STACK_LIMIT = 11, 1000


def sighash(script, position):
    return sha256(repr((script, position)).encode()).digest()


def public_key(secret):
    return ec.derive_private_key(secret % ORDER, CURVE).public_key()


def run(script, stack):
    """Returns the number of checks that missed the cache. An invalid signature raises an exception."""
    cache = set()
    for position, op in enumerate(script):
        if op == "CODESEPARATOR":
            message = sighash(script, position)
        elif op == "PICK":
            n = stack.pop()
            assert 0 <= n < len(stack)
            stack.append(stack[-1 - n])
        elif op == "CHECKSIGVERIFY":
            key, signature = stack.pop(), stack.pop()
            key.verify(signature, message, ECDSA)
            cache.add((key.public_numbers(), signature, message))
        elif op == "DROP":
            stack.pop()
        else:
            stack.append(op)
        assert len(stack) <= STACK_LIMIT
    assert stack == [1]
    return len(cache)


# The witness has a key for each set of five messages, and a signature for each set of six.
key_sets, signature_sets = ([frozenset(c) for c in combinations(range(MESSAGES), n)] for n in (5, 6))
depth = {members: i for i, members in enumerate(reversed(key_sets + signature_sets))}

# The script comes first, since the sighashes depend on it. It holds no keys or signatures.
script = []
for m in range(MESSAGES):
    script.append("CODESEPARATOR")
    for members in signature_sets:
        if m in members:
            script += [depth[members], "PICK", depth[members - {m}] + 1, "PICK", "CHECKSIGVERIFY"]
script += ["DROP"] * len(depth) + [1]
z = [int.from_bytes(sighash(script, i), "big") for i, op in enumerate(script) if op == "CODESEPARATOR"]

# With the nonce 1, (x, s) signs z under the secret key d if s = z + x d. Every s is low.
x = public_key(1).public_numbers().x % ORDER
keys = [public_key(sum(z[m] for m in members) * pow(x, -1, ORDER)) for members in key_sets]
signatures = [utils.encode_dss_signature(x, sum(z[m] for m in members)) for members in signature_sets]

assert all(0 < sum(z[m] for m in members) <= ORDER // 2 for members in signature_sets)

checks = run(script, keys + signatures)
assert checks == 6 * len(signatures) > STACK_LIMIT
print(len(keys), "keys and", len(signatures), "signatures give", checks, "distinct valid checks")


def fails(script, stack):
    try:
        run(script, stack)
    except InvalidSignature:
        return True
    return False


# Controls: the same witness fails with two keys exchanged, and under a script with one more operation.
assert fails(script, [keys[1], keys[0]] + keys[2:] + signatures)
assert fails(script + [1, "DROP"], keys + signatures)
print("With two keys exchanged, or under another script, the witness fails")
