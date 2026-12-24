#!/usr/bin/env python3
"""Runs schnorr.py on the saved vectors in vectors.out, and on the edges of its ranges."""

import re
from collections import Counter

import schnorr
from schnorr import N, P521, decode, keygen, sign, verify

count = Counter()
for title, body in re.findall(r"^(Valid|Invalid).*\n((?:  \w+ +[0-9a-f]+\n)+)", open("vectors.out").read(), re.M):
    v = {name: bytes.fromhex(value) for name, value in map(str.split, body.splitlines())}
    assert verify(v["key"], v["message"], v["signature"]) == (title == "Valid")
    if title == "Valid":
        assert keygen(v["seed"]) == (int.from_bytes(v["secret"]), v["key"])
        assert sign(int.from_bytes(v["secret"]), v["message"], v["aux"]) == v["signature"]
    count[title] += 1
print(f"{count['Valid']} valid and {count['Invalid']} invalid vectors have the results listed.")


def fails(error, function, *arguments):
    try:
        function(*arguments)
    except error:
        return True
    return False


assert all(decode((top * 2**521).to_bytes(66)) == P521.lift(0, top) != None for top in (0, 1))
assert all(decode((top * 2**521 + x).to_bytes(66)) is None for top, x in [(0, P521.p), (1, P521.p), (2, 0), (3, 0)])
for x in (P521.p // 21 * i for i in range(21)):
    assert (P521.lift(x, 0) is None) == (pow(x**3 - 3 * x + P521.b, P521.p // 2, P521.p) != 1)
x, y = P521.G  # another point has the opposite y
other = (pow(12 - 3 * x * x, (P521.p + 1) // 4, P521.p) - x) * pow(2, -1, P521.p) % P521.p, P521.p - y
assert P521.lift(other[0], other[1] % 2) == other and P521.add(P521.G, other) == P521.add(other, P521.G) != None
key, signature = next((k, s) for d, k in (keygen(bytes([i])) for i in range(99)) if not k[0] | (s := sign(d, b""))[66])
assert verify(key, b"", signature) and decode(key[1:]) is None and not verify(key, b"", signature[:66] + signature[67:])
assert all(fails(ValueError, sign, d, b"") for d in (-1, 0, N, N + 1))
assert all(sign(d, b"") == sign(d, b"", bytes(32)) for d in (1, N - 1))
hash, schnorr.tagged_hash = schnorr.tagged_hash, lambda tag, data: bytes(32)
assert fails(ValueError, keygen, b"")
schnorr.tagged_hash, schnorr.verify = hash, lambda *_: False
assert fails(RuntimeError, sign, 1, b"")
print("Keys, secrets and scalars out of range are refused, and so is a signature that does not verify.")
