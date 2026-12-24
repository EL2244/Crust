#!/usr/bin/env python3
"""What goes wrong if BIP 340's code is ported to P-521 but keeps its 256-bit hashes (Chapter 7).

The nonce is then half as wide as the group order, and no longer hides the secret key in s = k + ed.
Also, s + n now fits in a signature, so the verifier's range check matters.
"""

import random
from math import gcd, isqrt

from schnorr import G, N, P521, Curve, hash_to_scalar, tagged_hash

SHORT, TRIALS = 2**256, 20
SECP256K1 = Curve(  # only for BIP 340's test vector, and for the count of s + n at the end
    p=2**256 - 2**32 - 977,
    a=0,
    b=7,
    n=0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141,
    G=(
        0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
        0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
    ),
)


def one_hash(tag, data):
    return int.from_bytes(tagged_hash("BIP0340/" + tag, data))


def bip340_sign(curve, d, message, nonce_hash=one_hash, challenge_hash=one_hash):
    """Returns only public values: the key, the signature (r, s) and its challenge."""
    size = (curve.p.bit_length() + 7) // 8

    def with_even_y(scalar):
        x, y = curve.mul(scalar, curve.G)
        return (-scalar if y % 2 else scalar) % curve.n, x

    d, key = with_even_y(d)
    masked = d ^ one_hash("aux", bytes(32))
    k, r = with_even_y(nonce_hash("nonce", masked.to_bytes(size) + key.to_bytes(size) + message))
    e = challenge_hash("challenge", r.to_bytes(size) + key.to_bytes(size) + message) % curve.n
    s = (k + e * d) % curve.n
    assert curve.mul(s, curve.G) == curve.add(curve.lift(r, 0), curve.mul(e, curve.lift(key, 0)))  # it verifies
    return key, r, s, e


def signed(x):
    """BIP 340 may negate k and d, so we read residues as lying on either side of zero."""
    return (x + N // 2) % N - N // 2


def from_one(signature):
    """With k, e and d all short, k + ed is never reduced, so d is close to s / e."""
    _, _, s, e = signature
    reach = SHORT // e + 1
    return [signed(s) // e + j for j in sorted(range(-reach, reach + 1), key=abs)]


def from_two(first, second):
    """If u e1 = v e2, then d cancels from u s1 - v s2. What is left, u k1 - v k2, is never reduced."""
    (_, _, s1, e1), (_, _, s2, e2) = first, second
    # Short challenges give u = e2 and v = e1. Euclid's algorithm finds a short pair for any challenges.
    (u0, v0), (u, v) = (0, N), (1, e1 * pow(e2, -1, N) % N)
    while v > isqrt(N):
        (u0, v0), (u, v) = (u, v), (u0 - v0 // v * u, v0 % v)
    assert gcd(u, v) == 1
    rest = signed(u * s1 - v * s2)
    lowest = (rest * pow(u, -1, v) + SHORT) % v - SHORT
    return [(s1 - k1) * pow(e1, -1, N) for k1 in range(lowest, SHORT, v) if abs(u * k1 - rest) < v * SHORT]


_, r, s, _ = bip340_sign(SECP256K1, 3, bytes(32))
assert r == 0xE907831F80848D1069A5371B402410364BDF1C5F8307B0084C55F1CE2DCA8215
assert s == 0x25F66A4A85EA8B71E482A74F382D2CE5EBEEE8FDB2172F477DF4900D310536C0
# Those two values are BIP 340's first test vector. The trials below are all on P-521.
print("A faulty port to P-521: a nonce narrower than the 521-bit order leaks the key.\n")

rng = random.Random(1)
print(f"{'':24}Bits in: key  challenge  nonce   Signatures   Keys leaked")
for key_bits, challenge_bits, nonce_bits, count, leaks in [
    (256, 256, 256, 1, True),
    (521, 256, 256, 1, False),
    (521, 256, 256, 2, True),
    (521, 521, 256, 2, True),
    (256, 256, 521, 1, False),
    (521, 256, 521, 2, False),
]:
    hashes, leaked = {256: one_hash, 521: hash_to_scalar}, 0
    for _ in range(TRIALS):
        d = hashes[key_bits]("key", rng.randbytes(32))
        seen = [
            bip340_sign(P521, d, rng.randbytes(32), hashes[nonce_bits], hashes[challenge_bits]) for _ in range(count)
        ]
        guesses = from_one(*seen) if count == 1 else from_two(*seen)
        leaked += any(P521.mul(guess, G)[0] == seen[0][0] for guess in guesses)
    assert leaked == (TRIALS if leaks else 0)
    signer = "Bug: half-width nonce" if nonce_bits == 256 else "Correct nonce"
    print(f"{signer:24}{key_bits:12}{challenge_bits:11}{nonce_bits:7}{count:13}{leaked:8} of {TRIALS}")

print("\nHow many of s + n, s + 2n, ... fit in the bytes of s, for each of 1,000 random s")
for size, n in [(32, SECP256K1.n), (66, N)]:
    (others,) = {(256**size - 1 - rng.randrange(n)) // n for _ in range(1000)}
    print(f"  in {size} bytes: {others}")
