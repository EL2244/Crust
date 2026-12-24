#!/usr/bin/env python3
"""The values of Keccak's functions that tests hold as literals, formed again apart from the crates.

Run: python3 sponge.py sponge     ../tests/sponge.rs
     python3 sponge.py samples    moulin/majority-full/src/tests.rs, NIST's samples 3 and 4 of cSHAKE and 4 and 5 of KMACXOF
Each printed line stands in the file, and tools/reference.py looks for it there.
The two digests over SHAKE come from hashlib. All else comes from the permutation below, written from FIPS 202,
SP 800-185 and RFC 9861, which must first agree with hashlib. The inputs are those of the tests, written here again.
"""
import hashlib
import sys

MASK = 2**64 - 1
PLACES, CONSTANTS, x, y, r = [], [0] * 24, 1, 0, 1
for t in range(24):
    PLACES.append((x + 5 * y, y + 5 * ((2 * x + 3 * y) % 5), (t + 1) * (t + 2) // 2 % 64))
    x, y = y, (2 * x + 3 * y) % 5
    for j in range(7):
        CONSTANTS[t] |= (r & 1) << (2**j - 1)
        r = (r << 1 ^ (r >> 7) * 0x71) % 256


def permute(a, rounds):
    """The last rounds of Keccak-f[1600] on 25 lanes."""
    for constant in CONSTANTS[24 - rounds :]:
        c = [a[i] ^ a[i + 5] ^ a[i + 10] ^ a[i + 15] ^ a[i + 20] for i in range(5)]
        a = [v ^ c[(i - 1) % 5] ^ (c[(i + 1) % 5] << 1 | c[(i + 1) % 5] >> 63) & MASK for i, v in enumerate(a)]
        b = a[:]
        for source, target, turn in PLACES:
            b[target] = (a[source] << turn | a[source] >> 64 - turn) & MASK
        a = [b[i] ^ ~b[i - i % 5 + (i + 1) % 5] & b[i - i % 5 + (i + 2) % 5] for i in range(25)]
        a[0] ^= constant
    return a


def sponge(rate, data, suffix, n, rounds=24):
    data = bytearray(data + bytes([suffix]) + bytes(-(len(data) + 1) % rate))
    data[-1] ^= 0x80
    a, out = [0] * 25, b""
    for at in range(0, len(data), rate):
        block = data[at : at + rate] + bytes(200 - rate)
        a = permute([v ^ int.from_bytes(block[8 * i : 8 * i + 8], "little") for i, v in enumerate(a)], rounds)
    while True:
        out += b"".join(v.to_bytes(8, "little") for v in a)[:rate]
        if len(out) >= n:
            return out[:n]
        a = permute(a, rounds)


def left_encode(v):
    n = max(1, -(-v.bit_length() // 8))
    return bytes([n]) + v.to_bytes(n, "big")


def bytepad(*strings):
    """bytepad at the rate 136 on the strings, each by encode_string."""
    z = left_encode(136) + b"".join(left_encode(8 * len(s)) + s for s in strings)
    return z + bytes(-len(z) % 136)


def cshake256(name, custom, data, n):
    return sponge(136, bytepad(name, custom) + data, 0x04, n)


def kmacxof256(key, custom, data, n):
    return cshake256(b"KMAC", custom, bytepad(key) + data + b"\0\1", n)


def lines(part):
    short, long, key = bytes(range(4)), bytes(range(200)), bytes(range(0x40, 0x60))
    if part == "sponge":
        for shake in hashlib.shake_128, hashlib.shake_256:
            inputs = (bytes((7 * i + n) % 256 for i in range(n)) for n in range(400))
            yield hashlib.sha3_256(b"".join(shake(m).digest(len(m) + 200) for m in inputs)).digest()
    yield cshake256(b"", b"Email Signature", short, 64)
    if part != "sponge":
        yield cshake256(b"", b"Email Signature", long, 64)
    yield kmacxof256(key, b"My Tagged Application", short, 64)
    if part == "samples":
        yield kmacxof256(key, b"", long, 64)
    if part == "sponge":
        yield sponge(168, b"", 0x1F, 32, 12)
        yield sponge(136, b"", 0x1F, 64, 12)
        yield from (left_encode(v) for v in (0, 255, 256, MASK))
        strings = (bytes([n % 256]) * n for n in range(300))
        yield hashlib.sha3_256(b"".join(cshake256(b"N", s, b"x", 32) + kmacxof256(s, b"S", b"x", 32) for s in strings)).digest()


if __name__ == "__main__":
    if sys.argv[1:] not in (["sponge"], ["samples"]):
        sys.exit(__doc__)
    for n in (0, 135, 136, 167, 168, 400):
        m = bytes(i % 256 for i in range(n))
        assert sponge(168, m, 0x1F, 400) == hashlib.shake_128(m).digest(400)
        assert sponge(136, m, 0x1F, 400) == hashlib.shake_256(m).digest(400)
    for value in lines(sys.argv[1]):
        print(value.hex(" ", 32))
