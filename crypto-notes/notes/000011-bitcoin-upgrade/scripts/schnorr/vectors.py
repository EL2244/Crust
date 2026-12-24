#!/usr/bin/env python3
"""Test vectors for schnorr.py (Chapter 7).

Each invalid vector fails one check only: a copy of the verifier without that check accepts it.
Faulty signers, whose signatures verify, miss the valid vectors.
"""

from math import ceil, log2
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric import ec

from schnorr import G, N, P521, challenge, decode, encode, hash_to_scalar, keygen, sign, verify


def show(title, **fields):
    print(f"\n{title}")
    for name, value in fields.items():
        print(f"  {name:10}{value.hex()}")


def faulty_copy(check, replacement):
    source, scope = Path(__file__).with_name("schnorr.py").read_text(), {}
    assert source.count(check) == 1
    exec(source.replace(check, replacement), scope)
    return scope


def flip(data, bit):
    return (int.from_bytes(data) ^ 2**bit).to_bytes(len(data))


print(f"hash_to_scalar is within 2^{ceil(log2(2**521 - N) - 521)} of uniform.")

parities, valid = set(), []
for i in range(4):
    seed, message, aux = bytes([i]) * 32, bytes([16 + i]) * 32, bytes([i % 2]) * 32
    d, key = keygen(seed)
    signature = sign(d, message, aux)
    openssl = ec.derive_private_key(d, ec.SECP521R1()).public_key().public_numbers()
    assert decode(key) == (openssl.x, openssl.y)
    assert verify(key, message, signature) and not verify(key, flip(message, 0), signature)
    parities |= {("key", key[0] >> 1), ("R", signature[0] >> 1)}
    valid.append((d, key, message, aux, signature))
    show("Valid", seed=seed, secret=d.to_bytes(66), key=key, message=message, aux=aux, signature=signature)
assert len(parities) == 4

k = hash_to_scalar("example", b"")
R = encode(P521.mul(k, G))


def made_with(key=key, R=R, k=k, d=d, offset=0, size=66):
    """A key and a signature whose challenge is computed from exactly these bytes."""
    return key, R + ((k + challenge(R, key, message) * d) % N + offset).to_bytes(size)


# No point has this x. A lift that does not check finds a y with y^2 = -(x^3 - 3x + b), on another curve.
# The point has order 3 there, since 7x^4 - 18x^2 + 4bx + 3 = 0, so it drops out of one check in three.
# The vector is for verifiers that multiply the key by n - e, as ours does.
OFF_CURVE = int(
    "01b3dcbcdc42eca780a159f8b2d97893ca70099d734e263c58d3ae154a8c6f2de4"
    "420002ed8aab3e5b65fb7dddeea1b76d303ebd3b7cae4a487f6911f0e0611adfc4",
    16,
)
assert (7 * OFF_CURVE**4 - 18 * OFF_CURVE**2 + 4 * P521.b * OFF_CURVE + 3) % P521.p == 0
off_curve = OFF_CURVE.to_bytes(66)
lucky = next(j for j in range(k, k + 99) if -challenge(encode(P521.mul(j, G)), off_curve, message) % N % 3 == 0)


for title, (bad_key, bad_signature), check, replacement in [
    ("s + n in place of s", made_with(offset=N), " or s >= N", ""),
    ("a spare bit is set in s", made_with(offset=2**527), "signature[66:])", "signature[66:]) % 2**521"),
    ("s has a leading zero byte too many", made_with(size=67), " or len(signature) != 132", ""),
    ("the key has a leading zero byte too many", made_with(key=b"\0" + key), "len(data) == 66 and ", ""),
    (
        "a spare bit is set in the key",
        made_with(key=flip(key, 527)),
        "divmod(int.from_bytes(data), 2**521)",
        "divmod(int.from_bytes(data) % 2**522, 2**521)",
    ),
    (
        "the key is not on the curve",
        made_with(key=off_curve, R=encode(P521.mul(lucky, G)), k=lucky, d=0),
        " or y * y % self.p != square",
        "",
    ),
    (
        "the key has x = p, and must not be read as infinity",
        made_with(key=P521.p.to_bytes(66), d=0),
        "P is None or len",
        "len",
    ),
    ("a spare bit is set in R", made_with(R=flip(R, 527)), "== R", "== bytes([R[0] & 3]) + R[1:]"),
    ("R has the wrong sign", made_with(R=flip(R, 521)), "== R", "in (R, bytes([R[0] ^ 2]) + R[1:])"),
    (
        "R is the point at infinity, written as zero",
        made_with(R=bytes(66), k=0),
        "expected is not None and encode(expected)",
        "encode(expected or (0, 0))",
    ),
]:
    faulty = faulty_copy(check, replacement)["verify"]
    assert faulty(key, message, signature) and faulty(bad_key, message, bad_signature)
    assert not verify(bad_key, message, bad_signature)
    show(f"Invalid: {title}", key=bad_key, message=message, signature=bad_signature)

# x = 0 is on the curve, so x = p is a second way to write a point. Nobody knows its secret key, so the range
# check is tested on the decoder.
for odd in range(2):
    canonical, other = (odd * 2**521).to_bytes(66), (odd * 2**521 + P521.p).to_bytes(66)
    assert decode(canonical) is not None and decode(other) is None
    assert faulty_copy("x >= self.p or ", "")["decode"](other) is not None
assert all(decode(flip(key, bit)) is None for bit in range(522, 528))

# Without the key in the challenge, anyone can move a signature to a key that differs by a known tweak.
tweak = hash_to_scalar("tweak", b"")
child = encode(P521.add(decode(key), P521.mul(tweak, G)))
faulty = faulty_copy("R + key + message", "R + message")
for scheme, moves in [(faulty, True), (globals(), False)]:
    original = scheme["sign"](d, message)
    e = scheme["challenge"](original[:66], key, message)
    moved = original[:66] + ((int.from_bytes(original[66:]) + e * tweak) % N).to_bytes(66)
    assert scheme["verify"](child, message, moved) == moves


def refuses(signer, d):
    try:
        signer(d, message)
    except (ValueError, RuntimeError):
        return True
    return False


# The signer refuses a key out of range, and withholds a miscalculated signature.
assert refuses(sign, 0) and refuses(sign, N + 1) and not refuses(sign, N - 1)
assert refuses(faulty_copy("message) * d)", "message) * d + 1)")["sign"], d)

print("\nValid vectors that a faulty signer reproduces")
nonce = 'hash_to_scalar("nonce", masked.to_bytes(66) + key + message)'
for title, check, replacement in [
    ("no fault", nonce, nonce),
    ("a 256-bit nonce", nonce, nonce + " % 2**256"),
    ("a 512-bit nonce", nonce, nonce + " % 2**512"),
    ("the nonce leaves out the secret", "masked = d ^ ", "masked = "),
    ("the nonce leaves out the key", "to_bytes(66) + key + message", "to_bytes(66) + message"),
    ("the nonce leaves out the message", "to_bytes(66) + key + message", "to_bytes(66) + key"),
    ("the nonce ignores aux", '"aux", aux', '"aux", bytes(32)'),
    ("the challenge leaves out R", "R + key + message", "key + message"),
    ("the challenge leaves out the key", "R + key + message", "R + message"),
]:
    faulty = faulty_copy(check, replacement)
    same = sum(faulty["sign"](d, message, aux) == signature for d, _, message, aux, signature in valid)
    assert (same == len(valid)) == (title == "no fault")
    print(f"  {title:36}{same} of {len(valid)}")
