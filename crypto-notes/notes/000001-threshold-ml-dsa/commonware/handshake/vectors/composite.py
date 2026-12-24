#!/usr/bin/env python3
"""Prints composite.txt: the composite of ML-KEM-1024 and ECDH on P-521 by the specification, apart from the crate.

Seeds and coins are consecutive bytes of SHAKE128 on the empty string. Keys, decapsulation and P-521 come from the package
cryptography, which has no encapsulation on given coins. That call comes from Rime's reference, and the package must open
its ciphertext to the same secret.
"""
import hashlib
import itertools
import sys
from pathlib import Path

from cryptography.hazmat.primitives.asymmetric import ec
from cryptography.hazmat.primitives.asymmetric.mlkem import MLKEM1024PrivateKey
from cryptography.hazmat.primitives.serialization import Encoding, PublicFormat

sys.path.append(str(Path(__file__).resolve().parents[3] / "code" / "rime" / "reference"))
import fips as F

CURVE = ec.SECP521R1()
N = CURVE.group_order


def pair(draw):
    """FIPS 186-5, A.2.1, on the last 521 bits of 66 bytes: the private key and the uncompressed point."""
    key = ec.derive_private_key(int.from_bytes(draw, "big") % 2**521 % (N - 1) + 1, CURVE)
    return key, key.public_key().public_bytes(Encoding.X962, PublicFormat.UncompressedPoint)


def exchange(key, point):
    return key.exchange(ec.ECDH(), ec.EllipticCurvePublicKey.from_encoded_point(CURVE, point))


def vector(seed, coins):
    expanded = hashlib.shake_256(seed).digest(130)
    sk_m, (sk_t, pk_t) = MLKEM1024PrivateKey.from_seed_bytes(expanded[:64]), pair(expanded[64:])
    pk_m = sk_m.public_key().public_bytes_raw()
    (ss_m, ct_m), (ek_t, ct_t) = F.kem_encaps(pk_m, coins[:32]), pair(coins[32:])
    ss_t = exchange(ek_t, pk_t)
    assert sk_m.decapsulate(ct_m) == ss_m and exchange(sk_t, ct_t) == ss_t and len(ss_t) == 66
    ss = hashlib.sha3_256(ss_m + ss_t + ct_t + pk_t + b"MLKEM1024-P521").digest()
    digest = lambda value: hashlib.shake_256(value).digest(32)
    for name, value in ("seed", seed), ("coins", coins), ("pk", digest(pk_m + pk_t)), ("ct", digest(ct_m + ct_t)), ("ss", ss):
        print(name, "=", value.hex())


print("# Vectors of the composite id-MLKEM1024-ECDH-P521-SHA3-256 on the draws of specs/pq-links.md.")
print("# pk and ct are pinned by the first 32 bytes of SHAKE256. coins lack their last 32 bytes, which change no result.")
stream = hashlib.shake_128().digest(4 * 130)
for at in range(0, 3 * 130, 130):
    vector(stream[at : at + 32], stream[at + 32 : at + 130])
seed, coins = stream[-130:-98], stream[-98:]
print("# The draw of the scalar at 0, n - 2, n - 1, n, 2^521 - 1 and 2^528 - 1.")
for draw in 0, N - 2, N - 1, N, 2**521 - 1, 2**528 - 1:
    vector(seed, coins[:32] + draw.to_bytes(66, "big"))
print("# A shared coordinate that begins with two bytes of zero.")
point = pair(hashlib.shake_256(seed).digest(130)[64:])[1]
draws = (coins[32:-2] + i.to_bytes(2, "big") for i in itertools.count())
vector(seed, coins[:32] + next(d for d in draws if exchange(pair(d)[0], point)[:2] == bytes(2)))
