"""Proved lists: the search for a key that has the address of an honest key and can sign its own post.

Run: python3 attacks-proved-lists-addresses.py

Rule 3 of specs/proved-lists.md refuses a post whose key has the address of a key that another name has posted, and
asks for a signature under the posted key. The address is the first 64 bits of SHAKE256 of the public key. Section 6
says that about 2^64 / m calls of the permutation, made at any time, meet one of m honest addresses with a key under
which the searcher can sign. This script makes the calls first and draws the honest keys afterwards.

The keys of the search have t1 = 0 but for the last 32 coefficients, each in 0 to 3. These lie in the last block of
the hash, so each key costs one call, and they give 2^64 keys. Such a key signs with the secret zero, and hints mend
the small term c t1 2^13. All sizes are those of ML-DSA-65, and the package cryptography checks each signature. The
count is scaled: addresses are cut to b bits. The control is the address of 64 bits, which these calls do not meet.
"""
import hashlib

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PrivateKey, MLDSA65PublicKey

import _mldsa65 as ml

CALLS = 1 << 24
RATE = 136  # bytes that one call of the permutation takes in
rng = np.random.default_rng(1)
rho = rng.bytes(32)
HEAD = rho + bytes(1920 - 40)  # all of the key but the last 32 coefficients
FOUR = [ml.pack([x & 3, x >> 2 & 3, x >> 4 & 3, x >> 6], 10) for x in range(256)]  # 8 bits in 4 coefficients


def key(number):
    return HEAD + b"".join(FOUR[byte] for byte in number.to_bytes(8, "big"))


def address(pk):
    return int.from_bytes(hashlib.shake_256(pk).digest(8), "big")


def search(first, count):
    """The addresses of the keys with the numbers from first on. The state after the common blocks is kept."""
    out, common = bytearray(), hashlib.shake_256(HEAD)
    for upper in range(first >> 8, (first + count) >> 8):
        state = common.copy()
        state.update(key(upper << 8)[len(HEAD):-5])
        for last in FOUR:
            h = state.copy()
            h.update(last)
            out += h.digest(8)
    return np.frombuffer(bytes(out), dtype=">u8").astype(np.uint64)


def sign(pk, message):
    """A signature with the secret zero, the attempts that it took and its hints."""
    A, t1, mu = ml.expand_a(pk[:32]), ml.unpack(pk[32:], 10).reshape(ml.K, ml.N), ml.message_hash(pk, message)
    for attempt in range(1, 100):
        y = rng.integers(-ml.GAMMA1 + ml.BETA + 1, ml.GAMMA1 - ml.BETA, (ml.L, ml.N))
        w1 = ml.high(ml.apply(A, y))
        sig = ml.finish(A, t1, w1, *ml.challenge(mu, w1), y)
        if sig:
            return sig, attempt, sig[-1]
    return b"", attempt, 0


def passes(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


def post(index, pk):
    """The message of a post of pk by member index, under a domain of zeros."""
    return b"simplex-lists" + bytes(48) + index.to_bytes(4, "big") + b"\x05" + pk


shared = len(HEAD) // RATE
print(f"the keys share their first {shared} blocks of {1952 // RATE + 1}, so each costs one call")
start = int(rng.integers(1 << 62)) >> 24 << 24
found = search(start, CALLS)
assert int(found[12345]) == address(key(start + 12345))
honest = [MLDSA65PrivateKey.from_seed_bytes(rng.bytes(32)).public_key().public_bytes_raw() for _ in range(1024)]
wanted = np.array([address(pk) for pk in honest], dtype=np.uint64)

print("2^24 calls, made before the honest keys are drawn")
print("bits  honest keys  keys that meet one  calls for each  2^b / m  ratio")
for bits, m in ((16, 1), (16, 16), (20, 16), (20, 128), (24, 128), (24, 1024), (28, 1024)):
    cut = np.uint64(64 - bits)
    hits = int(np.isin(found >> cut, wanted[:m] >> cut).sum())
    print(f"{bits:4d}  {m:11d}  {hits:18d}  {CALLS / hits:14.0f}  {2**bits // m:7d}  {CALLS / hits * m / 2**bits:5.2f}")
print(f"control, 64 bits and 1024 honest keys: {int(np.isin(found, wanted).sum())} keys meet one")

cut = np.uint64(64 - 28)
met = np.flatnonzero(np.isin(found >> cut, wanted >> cut))
good = sum(passes(pk, post(3, pk), sign(pk, post(3, pk))[0]) for pk in (key(start + int(i)) for i in met))
print(f"keys that meet an address on 28 bits and sign their post: {good} of {len(met)}")

runs = []
for _ in range(300):
    pk = key(int.from_bytes(rng.bytes(8), "big"))
    sig, attempts, hints = sign(pk, post(3, pk))
    runs.append((passes(pk, post(3, pk), sig), attempts, hints))
good, attempts, hints = (np.array(column) for column in zip(*runs))
print(f"keys drawn from all 2^64: {good.sum()} of 300 sign, {(attempts == 1).sum()} at the first attempt, with {hints.mean():.0f} hints in the mean and {hints.max()} at most")
good = sum(passes(pk, post(3, pk), sign(pk, post(3, pk))[0]) for pk in honest[:20])
print(f"control, the secret zero under honest keys: {good} of 20 sign")
for m in (1, 25, 128):
    print(f"at 64 bits and m = {m}: 2^{64 - np.log2(m):.1f} calls")
