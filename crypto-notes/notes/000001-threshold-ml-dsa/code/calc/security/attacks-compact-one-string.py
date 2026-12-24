"""The compact signer's string binds message and key only as the challenge does (ideas/ground/compact-signatures.md).

Run: python3 attacks-compact-one-string.py   (about a minute)

Keys, hashes, encoding and decoding are those of variants/_compact_core.py, at the sizes of ML-DSA-65. Its wire code has lengths of its own.
The specified code reads the hint beside A z - 2^d c t1, and so reads the key. The play on two keys carries over since this vector is 0 under both.
The search is scaled: SampleInBall reads only the first bits of the hash, in the signer and in the decoder.
  two messages: the key's holder fixes a nonce, hashes one message after another with its high bits until two challenges meet, and answers this challenge.
  two keys:     anyone takes keys with t1 = 0 and the response z = 0, whose high bits are 0 under each matrix, and tries one seed of a matrix after another.
The judge decodes the one string twice. Control: the signature of 3,309 bytes under the test of FIPS 204, which holds the hash itself. Not played: the quantum search.
"""
import importlib
import math
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need it)
import numpy as np

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
C = importlib.import_module("_compact_core")
H, K, L = C.H, C.K, C.L
WHOLE, RUNS, bad = C.SampleInBall, 12, []


def meet(bits, hashed):
    """The first two numbers whose hashes agree on these bits."""
    seen, i = {}, 0
    while (ct := hashed(i)[:bits // 8]) not in seen:
        seen[ct], i = i, i + 1
    return seen[ct], i


def two_messages(bits, run):
    key = C.keygen(H(b"key %d" % run, 32))
    mu = lambda i: C.mu_of(key["tr"], C.formatted(b"", b"message %d" % i))
    tried, a = 0, 0
    while True:
        y = C.nonce(H(b"nonce %d" % run, 64), a, C.NARROW)[0]
        x, a = C.times(C.matrix(key["pk"][:32]), y), a + 1
        high = C.pack(C.Decompose(x)[0], 4)
        i, j = meet(bits, lambda i: H(mu(i) + high, 48))
        tried += j + 1
        ct = H(mu(i) + high, 48)
        c = C.SampleInBall(ct)
        r = x - C.by(c, key["s2"]) + C.by(c, key["t0"])
        h = (C.Decompose(r)[0] != C.Decompose(x)[0]).astype(np.int64)
        if h.sum() <= C.OMEGA and C.verifies(key["pk"], mu(i), sig := C.sigEncode(ct, y + C.by(c, key["s1"]), h)):
            return tried, a, sig, (key["pk"], mu(i)), (key["pk"], mu(j))


def two_keys(bits, run):
    pk = lambda i: H(b"matrix %d %d" % (run, i), 32) + bytes(1920)
    mu = lambda i: C.mu_of(H(pk(i), 64), C.formatted(b"", b"one message"))
    i, j = meet(bits, lambda i: H(mu(i) + bytes(768), 48))
    return j + 1, 1, C.sigEncode(H(mu(i) + bytes(768), 48), np.zeros((L, 256), np.int64), np.zeros((K, 256), np.int64)), (pk(i), mu(i)), (pk(j), mu(j))


gaps = []
for name, play in (("two messages", two_messages), ("two keys", two_keys)):
    for bits in (16, 24, 32):
        C.SampleInBall = lambda ct, bits=bits: WHOLE(ct[:bits // 8])
        runs = [play(bits, run) for run in range(RUNS)]
        short = sum(all(C.decode(*x, C.encode(sig)) for x in both) for *_, sig, a, b in runs for both in [(a, b)])
        long = sum(all(C.verifies(*x, sig) for x in both) for *_, sig, a, b in runs for both in [(a, b)])
        gaps.append(math.log2(sum(r[0] for r in runs) / sum(r[1] for r in runs)) - bits / 2)
        print(f"event   | {name}, challenge of {bits} bits | one string decodes under both in {short} of {RUNS}; 2^{bits / 2 + gaps[-1]:.1f} candidates a search, {sum(r[1] for r in runs)} searches")
        print(f"control | the signature itself | it verifies under both in {long} of {RUNS}")
        bad += [] if (short, long) == (RUNS, 0) and abs(gaps[-1] - 0.33) < 0.5 else [name]
size = math.log2(math.comb(256, 49)) + 49
print(f"rule: 2^(b/2 + 0.3) candidates a search, so 2^{size / 2 + 0.33:.1f} at b = {size:.1f}; at full size a candidate takes three or four calls of SHAKE256")
sys.exit(1 if bad else 0)
