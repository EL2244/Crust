"""Two accepted signatures on one nonce give s1, and s1 signs.

Run: python3 randomness-two-signatures.py
Models: FIPS 204's signing loop on a nonce that meets several challenges, as after a copy of all signers of any design
that fixes its nonce before the message (Theorem 7 and Limit A of security/randomness.md). The attacker has messages
approved, names offsets where the signer takes one, and sees the public key and the published signatures.
Real: ML-DSA-65's sizes, tests and encodings, the hashes of message, challenge and nonce, and the verifier.
Ideal: one process stands for all signers, and a request gets one pass of the loop. Keys, random bytes and the nonces of
the first twelve lines come from a seeded generator. The pick among several nonces, the offsets and the parts left out
of the nonce's hash are the toy's own. The quotient is taken modulo q, so it needs c - c' to be a unit there. The state
fixes the nonce itself and not only w1, so each pair on one nonce falls in the first case of Theorem 7.
The effect is known: Groot Bruinderink and Pessl, eprint.iacr.org/2018/355.
Controls: fresh nonces; the same copies with the request in the hash of the nonce; no copy.
"""
from collections import Counter
from copy import deepcopy
from itertools import combinations

import numpy as np

from _mldsa65 import *


def two_signatures(key, rng, same):
    while True:
        y, got = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N)), []
        for i in range(40):
            message = b"approved %d" % rng.integers(1 << 40)
            nonce = y if same else rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
            sig = stock_attempt(key, message_hash(key.pk, message), nonce)
            if sig:
                assert verify(key.pk, message, sig)
                got.append(sig)
            elif same and i >= 3 and not got:
                break
            if len(got) == 2:
                return got


def play(seed, same):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    (c1, z1, _), (c2, z2, _) = map(sig_decode, two_signatures(key, rng, same))
    s1 = divide(z1 - z2, sample_in_ball(c1) - sample_in_ball(c2))
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)


for seed in range(5):
    report("event", f"one nonce, seed {seed}: s1 found and a fresh message signed", play(seed, True))
for seed in range(5):
    report("control", f"fresh nonces, seed {seed}", play(seed, False))

rng = np.random.default_rng(99)
key, tried, passed, again = Key(rng), 0, 0, 0
while passed < 200:
    y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
    tried += 1
    if stock_attempt(key, rng.bytes(64), y):
        passed += 1
        again += sum(stock_attempt(key, rng.bytes(64), y) is not None for _ in range(5))
print(f"a fresh nonce passes with rate {passed / tried:.3f} ({passed} of {tried})")
print(f"a nonce that passed once passes another challenge with rate {again / (5 * passed):.3f} ({again} of {5 * passed})")


# Copies of a state that is ready before the request.
def expand_mask(seed, start):
    """Algorithm 34."""
    return np.array([GAMMA1 - unpack(shake256(seed + (start + r).to_bytes(2, "little"), 640), 20) for r in range(L)])


def offset(label):
    """One of a public list of offsets, each of which moves two coefficients of the nonce by one unit."""
    b, o = shake256(b"offset" + label, 6), np.zeros((L, N), dtype=np.int64)
    o[b[0] % 2, b[1]], o[2 + b[2] % 3, b[3]] = 1 - 2 * (b[4] & 1), 1 - 2 * (b[5] & 1)
    return o


class Signer:
    """Draws its bytes before the request and spends them on one attempt. They fix one nonce, or several among which a
    secret hash of the message picks. If shifted, the offset that the request names is added. The hash of the nonce
    takes the parts of the request that hashed lists, where FIPS 204's takes the message."""

    def __init__(self, key, secret, rnd, hashed=(), points=1, shifted=False):
        self.key, self.secret, self.rnd = key, secret, rnd
        self.hashed, self.points, self.shifted = hashed, points, shifted

    def attempt(self, message, label, new_bytes):
        mu = message_hash(self.key.pk, message)
        rnd, self.rnd = self.rnd, new_bytes
        parts = {"message": mu, "offset": label}
        seed = shake256(self.secret + rnd + b"".join(parts[name] for name in self.hashed), 64)
        place = shake256(self.secret + mu, 1)[0] % self.points
        return stock_attempt(self.key, mu, expand_mask(seed, L * place) + (offset(label) if self.shifted else 0))


def published(state, rng, requests, wanted, copied, one_message):
    """Makes requests until enough have passed. With copies each attempt starts from state."""
    seen = []
    for _ in range(requests):
        number, label, new_bytes = rng.integers(1 << 40), rng.bytes(8), rng.bytes(32)
        message = b"approved %d" % (0 if one_message else number)
        sig = (deepcopy(state) if copied else state).attempt(message, label, new_bytes)
        if sig:
            assert verify(state.key.pk, message, sig)
            seen.append((label, sig))
        if len(seen) == wanted:
            break
    return seen


def attack(seen, shifted):
    """Public data alone: the first pair whose quotient is short and exact over the integers."""
    for (label1, sig1), (label2, sig2) in combinations(seen, 2):
        (c1, z1, _), (c2, z2, _) = sig_decode(sig1), sig_decode(sig2)
        top = z1 - z2 - (offset(label1) - offset(label2) if shifted else 0)
        bottom = sample_in_ball(c1) - sample_in_ball(c2)
        s1 = divide(top, bottom)
        if s1 is not None and np.abs(s1).max() <= ETA and (zmul(bottom, s1) == top).all():
            return s1
    return None


def first_repeat(pk, seen):
    """The number of the first signature whose w1, as the verifier forms it, came before. 0 if there is none."""
    A, t1, values = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), set()
    for number, (_, sig) in enumerate(seen, 1):
        ct, z, h = sig_decode(sig)
        values.add(use_hint(h, apply(A, z) - mul(sample_in_ball(ct), t1 << D)).tobytes())
        if len(values) < number:
            return number
    return 0


def sessions(kind, text, count, requests, wanted, copied=True, one_message=False, **form):
    """Counts the sessions in which enough requests passed, and those among them that gave s1 and a forgery."""
    rng, full, won, repeats = np.random.default_rng(count + wanted), 0, 0, Counter()
    for i in range(count):
        if i % (count // 5) == 0:
            key, secret = Key(rng), rng.bytes(32)
        seen = published(Signer(key, secret, rng.bytes(32), **form), rng, requests, wanted, copied, one_message)
        if len(seen) == wanted:
            s1 = attack(seen, form.get("shifted"))
            full += 1
            won += s1 is not None and bool((s1 == key.s1).all()) and forges(key.pk, s1, rng)
            repeats[first_repeat(key.pk, seen)] += 1
    assert full and won in (0, full)
    same = ", ".join(f"pass {at} in {n}" if at else f"none in {n}" for at, n in sorted(repeats.items()))
    counts = f"{wanted} passed in {full} of {count} sessions (first repeat of w1: {same}), s1 and a forgery in {won}"
    report(kind, f"{text}: {counts}", won)
    return full / count


square = (passed / tried) ** 2
print(f"five keys in each line below; the square of the fresh rate is {square:.3f}")
assert sessions("event", "one copy, two messages", 500, 2, 2) > square
sessions("control", "one copy, two messages, each in the hash", 500, 2, 2, hashed=["message"])
sessions("control", "no copy, two messages", 500, 2, 2, copied=False)
for points, count, most in ((2, 150, 12), (8, 20, 200)):
    size = dict(count=count, requests=most, wanted=points + 1, points=points)
    sessions("event", f"{points} nonces, copies for up to {most} messages", **size)
    sessions("control", f"{points} nonces for each message, by the hash", **size, hashed=["message"])
    sessions("control", f"no copy, so {points} nonces for each attempt", **size, copied=False)
assert sessions("event", "named offsets, one copy, two messages", 500, 2, 2, shifted=True) > square
sessions("control", "the same with each message in the hash", 500, 2, 2, shifted=True, hashed=["message"])
sessions("control", "named offsets, no copy, two messages", 500, 2, 2, shifted=True, copied=False)
twice = dict(count=500, requests=2, wanted=2, shifted=True, one_message=True)
sessions("event", "named offsets, one copy, one message in the hash, asked twice", **twice, hashed=["message"])
sessions("control", "the same with the offset in the hash too", **twice, hashed=["message", "offset"])

# With x = z - z' - (c - c')s1 - (o - o') for offsets o and o', A x = (c - c')(s2 - t0) + (u - w0) - (u' - w0'). Here u
# is the error of a hint, at most 2 gamma2 + 1, and w0 the low part of w, at most gamma2. On one w1 no low part enters.
hints, low, shift = 2 * (2 * GAMMA2 + 1), 2 * GAMMA2, 2 * TAU * (ETA + (1 << D - 1))
print(f"second bound for MSIS: {hints + shift:,} on one w1, {hints + low + shift:,} under a known offset")
