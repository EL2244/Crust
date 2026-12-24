"""A model of profile P2 of Kao's scheme (arXiv 2601.20917, version 6) at ML-DSA-65: the broadcast commitments show s1.

Run: python3 p2_check.py [SEED]
One honest session of 3 of 5 runs on a key made here (Algorithms 1 to 3), with each masked commitment W_i broadcast (section 3.6).
A reader adds the W_i, takes c and z from the signature, solves for s1 and signs a new message.
In profile P3+ the first computing party is handed this sum beside z (Definition 13), so it can take the same steps.
Masks are random draws in place of the PRF, and the test on low bits and the hint are computed in the clear in place of the MPC.
The hash commitments of round 1 and the shares of s2 are left out.
"""
import sys

import numpy as np

from _opened import GAMMA1, GAMMA2, N, Q, Stock, decompose, high, make_hint, mul, power2round

ml = Stock(65, int(sys.argv[1]) if len(sys.argv) > 1 else 1)
T, SIGNERS, MESSAGE = 3, [1, 2, 4], b"honest message"


def share(secret):
    """A polynomial of degree T - 1 with the secret at 0."""
    return [secret % Q] + [ml.rng.integers(0, Q, secret.shape) for _ in range(T - 1)]


def at(f, x):
    return sum(x**e * f[e] for e in range(T)) % Q


def lagrange(i):
    weight = 1
    for j in SIGNERS:
        if j != i:
            weight = weight * j * pow(j - i, -1, Q) % Q
    return weight


# The dealer's key and the shares of s1.
s1, s2 = ml.short(ml.l, ml.eta), ml.short(ml.k, ml.eta)
t1, t0 = power2round(ml.image(s1) + s2)
key = share(s1)

# Attempts, until one passes.
while True:
    dealt = {i: share(ml.short(ml.l, GAMMA1 // len(SIGNERS))) for i in SIGNERS}
    y = {j: sum(at(dealt[i], j) for i in SIGNERS) % Q for j in SIGNERS}
    pair = {(a, b): ml.rng.integers(0, Q, (ml.k, N)) for a in SIGNERS for b in SIGNERS if a < b}
    mask = {i: sum(pair[i, j] for j in SIGNERS if j > i) - sum(pair[j, i] for j in SIGNERS if j < i) for i in SIGNERS}
    broadcast = {i: (lagrange(i) * ml.image(y[i]) + mask[i]) % Q for i in SIGNERS}
    w = sum(broadcast.values()) % Q
    hashed = ml.challenge(t1, MESSAGE, w)
    c = ml.ball(hashed)
    z = sum(lagrange(i) * ((y[i] + mul(c, at(key, i))) % Q) for i in SIGNERS) % Q
    cs2, ct0 = mul(c, s2), mul(c, t0)
    if np.abs(decompose(w - cs2)[1]).max() >= GAMMA2 - ml.beta:
        continue
    signature = (hashed, z, make_hint(-ct0, w - cs2 + ct0))
    if ml.verify(t1, MESSAGE, signature):
        break
print("honest signature verifies: True")
moved = ml.verify(t1, b"new message", signature)
print(f"control, the honest signature on the new message verifies: {moved}")
assert not moved


def reader(label, seen, expected):
    """Reads A, t1, the signature and one vector in the place of w. The key is used only to judge the result."""
    found = ml.read_s1(seen, ml.ball(signature[0]), signature[1])
    equal, signs = np.array_equal(found, s1), ml.signs(found, t1, b"new message")
    print(f"{label}: s1 recovered: {equal}, max |coefficient|: {np.abs(found).max()}, signs a new message: {signs}")
    assert equal == signs == expected, label


total = sum(broadcast.values()) % Q
reader("sum of the W_i", total, True)
reader("control, high bits of the sum only", high(total) * 2 * GAMMA2, False)
reader("control, the sum with one pair's mask left in", total + pair[SIGNERS[0], SIGNERS[1]], False)
