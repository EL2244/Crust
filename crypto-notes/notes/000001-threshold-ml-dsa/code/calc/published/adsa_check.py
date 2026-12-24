"""A model of section 5.1 of the web draft ML-ADSA, version 1.0, at ML-DSA-87: the round messages show each signer's one-time key.

Run: python3 adsa_check.py [SEED]
One honest combine of three signers runs on keys made here. A reader of the published t_i, w_i and z_i solves for each s1_i and s2_i,
and signs a new message under the summed key.
Keys and nonces are random draws in place of the PRF. Nonces lie in [-12 beta, 12 beta], the range on page 37 of the draft's site (the norm budget), and the solve works for any range.
"""
import sys

import numpy as np

from _opened import D, GAMMA2, Q, Stock, centred, high, make_hint, mul, power2round

ml = Stock(87, int(sys.argv[1]) if len(sys.argv) > 1 else 1)
SIGNERS, MESSAGE, WIDTH = 3, b"honest message", 12 * ml.beta

s1 = [ml.short(ml.l, ml.eta) for _ in range(SIGNERS)]
s2 = [ml.short(ml.k, ml.eta) for _ in range(SIGNERS)]
t = [(ml.image(a) + b) % Q for a, b in zip(s1, s2)]
t1, t0 = power2round(sum(t))

# Attempts, until one passes.
while True:
    y = [ml.short(ml.l, WIDTH) for _ in range(SIGNERS)]
    w = [ml.image(v) for v in y]  # step 1
    hashed = ml.challenge(t1, MESSAGE, sum(w))  # step 2
    c = ml.ball(hashed)
    z = [(a + mul(c, b)) % Q for a, b in zip(y, s1)]  # step 3
    rr2 = ml.image(sum(z)) - mul(c, t1 << D)  # step 4
    aggregate = (hashed, sum(z) % Q, make_hint(-mul(c, t0), rr2))
    if ml.verify(t1, MESSAGE, aggregate):
        break
print("honest aggregate verifies: True")
moved = ml.verify(t1, b"new message", aggregate)
print(f"control, the honest aggregate on the new message verifies: {moved}")
assert not moved


def reader(label, seen, expected):
    """Reads A, c, each t_i and z_i, and one vector in the place of each w_i. The keys are used only to judge the result."""
    found1 = [ml.read_s1(seen[i], c, z[i]) for i in range(SIGNERS)]
    found2 = [centred(t[i] - ml.image(found1[i])) for i in range(SIGNERS)]
    equal = sum(np.array_equal(found1[i], s1[i]) and np.array_equal(found2[i], s2[i]) for i in range(SIGNERS))
    signs = ml.signs(sum(found1), t1, b"new message")
    print(f"{label}: keys recovered: {equal} of {SIGNERS}, max |coefficient|: {np.abs(found1).max()}, signs a new message under pk*: {signs}")
    assert (equal, signs) == ((SIGNERS, True) if expected else (0, False)), label


reader("published w_i", w, True)
reader("control, high bits of w_i only", [high(v) * 2 * GAMMA2 for v in w], False)
reader("control, w_i of unrelated nonces", [ml.image(ml.short(ml.l, WIDTH)) for _ in range(SIGNERS)], False)
