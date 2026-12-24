#!/usr/bin/env python3
"""What rejected attempts show without the masks: the identity finds the wraps, and the wraps give the key.

Use: python3 unmasked.py
"""
import itertools
import numpy as np

Q, G2, BETA, TAU, CENTRE, SHIFT = 8380417, 261888, 196, 49, 8380417 // 16, 261880
rng = np.random.default_rng(2)

def mul(a, b):
    """The product in Z_q[X]/(X^256 + 1), on Python integers."""
    full = np.convolve(a.astype(object), b.astype(object))
    return np.array([(full[i] - (full[i + 256] if i < 255 else 0)) % Q for i in range(256)], dtype=np.int64)
apply = lambda A, v: np.array([sum(mul(A[i][j], v[j] % Q) for j in range(5)) % Q for i in range(6)])
scale = lambda c, v: np.array([mul(c % Q, p % Q) for p in v])
def challenge():
    c = np.zeros(256, dtype=np.int64)
    c[rng.choice(256, TAU, replace=False)] = rng.choice([-1, 1], TAU)
    return c

# Part 1. One attempt in which a coefficient of psi wrapped: which guesses make the two sides equal?
A = rng.integers(0, Q, (6, 5, 256))
s1, s2 = rng.integers(-4, 5, (5, 256)), rng.integers(-4, 5, (6, 256))
t = (apply(A, s1) + s2) % Q
def attempt(masked):
    c, xi = challenge(), rng.integers(0, Q, (5, 256))
    cs1 = (scale(c, s1) + Q // 2) % Q - Q // 2
    j = int(np.argmax(cs1[0]))
    xi[0, j], xi[1, 0] = Q - 1, 700          # the first wraps, and the second lies in the arc without a wrap
    m = rng.integers(-288, 288, (5, 256)) * masked
    m2 = rng.integers(-9, 9, (6, 256)) * masked
    w = (apply(A, xi // 8 - CENTRE - m) + m2) % Q
    u = rng.integers(0, 16, (6, 256))
    whole = 16 * ((w + SHIFT) % Q) + u
    w1, psi, psi2 = whole // Q, (xi + 8 * cs1) % Q, (whole - 16 * scale(c, s2)) % Q
    right = (2 * G2 * w1 + (psi2 + w1) // 16 - SHIFT) % Q
    arc = [(i, k) for i in range(5) for k in range(256) if not 8 * BETA <= psi[i, k] < Q - 8 * BETA]
    zeros = {}
    for guess in itertools.product([0, 1], repeat=len(arc)):
        lifted = psi.copy()
        for g, (i, k) in zip(guess, arc):
            lifted[i, k] += g * (Q if psi[i, k] < Q // 2 else -Q)
        gap = (apply(A, lifted // 8 - CENTRE) - scale(c, t) - right) % Q
        true = all(g == (not 0 <= xi[i, k] + 8 * cs1[i, k] < Q) for g, (i, k) in zip(guess, arc))
        zeros[guess] = (true, int(np.count_nonzero(gap == 0)), bool(np.mean(gap == (apply(A, m) - m2) % Q) > 0.99))
    return zeros
for masked in (0, 1):
    z = attempt(masked)
    good, bad = [v for v in z.values() if v[0]], [v for v in z.values() if not v[0]]
    print("masks" if masked else "no masks", "| right guess: zeros", good[0][1], "of 1536, equals A m - m':", good[0][2],
          "| wrong guesses: most zeros", max(v[1] for v in bad))

# Part 2. Least squares on the wraps of one polynomial of s1. A coefficient in the arc wraps upward with chance
# max(x, 0)/(2 beta) and downward with chance max(-x, 0)/(2 beta), for x its coefficient of c s1.
def recover(attempts, shuffle):
    s = rng.integers(-4, 5, 256)
    seen, total = rng.binomial(attempts * 256, 16 * BETA / Q), np.zeros(256)
    for start in range(0, seen, 1 << 16):
        n = min(1 << 16, seen - start)
        pos = np.argpartition(rng.random((n, 256), dtype=np.float32), TAU, axis=1)[:, :TAU]
        sign = rng.choice(np.array([-1, 1], dtype=np.int8), (n, TAU))
        x, a, low = (sign * s[pos]).sum(1), rng.integers(0, 8 * BETA, n), rng.random(n) < 0.5
        y = np.where(low, 8 * x > a, 0) - np.where(low, 0, -8 * x > a)
        y = rng.permutation(y) if shuffle else y
        hit = y != 0
        np.add.at(total, pos[hit], sign[hit] * y[hit, None])
    return int(np.count_nonzero(np.clip(np.rint(total * 2 * BETA * 256 / (TAU * seen)), -4, 4) == s))
for k in (20, 22, 24, 25):
    print(f"2^{k} attempts: {recover(1 << k, False)} of 256 coefficients right")
print(f"control, wraps shuffled, 2^24 attempts: {recover(1 << 24, True)} of 256")
