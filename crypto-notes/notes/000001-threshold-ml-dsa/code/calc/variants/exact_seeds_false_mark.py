"""The control on false marks of the exact signer on seeds (lean/ExactSeeds/Witness/RunsMarks.lean), at matrices from ExpandA.

Run: python3 exact_seeds_false_mark.py

Each trial takes a seed, a short key, a nonce with one coefficient at the cut and a gate for f corrupt holders. It counts the trials in which
the true reply at Low is not shut and decides the count, which is the premise of false_mark_releases. Controls: no such nonce has A y = 0,
and the standard refuses each response.
"""
import hashlib
import sys

import numpy as np

from _fips204 import BETA, G1, K, L, Q, centre, challenge, expand_a, high_bits, intt, mat, ntt, power2round, sample_in_ball

G, TRIALS, bad = 523776, 200, []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds: bad.append(name)


def draw(label, shape, size):      # values below size, from SHAKE256
    n = int(np.prod(shape))
    return (np.frombuffer(hashlib.shake_256(label.encode()).digest(8 * n), dtype="<u8") % size).astype(np.int64).reshape(shape)


def times(c, v): return centre(intt(ntt(c) * ntt(v) % Q))


def hints(w1, e, u): return (u < e) | (G + e + (w1 == 0) <= u)


def trial(f, n):
    R, name = (f + 1) * 1023, f"{f} {n}"
    A = expand_a(hashlib.shake_256(name.encode()).digest(32))
    s1, s2 = draw("s1 " + name, (L, 256), 9) - 4, draw("s2 " + name, (K, 256), 9) - 4
    t0 = power2round((intt(mat(A, ntt(s1))) + s2) % Q)[1]
    y = draw("y " + name, (L, 256), 2 * G1) - G1 + 1
    y[0, 0] = G1
    m = draw("m " + name, (f + 1, K, 256), 1024).sum(axis=0)
    w = intt(mat(A, ntt(y)))
    both = (4190208 - 16 * w) % Q
    both = np.where(both == Q - 1, -1, both)
    w1 = both % 16
    assert ((w1 == high_bits(w)) | (both == -1)).all()
    c = sample_in_ball(challenge(bytes(64), w1))
    V = ((both - w1) // 16 + times(c, s2) + m) % Q
    e = times(c, t0)
    lo, hi = hints(w1, e, np.maximum(V - R, 197)), hints(w1, e, np.minimum(V, G - 197))
    sure, doubt = (lo & hi).sum(), (lo ^ hi).sum()
    shut = bool(((V < 197) | (V > G - 197 + R)).any() or sure > 55)
    return (not shut) and sure + doubt <= 55, not w.any(), np.abs(centre(y + times(c, s1))).max() < G1 - BETA


for f in (1, 4, 8, 12):
    met, zero, short = (sum(x) for x in zip(*(trial(f, n) for n in range(TRIALS))))
    print(f"f = {f}: the premise holds in {met} of {TRIALS} trials")
    check(f"f = {f}: it holds in over a tenth", met * 10 > TRIALS)
    check(f"f = {f}: no trial has A y = 0 or a response that the standard takes", zero == 0 and short == 0)
sys.exit(bool(bad))
