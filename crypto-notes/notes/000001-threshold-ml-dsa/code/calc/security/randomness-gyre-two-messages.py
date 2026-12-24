"""Gyre: one prepared attempt that meets two messages gives the key.

Run: python3 randomness-gyre-two-messages.py
Models: steps A.5 to A.7 of specs/gyre.md, with the masks, windows and test of A.1. The box is ideal: a shared value
stays hidden until a step opens it, and each opening is true. The rule that is dropped: a prepared attempt takes one
message. A party sees c and psi of both runs, passed or not. An outsider sees signatures alone, and needs an attempt
that passes on both messages. Each attack reads only these values and the public key. Each guess is compared with s1,
and the first guess of a line also signs a new message.
Control: the same move under the rule, where the second message gets an attempt of its own.
"""
import numpy as np

from _mldsa65 import *

Y0, V0 = 523776, 261880


class Attempt:
    def __init__(self, key, rng, one_message):
        small = lambda rows: 3 * rng.integers(-1, 2, (rows, N)) + rng.integers(-1, 2, (rows, N))
        self.key, self.one_message, self.taken = key, one_message, False
        self.xi, R = rng.integers(0, Q, (L, N)), rng.integers(0, Q, (K, N))
        self.m, m2 = small(L) + 9 * rng.integers(0, 64, (L, N)) - 284, small(K) + 9 * rng.integers(0, 2, (K, N)) - 5
        u = rng.integers(0, 16, (K, N))
        self.x = (16 * (apply(key.A, self.xi // 8 - Y0 - self.m) + m2 + V0) + u) % Q
        D = (self.x - R) % Q
        self.w1 = (u - R + (R >= (Q - D) // 256 * 256) - D) % 16  # E - D modulo 16, with E as in A.6

    def finish(self, message):
        """What A.7 opens: the challenge, psi and, on a pass, the signature. None if the attempt refuses the message."""
        if self.taken and self.one_message:
            return None
        self.taken, key = True, self.key
        ct, c = challenge(message_hash(key.pk, message), self.w1)
        psi, psi2 = (self.xi + 8 * zmul(c, key.s1)) % Q, (self.x - 16 * zmul(c, key.s2)) % Q
        v, ct0 = (psi2 + self.w1) // 16 - V0, centre(mul(c, key.t0))
        hints = ((v + 9 + ct0 > GAMMA2) | (v - 8 + ct0 <= -GAMMA2)).sum()
        passed = 8 * BETA <= psi.min() and psi.max() < Q - 8 * BETA and -261683 <= v.min() and v.max() <= 261682 and hints <= OMEGA
        sig = finish(key.A, key.t1, self.w1, ct, c, psi // 8 - Y0 - self.m) if passed else None
        assert not passed or verify(key.pk, message, sig)
        return c, psi, sig


def two_messages(key, rng, one_message, j):
    a = Attempt(key, rng, one_message)
    return a.finish(b"one %d" % j), a.finish(b"two %d" % j) or Attempt(key, rng, one_message).finish(b"two %d" % j)


def party(first, second):
    (c, psi, _), (c2, psi2, _) = first, second
    return divide(psi - psi2, 8 * (c - c2))


def outsider(first, second):
    (ct, z, _), (ct2, z2, _) = sig_decode(first), sig_decode(second)
    return divide(z - z2, sample_in_ball(ct) - sample_in_ball(ct2))


rng = np.random.default_rng(3)
key = Key(rng)
true = lambda guess: guess is not None and bool((guess == key.s1).all())
for kind, one_message, tries in (("event", False, 5000), ("control", True, 1000)):
    runs = [two_messages(key, rng, one_message, j) for j in range(tries)]
    form = "two attempts" if one_message else "one attempt"
    for name, wanted in (("both runs pass", 2), ("one run passes", 1), ("no run passes", 0)):
        some = [party(a, b) for a, b in runs if (a[2] is not None) + (b[2] is not None) == wanted]
        right = sum(map(true, some))
        report(kind, f"a party's view, {form}, {name}: s1 in {right} of {len(some)}; forgery from the first", forges(key.pk, some[0], rng))
        assert right == (0 if one_message else len(some))
    pairs = [outsider(a[2], b[2]) for a, b in runs if a[2] and b[2]]
    right = sum(map(true, pairs))
    report(kind, f"two signatures, {form}: s1 in {right} of {len(pairs)} pairs; forgery from the first", forges(key.pk, pairs[0], rng))
    assert right == (0 if one_message else len(pairs))
    one = sum(a[2] is not None for a, _ in runs)
    print(f"{form}: of {tries} tries {one} pass on the first message ({one / tries:.3f}) and {len(pairs)} on both ({len(pairs) / tries:.3f})")
