"""Majority Moulin beside a build that drops one term of the product c s1: masked sums still show the share, and a hidden test only slows this.

Run: python3 randomness-moulin-majority-builds.py   (about a minute; needs numpy and cryptography)

A model on an ML-DSA-65 key at 3 of 3, with party 2 corrupt. Shares of z open only as one sum, so the masks cancel and are left out.
The challenge names one term c_i s1_j of the product, and the build of party 1 drops it. Nonces are Gaussian at the widths of the small set, and nothing is rejected.
1. No test. The coordinator knows w, c and t, and finds the one error for which A z - c t lies near w. It is the weighted share at place j.
2. A hidden test that the shares lie on one line, which shows one bit. Beside f shares the dropped term has nine values, and the cheater adds a guess of it to its term of the test.
   The test is taken in closed form on the dropped term. Both parts wait until all 1,280 places are known, so their counts are upper bounds.
The attacker wins if the verifier of the package cryptography takes a signature that it makes from the recovered s1.
"""
import os

os.environ.setdefault("OPENBLAS_NUM_THREADS", "1")
import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

import _mldsa65 as M

Q, WIDE, NEAR = M.Q, (69680, 17280), 110000


def forges(pk, s1, rng, message=b"never approved"):
    if np.abs(s1).max() > 4:
        return False
    A, t1, mu = M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, message)
    for _ in range(300):
        y = rng.integers(-M.GAMMA1 + 1, M.GAMMA1 + 1, (5, 256)) // 2
        ct, c = M.challenge(mu, M.high(M.apply(A, y)))
        if sig := M.finish(A, t1, M.high(M.apply(A, y)), ct, c, y + M.zmul(c, s1)):
            try:
                return MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message) is None
            except InvalidSignature:
                return False
    return False


def shared(rng):
    key = M.Key(rng)
    slope = rng.integers(0, Q, (5, 256))
    return key, {i: (key.s1 + i * slope) % Q for i in (1, 2, 3)}


def term(ct):
    """The challenge, the place of z that lacks a term, the place of s1 that the term reads, and its sign."""
    c = M.sample_in_ball(ct)
    at, i = int.from_bytes(ct[40:44], "little") % 1280, int(np.flatnonzero(c)[0])
    return c, divmod(at, 256), (at // 256, (at - i) % 256), int(c[i]) * (1 if at % 256 >= i else -1)


def masked_sums(seed, drops, most):
    """The responses until each place of the share has shown, the places that showed, and whether a forgery follows."""
    rng = np.random.default_rng(seed)
    key, share = shared(rng)
    weight, columns, near = M.lagrange([1, 2, 3], 0)[0], M.intt(key.A), np.arange(-NEAR, NEAR + 1)
    point, seen, tried, count = np.zeros((5, 256), np.int64), 0, set(), 0
    while len(tried) < 1280 and count < most:
        count += 1
        c, at, source, sign = term(rng.bytes(48))
        if source in tried:
            continue
        tried.add(source)
        y1, y2 = (np.rint(rng.normal(0, d, (n, 256))).astype(np.int64) for d, n in zip(WIDE, (5, 6)))
        w, z = (M.apply(key.A, y1) + y2) % Q, y1 + M.mul(c, key.s1)
        z[at] -= drops * weight * sign * share[1][source] % Q
        rest = (M.apply(key.A, z) - w - M.mul(c, key.t)) % Q                       # from here on only w, z, c and the public key are read
        column = np.roll(columns[0, at[0]], at[1]) * np.where(np.arange(256) < at[1], -1, 1) % Q
        k = int(np.flatnonzero(column)[0])
        error = (rest[0, k] + near) % Q * pow(int(column[k]), -1, Q) % Q
        for j in range(k + 1, k + 12):
            error = error[(rest[0, j % 256] - error * column[j % 256] + NEAR) % Q <= 2 * NEAR]
        if len(error) == 1 and error[0]:
            point[source], seen = -int(error[0]) * pow(weight * sign, -1, Q) % Q, seen + 1
    return count, seen, forges(key.pk, M.centre(M.interpolate([1, 2], [point, share[2]], 0)), rng)


def hidden_test(seed, holds_share, most):
    """The attempts until each coefficient of s1 is known, and whether a forgery follows."""
    rng = np.random.default_rng(seed)
    key, share = shared(rng)
    to_one, to_three = M.lagrange([0, 2], 1), M.lagrange([1, 2], 3)
    left, todo, count, passed = {(a, b): list(range(-4, 5)) for a in range(5) for b in range(256)}, 1280, 0, 0
    while todo and count < most:
        count += 1
        _, _, source, sign = term(rng.bytes(48))
        if len(left[source]) == 1:
            continue
        guess = left[source].pop(rng.integers(len(left[source])))
        own = int(share[2][source] if holds_share else rng.integers(Q))
        dropped = sign * (to_one[0] * guess + to_one[1] * own) % Q
        moved = dropped * to_three[0] * pow(to_three[1], -1, Q) % Q                # the cheater's change of its own point
        if (-to_three[0] * sign * int(share[1][source]) + to_three[1] * moved) % Q == 0:  # the test, which shows this bit alone
            left[source], passed = [guess], passed + 1
        todo -= len(left[source]) == 1
    return count, passed, forges(key.pk, np.array([x[0] for x in left.values()]).reshape(5, 256), rng)


word = lambda won: "a forgery" if won else "no forgery"
print("1. Masked sums with no test: responses, places of the share read, outcome")
for seed in (1, 2, 3):
    print("  one term dropped: %d responses, %d places, %s" % (*(r := masked_sums(seed, 1, 10**5))[:2], word(r[2])))
print("  control, equal builds: %d responses, %d places, %s" % (*(r := masked_sums(4, 0, 10**5))[:2], word(r[2])))
print("  mean count to meet all 1,280 places: %.0f" % sum(1280 / k for k in range(1, 1281)))
print("2. The hidden test: attempts, right guesses, outcome")
for seed in range(5):
    print("  beside f shares: %d attempts, %d right guesses, %s" % (*(r := hidden_test(seed, True, 10**5))[:2], word(r[2])))
print("  mean count of guesses for one place: %.1f" % (44 / 9))
print("  control, one share fewer: %d attempts, %d right guesses, %s" % (*(r := hidden_test(5, False, 10**5))[:2], word(r[2])))
