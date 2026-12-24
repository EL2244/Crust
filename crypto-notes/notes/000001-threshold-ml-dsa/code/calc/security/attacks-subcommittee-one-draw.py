"""A small group that holds a lasting key loses it in one bad draw, and the forgery does not show who made it.

Run: python3 attacks-subcommittee-one-draw.py
Models: "A small subcommittee that rotates" in
ideas/chain/obstacles.md.
Of 301 parties 100 are corrupt. Each term a uniform draw seats 48 of them, any 32 of which
sign, so s1 is shared at degree 31 modulo q. A new group gets new shares of the same key.
Move 1. The attacker waits for a draw that seats 32 corrupt parties, interpolates s1 from their shares, and signs in
any later term. Control: a draw that seats 31, whose shares fit any other value of s1 as well.
Move 2. Two sets of holders with no common member each rebuild the key, here at degree 2 among six. On the same coins
they make the same bytes, so a judge that reads key, message and signature names the same set in both worlds.
This holds for sets that pool their shares, and no threshold session runs. Control: the second set lacks one share.
Ideal: the draw, and the hand-over, which a dealer makes. The verifier is that of the package cryptography.
"""
from fractions import Fraction
from math import comb, log2

import numpy as np

from _stock65 import *

ALL, CORRUPT, SEATS, NEEDED = 301, 100, 48, 32


def deal(rng, secret, points, degree):
    upper = rng.integers(0, Q, (degree, *secret.shape))
    out = {}
    for x in points:
        value = 0
        for a in upper[::-1]:
            value = (value + a) * x % Q
        out[x] = (value + secret) % Q
    return out


def rebuild(shares):
    return centre(interpolate(list(shares), list(shares.values()), 0))


def seated(rng, corrupt):
    """A group with this count of corrupt parties, which are the parties 1 to 100."""
    return [*(1 + rng.choice(CORRUPT, corrupt, replace=False)), *(1 + CORRUPT + rng.choice(ALL - CORRUPT, SEATS - corrupt, replace=False))]


def chance(least):
    return Fraction(sum(comb(CORRUPT, j) * comb(ALL - CORRUPT, SEATS - j) for j in range(least, SEATS + 1)), comb(ALL, SEATS))


rng, draws = np.random.default_rng(0), 2**27
counts = sum(np.bincount(rng.hypergeometric(CORRUPT, ALL - CORRUPT, SEATS, 2**22), minlength=SEATS + 1) for _ in range(draws >> 22))
for least in (24, 28, NEEDED):
    seen, mean = counts[least:].sum(), float(chance(least) * draws)
    print(f"draws that seat {least} or more corrupt parties: {seen:,} of 2^27, {mean:,.0f} by the count ({(seen - mean) / mean**0.5:+.1f} deviations), chance 2^{log2(chance(least)):.1f}")
    assert abs(seen - mean) < 4 * mean**0.5
for terms in (10, 20, 24):
    print(f"the key is lost within 2^{terms} terms with chance {1 - (1 - float(chance(NEEDED)))**2**terms:.4f}")

for seed in range(3):
    for kind, corrupt in (("event", NEEDED), ("control", NEEDED - 1)):
        rng = np.random.default_rng(seed)
        key = Key(rng)
        shares = deal(rng, key.s1, [int(x) for x in seated(rng, corrupt)], NEEDED - 1)
        kept = {x: share for x, share in shares.items() if x <= CORRUPT}
        later = deal(rng, key.s1, [int(x) for x in seated(rng, 16)], NEEDED - 1)
        assert (rebuild(dict(list(later.items())[-NEEDED:])) == key.s1).all()  # the next group serves the same key
        s1 = rebuild(kept)
        report(kind, f"move 1, seed {seed}: {corrupt} corrupt seats, s1 and a signature in a later term", bool((s1 == key.s1).all()) and forges(key.pk, s1, rng))
        if kind == "control":  # the value at zero and the kept shares fix one polynomial of degree 31 for each guess
            other = Key(rng).s1
            extra = interpolate([0, *kept], [other % Q, *kept.values()], ALL + 1)
            assert (rebuild({**kept, ALL + 1: extra}) == other).all()


def signature(pk, s1, coins):
    A, t1, mu, rng = expand_a(pk[:32]), unpack(pk[32:], 10).reshape(K, N), message_hash(pk, b"never approved"), np.random.default_rng(coins)
    for _ in range(200):
        y = rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
        w1 = high(apply(A, y))
        ct, c = challenge(mu, w1)
        sig = finish(A, t1, w1, ct, c, centre(y + mul(c, s1)))
        if sig:
            return sig


for seed in range(3):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    shares = deal(rng, key.s1, range(1, 7), 2)
    first = signature(key.pk, rebuild({x: shares[x] for x in (1, 2, 3)}), seed)
    assert verify(key.pk, b"never approved", first)
    for kind, members in (("event", (4, 5, 6)), ("control", (4, 5))):
        second = signature(key.pk, rebuild({x: shares[x] for x in members}), seed)
        assert second in (first, None)
        report(kind, f"move 2, seed {seed}: parties 1, 2, 3 and parties {', '.join(map(str, members))}", first == second, ("the same bytes", "no signature"))
