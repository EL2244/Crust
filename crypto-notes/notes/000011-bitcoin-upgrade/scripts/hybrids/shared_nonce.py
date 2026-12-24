#!/usr/bin/env python3
"""A faulty signer uses one nonce for both Schnorr parts of a hybrid (Chapter 5, Appendix D).

Each part publishes a challenge e and s = k + e * d modulo its group's order, for a nonce k and a key d. As in
BIP 340, each part may first negate k. With a shared k, the pair is one such equation modulo the product of
the orders, with a short nonce. This is Boneh and Venkatesan's hidden number problem (1996), and the usual
recovery for short nonces applies, as it did to PuTTY (CVE-2024-31497).

Only those equations matter, so the script draws the challenges at random and needs no group.
"""

import random
from fractions import Fraction
from itertools import product

rng = random.Random(1)
ORDERS = (  # of P-521 and secp256k1
    2**521 - 0x5AE79787C40D069948033FEB708F65A2FC44A36477663B851449048E16EC79BF7,
    2**256 - 0x14551231950B75FC4402DA1732FC9BEBF,
)
N1, N2 = ORDERS
N = N1 * N2
TRIALS = 20


def sign(keys, challenge_bits, shared):
    """One (e, s) for each part. Taken alone, either part's nonce is uniform."""
    first = rng.randrange(N1)
    nonces = first, first % N2 if shared else rng.randrange(N2)
    challenges = rng.getrandbits(challenge_bits) % N1, rng.getrandbits(256) % N2
    return [(e, (rng.choice((1, -1)) * k + e * d) % n) for k, e, d, n in zip(nonces, challenges, keys, ORDERS)]


def join(a, b):
    """The number modulo N that is a modulo N1 and b modulo N2."""
    return (a + N1 * ((b - a) * pow(N1, -1, N2) % N2)) % N


def dot(u, v):
    return sum(a * b for a, b in zip(u, v))


def minus(u, c, v):
    return [a - c * b for a, b in zip(u, v)]


def lll(b):
    """The textbook LLL algorithm, in integers."""
    n = len(b)
    d, mu = [1] * (n + 1), [[0] * n for _ in b]
    for i in range(n):
        for j in range(i + 1):
            u = dot(b[i], b[j])
            for m in range(j):
                u = (d[m + 1] * u - mu[i][m] * mu[j][m]) // d[m]
            mu[i][j] = u
        d[i + 1] = u
    k = 1
    while k < n:
        for j in reversed(range(k)):
            c = (2 * mu[k][j] + d[j + 1]) // (2 * d[j + 1])
            b[k] = minus(b[k], c, b[j])
            mu[k][: j + 1] = minus(mu[k], c, mu[j][:j] + [d[j + 1]])
        m = mu[k][k - 1]
        swapped = (d[k - 1] * d[k + 1] + m * m) // d[k]
        if 4 * swapped >= 3 * d[k]:
            k += 1
            continue
        b[k - 1], b[k] = b[k], b[k - 1]
        mu[k - 1][: k - 1], mu[k][: k - 1] = mu[k][: k - 1], mu[k - 1][: k - 1]
        for i in range(k + 1, n):
            old = mu[i][k]
            mu[i][k] = (d[k + 1] * mu[i][k - 1] - m * old) // d[k]
            mu[i][k - 1] = (swapped * old + m * mu[i][k]) // d[k + 1]
        d[k], k = swapped, max(k - 1, 1)
    return b


def remainder(target, basis):
    """What is left of the target after subtracting a nearby combination of the basis (Babai)."""
    orthogonal = []
    for v in basis:
        for w in orthogonal:
            v = minus(v, Fraction(dot(v, w), dot(w, w)), w)
        orthogonal.append(v)
    for v, w in zip(basis[::-1], orthogonal[::-1]):
        target = minus(target, round(Fraction(dot(target, w), dot(w, w))), v)
    return target


def candidates(signatures):
    """Pairs of keys that make every joined nonce short, for each guess of where the two negations differ."""
    count = len(signatures)
    for flips in product((1, -1), repeat=count):
        e = [join(one[0], f * two[0]) for (one, two), f in zip(signatures, flips)]
        s = [join(one[1], f * two[1]) for (one, two), f in zip(signatures, flips)]
        inverse = pow(e[0], -1, N)
        basis = [[x * inverse % N for x in e]] + [[N * (i == j) for j in range(count)] for i in range(1, count)]
        basis = lll(basis)
        nonces = remainder(s, basis)
        # Short challenges leave hundreds of solutions, along the first basis vector.
        steps = 4 * N1 // max(map(abs, basis[0]))
        for c in range(-steps, steps + 1):
            guess = minus(nonces, c, basis[0])
            if all(abs(k) < N1 for k in guess):
                key = (s[0] - guess[0]) * inverse
                yield key % N1, key % N2


def recovered(challenge_bits, shared):
    """Tries four signatures. Comparing with the keys stands for testing a candidate against the public keys."""
    keys = rng.randrange(N1), rng.randrange(N2)
    return keys in candidates([sign(keys, challenge_bits, shared) for _ in range(4)])


if __name__ == "__main__":
    print(f"A pair of responses has {N.bit_length()} bits, and a shared nonce has {N1.bit_length()}.")
    print(f"Trials, out of {TRIALS}, in which the signer's nonces leak both keys in four signatures:")
    for shared, bits in product((True, False), (521, 256)):
        wins = sum(recovered(bits, shared) for _ in range(TRIALS))
        assert wins == (TRIALS if shared else 0)
        print(f"  {'one nonce' if shared else 'independent nonces'}, {bits}-bit challenge in the first part: {wins}")
