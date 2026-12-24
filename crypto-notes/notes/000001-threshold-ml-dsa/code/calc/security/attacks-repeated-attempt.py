"""Helped Moulin in four rounds: a list of attempts that names one attempt twice spends one nonce on two challenges.

Run: python3 attacks-repeated-attempt.py

The steps are those of Algorithm 2 in specs/moulin-helped.md, at the level of the sums that the coordinator gets.
Left out: the signers' Fresh test asks that each entry of the list I is an unused attempt that is not void, and then
marks them all used, so the list I = (i, i) passes. The attack: the coordinator alone names I = (i, i), and replies
w^ for the first entry and w^ + e for the second. Both entries share the masks of the two checks, so it reports the
masked check values of the first entry for both. The verdicts pass, and both entries carry one cover. So the last sums
z1 = y + c1 s1 + cover and z2 = y + c2 s1 + cover give s1 = (z1 - z2) / (c1 - c2), whatever the test says. The mend:
Fresh also asks that I rises strictly.
Ideal: one polynomial of s1, uniform nonces, keys, masks and covers in F_q, true reports on v, a pick for each entry,
and a test whose bit each play sets for each entry. So the script gives no rate.
"""
import hashlib
import random

import numpy as np

Q, N, TAU = 8380417, 256, 49
ZETA = 1753  # a primitive 512th root of unity modulo Q, as in FIPS 204
W = np.array([[pow(ZETA, (2 * k + 1) * j % 512, Q) for j in range(N)] for k in range(N)], dtype=np.int64)
ntt = lambda a: W @ (np.array(a, dtype=np.int64) % Q) % Q  # the ring element at the 256 roots of X^256 + 1
inverse = lambda a: np.array([pow(int(x), -1, Q) for x in a], dtype=np.int64)


def challenge(message, reply):
    """A challenge with TAU signs, drawn from a hash of the message and the reply for its entry."""
    draw = random.Random(hashlib.sha3_256(message + reply.tobytes()).digest())
    c = [0] * N
    for place in draw.sample(range(N), TAU):
        c[place] = draw.choice((-1, 1))
    return ntt(c)


def fresh(attempts, unused, strict):
    if strict and any(a >= b for a, b in zip(attempts, attempts[1:])):
        return False
    if not attempts or not all(a in unused for a in attempts):
        return False
    unused.difference_update(attempts)
    return True


def run(attempts, strict, bits, lie, gen):
    signers = (1, 2)  # 2 of 3, with shares of degree 1 and nobody corrupt
    draw = lambda *shape: gen.integers(1, Q, shape)
    secret = ntt(gen.integers(-4, 5, N))
    slope = draw(N)
    share = {j: (secret + j * slope) % Q for j in signers}
    lagrange = {1: 2, 2: Q - 1}  # weights at 0 for the points 1 and 2
    nonce = {(j, a): draw(N) for j in signers for a in range(4)}  # each signer's part of each nonce
    w_hat, key_w, key = draw(4, N), draw(N), draw()  # the true w^ of each attempt, and the two MAC keys of the batch
    mask_w, mask, cover, verdict = draw(4), draw(4), draw(4, N), draw(4, 2)  # one-time values of each attempt
    unused = {j: set(range(4)) for j in signers}
    if not all(fresh(list(attempts), unused[j], strict) for j in signers):
        return "the signers refuse the list"
    message = b"one approved message"
    # Round 1 opens w^. A reply is what the coordinator reports, entry by entry.
    replies = [w_hat[a] for a in attempts]
    if lie:
        replies[1] = (replies[1] + 1) % Q
    c = [challenge(message, r) for r in replies]
    # Rounds 2 and 3 open each check value less its mask.
    o_w = [((key_w * (w_hat[a] - r) % Q).sum() - mask_w[a]) % Q for a, r in zip(attempts, replies)]
    o = [(key * (b - 1) - mask[a]) % Q for a, b in zip(attempts, bits)]
    if lie:
        o_w[1], o[1] = o_w[0], o[0]
    if any((verdict[a] * (mask_w[a] + x) % Q).any() for a, x in zip(attempts, o_w)):
        return "a verdict fails, and the signers send zeros"
    # Round 4: the responses under their covers.
    z = [(sum(nonce[j, a] + ce * share[j] % Q * lagrange[j] for j in signers) + cover[a] * (mask[a] + x)) % Q
         for a, ce, x in zip(attempts, c, o)]
    shown = sum(bool((ze == (sum(nonce[j, a] for j in signers) + ce * secret) % Q).all()) for a, ce, ze in zip(attempts, c, z))
    guess = (z[0] - z[1]) * inverse((c[0] - c[1]) % Q) % Q
    return f"{shown} of 2 responses show, " + ("the coordinator reads s1" if np.array_equal(guess, secret) else "s1 stays hidden")


gen = np.random.default_rng(5)
for attempts, strict, bits, lie in (((0, 1), True, (1, 0), False), ((0, 1), False, (1, 1), True), ((2, 2), False, (1, 1), True),
                                    ((2, 2), False, (1, 0), True), ((2, 2), False, (0, 1), True), ((3, 3), True, (1, 1), True)):
    test = "that I rises strictly" if strict else "each entry alone"
    print(f"I = {attempts}, Fresh tests {test}, bits {bits}, {'false' if lie else 'true'} replies: {run(attempts, strict, bits, lie, gen)}")
