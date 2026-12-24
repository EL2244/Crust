"""Two uses of a nonce made of three short parts give the key, if a corrupt signer searches for colliding factors.

Run: python3 randomness-binding-birthday.py
Models: two signers with no rejection. The honest nonce is y_1 + b_2 y_2 + b_3 y_3, with binding factors that hash the
honest commitments, the message and the corrupt signer's nonce. Each set of parts is used twice, on one approved message.
With factors of weight 49 the corrupt signer searches for two nonces of its own whose factors agree at one root of
X^256 + 1 modulo 7681. The two published signatures then show the honest piece at that root, and one such pair for each
of the 256 roots shows it whole. A set on which a use gives no signature is lost, and counted. With monomials the
search is for equal factors, and one pair serves.
Ideal parts: the corrupt signer gets a hash of the honest commitments and the signatures, and nothing else. Its nonce
is a fixed vector with a number added to one coefficient, and the hash to factors is a generator that is seeded with
that hash and read at the place of this number.
Controls: the same two uses with no search. The last lines give the count of parts that the searches ask for.
"""
from math import log2, pi, sqrt

import numpy as np

from _mldsa65 import *

P, SIGMA, BLOCK = 7681, 9000, 1024
g = next(x for x in range(2, P) if pow(x, 256, P) == P - 1)
POWER = np.array([pow(g, e, P) for e in range(512)])
AT = POWER[np.outer(2 * np.arange(N) + 1, np.arange(N)) % 512]  # AT[t] holds the powers of root t
BACK = POWER[-np.outer(np.arange(N), 2 * np.arange(N) + 1) % 512]
value = lambda a, t: (a % P * AT[t]).sum(-1) % P


def factors(tag, block, weight):
    """Both factors, for the numbers block * BLOCK + row."""
    rng = np.random.default_rng(list(shake256(tag + block.to_bytes(4, "little"), 32)))
    places = np.argpartition(rng.random((2, BLOCK, N), dtype=np.float32), weight, axis=2)[..., :weight]
    b = np.zeros((2, BLOCK, N), dtype=np.int64)
    np.put_along_axis(b, places, rng.integers(0, 2, places.shape) * 2 - 1, 2)
    return b


def colliding(tag, roots, weight):
    """The first two numbers whose factors agree at one of these roots, and this root. The later number counts the hashes."""
    keys, block = np.zeros((0, len(roots)), dtype=np.int64), 0
    while True:
        a, b = (np.rint(x.astype(float) @ AT[roots].T.astype(float)).astype(np.int64) % P for x in factors(tag, block, weight))
        keys, block = np.vstack([keys, a * P + b]), block + 1
        order = np.argsort(keys, axis=0, kind="stable")
        at, root = np.nonzero(np.diff(np.take_along_axis(keys, order, 0), axis=0) == 0)
        if len(at):
            j = np.argmin(order[at + 1, root])
            return int(order[at[j], root[j]]), int(order[at[j] + 1, root[j]]), roots[root[j]]


def two_uses(key, own, roots, weight, search, rng):
    """One set of parts. Gives the root, the hashes, and for each signature c and z less the corrupt signer's part."""
    mu = message_hash(key.pk, b"approved once")
    y = np.rint(rng.normal(0, SIGMA * (1 if weight > 1 else 5), (3, L, N))).astype(np.int64)
    tag = shake256(apply(key.A, y).tobytes() + mu, 32)
    first, second, root = colliding(tag, roots, weight) if search else (0, 1, roots[0])
    base, got = np.rint(rng.normal(0, 60000, (L, N))).astype(np.int64), []
    for number in (first, second):
        b, mine = factors(tag, number // BLOCK, weight)[:, number % BLOCK], base.copy()
        mine[0, 0] += number
        nonce = y[0] + zmul(b[0], y[1]) + zmul(b[1], y[2]) + mine
        w1 = high(apply(key.A, nonce))
        ct, c = challenge(mu, w1)
        if sig := finish(key.A, key.t1, w1, ct, c, nonce + zmul(c, key.s1)):
            got.append((c, sig_decode(sig)[1] - mine - zmul(c, own)))
    return root, second + 1, got


def keys(seed):
    rng = np.random.default_rng(seed)
    honest, own = rng.integers(-2, 3, (2, L, N))
    return rng, honest, own, Key(rng, s1=honest + own)


def by_roots(seed, search, any_root):
    rng, honest, own, key = keys(seed)
    values, sets, hashes = {}, 0, 0
    while len(values) < N:
        left = [t for t in range(N) if t not in values]
        t, spent, got = two_uses(key, own, left if any_root else left[:1], TAU, search, rng)
        sets, hashes = sets + 1, hashes + spent
        if len(got) == 2 and (d := int(value(got[0][0] - got[1][0], t))):
            values[t] = value(got[0][1] - got[1][1], t) * pow(d, -1, P) % P
    piece = centre((BACK @ np.array([values[t] for t in range(N)]) % P).T * pow(N, -1, P), P)
    return sets, hashes, bool((piece == honest).all()) and forges(key.pk, piece + own, rng)


def by_monomials(seed, search):
    """Distinct monomials differ at each root, so factors that agree at one root are equal."""
    rng, honest, own, key = keys(seed)
    sets, hashes, got = 0, 0, []
    while len(got) < 2 or (got[0][0] == got[1][0]).all():
        _, spent, got = two_uses(key, own, [0], 1, search, rng)
        sets, hashes = sets + 1, hashes + spent
    piece = divide(got[0][1] - got[1][1], got[0][0] - got[1][0])
    return sets, hashes, bool((piece == honest).all()) and forges(key.pk, piece + own, rng)


for seed in (0, 1):
    sets, hashes, got = by_roots(seed, True, False)
    report("event", f"weight 49, one root for each search, seed {seed}: {sets} sets, 2^{log2(hashes):.1f} hashes, piece and forgery", got)
sets, hashes, got = by_roots(2, True, True)
report("event", f"weight 49, any open root: {sets} sets, 2^{log2(hashes):.1f} hashes, which is {hashes / P:.0f} times 7681, piece and forgery", got)
sets, _, got = by_roots(0, False, False)
report("control", f"weight 49, no search: {sets} sets", got)
runs = [by_monomials(seed, True) for seed in range(20)]
report("event", f"monomials, 20 keys: {sum(r[0] for r in runs)} sets, a mean of {sum(r[1] for r in runs) / 20:.0f} hashes, piece and forgery in each", all(r[2] for r in runs))
report("control", "monomials, 20 keys, no search", any(by_monomials(seed, False)[2] for seed in range(20)))

least = lambda cost: next(k for k in range(2, 99) if cost(k) >= 128)
any_root = sqrt(pi / 2) * sum(j**-0.5 for j in range(1, N + 1))
print(f"parts for 2^128 hashes: {least(lambda k: 8 + log2(P) * (k - 1) / 2)} at weight 49, {least(lambda k: 9 * (k - 1) / 2)} with monomials")
print(f"with the constant of a birthday search the factor is {sqrt(pi / 2) * N:.0f} on one root and {any_root:.0f} on any open root, where 20 parts take "
      f"2^{log2(any_root) + log2(P) * 19 / 2:.1f} hashes and 2^128 hashes need {least(lambda k: log2(any_root) + log2(P) * (k - 1) / 2)} parts")
