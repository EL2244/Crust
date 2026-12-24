#!/usr/bin/env python3
"""What happens when two signers with one seed choose different WOTS+C counters (Appendix J).

A one-time key in a stateless layer signs the same root each time it is used. With WOTS+C
it signs the digest of that root and a counter, and the verifier accepts any counter whose digest
has the right digit sum. Two counters are therefore two messages under one one-time key, and an
attacker can use them to sign a tree of their own. This is the grafting attack of Castelnovi,
Martinelli and Prest (ePrint 2018/102).

    python3 wots_counter.py
"""

from functools import cache
from hashlib import sha256
from itertools import count
import numpy as np

from search import Params, cost, heights, wots_trials

rng = np.random.default_rng(1)
SETS = [Params(41, 5, 32, 24, 386, 11, 81920, 111), Params(24, 3, 64, 20, 655, 10, 73728, 97)]  # from search.out


def signable(lowest, w, total):
    """The number of digit vectors with the given sum that are at least 'lowest' everywhere."""
    slack, poly = total - sum(lowest), np.ones(1)
    for m in lowest:
        poly = np.convolve(poly, np.ones(w - m))[: slack + 1]
    return poly[slack]


def codewords(n, w, chains, total):
    """n uniform digit vectors with the given sum."""
    found = []
    while len(found) < n:
        x = rng.integers(w, size=(100_000, chains))
        x[:, -1] = total - x[:, :-1].sum(1)
        found.extend(x[(0 <= x[:, -1]) & (x[:, -1] < w)])
    return np.array(found[:n])


def meeting(keys, n):
    """The probability that n signatures from each of two signers share a top-layer key."""
    used, p = np.arange(keys + 1) / keys, np.eye(keys + 1)[0]
    for _ in range(n):
        p = p * used + np.roll(p * (1 - used), 1)
    return 1 - p @ (1 - used) ** n


print("1. Full parameters. Counts are exact for each of 20,000 sampled pairs of digests.")
for p in SETS:
    name, (h, d, w, chains, total) = f"{cost(p)[0]:,} bytes", p[:5]
    keys, pairs = 2 ** heights(h, d)[-1], codewords(40_000, w, chains, total).reshape(-1, 2, chains)
    # The digits use 120 of the hash's 128 bits, and the verifier requires the other 8 to be zero.
    assert np.isclose(2.0**128 / signable([0] * chains, w, total), wots_trials(w, chains, total))
    work = np.array([128 - np.log2(signable(m, w, total)) for m in pairs.min(1)])
    n = next(n for n in count(1) if meeting(keys, n) >= 0.5)
    print(f"\n{name}: {keys} top-layer keys")
    print(
        f"  chance of sharing one: {meeting(keys, n - 1):.2f} after {n - 1} signatures each, {meeting(keys, n):.2f} after {n}"
    )
    print(
        "  log2 hashes to forge from one shared key: median %.1f (1st to 99th percentile %.1f to %.1f)"
        % tuple(np.percentile(work, [50, 1, 99]))
    )

# A small two-layer scheme with 48-bit digests. A randomized hash of the message picks a
# lower one-time key, whose public key is signed by one of the top keys.
W, CHAINS, TOTAL, HEIGHT = 16, 12, 90, 4


def H(*parts):
    return sha256(repr(parts).encode()).digest()[:16]


def digits(place, message, counter):
    x = [int(c, 16) for c in H("digest", place, message, counter).hex()[:CHAINS]]
    return x if sum(x) == TOTAL else None


def advance(place, values, start, stop):
    def chain(i, x):
        for step in range(start[i], stop[i]):
            x = H("chain", place, i, step, x)
        return x

    return [chain(i, x) for i, x in enumerate(values)]


def opened(seed, place, stop):
    return advance(place, [H(seed, place, i) for i in range(CHAINS)], [0] * CHAINS, stop)


def public(seed, place):
    return H("key", place, opened(seed, place, [W - 1] * CHAINS))


def top_key(message, r):
    return 2**HEIGHT + H("index", r, message)[0] % 2**HEIGHT


@cache
def node(seed, i):
    return public(seed, ("top", i)) if i >> HEIGHT else H("node", i, node(seed, 2 * i), node(seed, 2 * i + 1))


def wots_sign(seed, place, message, first):
    counter = next(c for c in count(first) if digits(place, message, c))
    return counter, opened(seed, place, digits(place, message, counter))


def recover(place, message, counter, values):
    x = digits(place, message, counter)
    return x and H("key", place, advance(place, values, x, [W - 1] * CHAINS))


def sign(seed, message, first):
    r = H("randomizer", seed, message)
    i = top_key(message, r)
    return (
        r,
        wots_sign(seed, ("low", i), message, first),
        wots_sign(seed, ("top", i), public(seed, ("low", i)), first),
        [node(seed, i >> z ^ 1) for z in range(HEIGHT)],
    )


def verify(root, message, signature):
    r, low, top, path = signature
    i = top_key(message, r)
    child = recover(("low", i), message, *low)
    x = child and recover(("top", i), child, *top)
    for sibling in path:
        x, i = x and H("node", i // 2, *((sibling, x) if i & 1 else (x, sibling))), i // 2
    return x == root


def forge(seen, message, limit=2**21):
    """Use only the top-layer signatures in 'seen' to certify a lower key of the attacker's."""
    known, paths = {}, {}
    for m, (r, low, (counter, values), path) in seen:
        i = top_key(m, r)
        new = list(zip(digits(("top", i), recover(("low", i), m, *low), counter), values))
        known[i], paths[i] = list(map(min, known.get(i, new), new)), path
    i = max(known, key=lambda i: signable([x for x, _ in known[i]], W, TOTAL))
    (lowest, values), child = zip(*known[i]), public("attacker", ("low", i))
    for counter in range(limit):
        x = digits(("top", i), child, counter)
        if x and all(a >= b for a, b in zip(x, lowest)):
            r = next(r for r in count() if top_key(message, r) == i)
            return (
                r,
                wots_sign("attacker", ("low", i), message, 0),
                (counter, advance(("top", i), values, lowest, x)),
                paths[i],
            )


print(
    "\n2. Grafting with 48-bit digests, 16 top-layer keys, ten signatures from each signer and at most 2^21 hashes"
)
for name, first in (("The second signer searches from 2^31", 2**31), ("Both take the least counter", 0)):
    forged = 0
    for seed in range(10):
        seen = [(m, sign(seed, m, first * (m % 2))) for m in range(20)]
        assert all(verify(node(seed, 1), m, s) and not verify(node(seed, 1), "theft", s) for m, s in seen)
        forgery = forge(seen, "theft")
        forged += bool(forgery) and verify(node(seed, 1), "theft", forgery)
    print(f"  {name}: {forged} of 10 keys forged")
