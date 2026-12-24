"""Unaided Moulin with a spare nonce that is reclaimed on the coordinator's word: one nonce answers two challenges.

Run: python3 attacks-moulin-unaided-reclaimed-nonce.py      (about a minute on four cores)
The idea: a request runs two attempts side by side, a leader and a follower. A signer sends both responses under locks,
each with a seed of its own. The leader's seed opens if it passes, and the follower's only if the leader is refused and
the follower passes. A signer does not see which opened. If the leader opened, the follower's nonce x can serve again.
The rule: a signer takes the nonce back only when it is shown its own seed of the leader.
The move, with the rule dropped: the follower opens, the coordinator says that the leader did, and the nonce serves a
later request until it opens again. If the nonce keeps its dither, z - z' = (c - c') s1. If it takes a fresh one, the
commitments and t give (c - c') s2 plus the difference of two dithers, and least squares averages over many such pairs.
Models: specs/moulin-signing.md, small set, with all signers but one corrupt, so that only the honest part of each sum
is kept. Real: widths, rounding of w, hash, verifier. Ideal: the nonce (normal), the scalar test (a coin with chance
0.59 e^theta) and the locks. Pick's offsets and filter are left out, so fewer openings fit the bound on hints.
Control: the same move under the rule. It shows that no nonce opens twice, and does not measure what single openings show.
"""
from multiprocessing import Pool

import numpy as np

from _mldsa65 import *

SIGMA, SCALE, DITHER = np.sqrt(472433829120), np.repeat([10, 40], [L, K])[:, None], np.repeat([11432, 1810], [L, K])[:, None]


class Signer:
    def __init__(self, key, rng, rule, fresh):
        self.key, self.rng, self.rule, self.fresh, self.spare = key, rng, rule, fresh, None
        self.s = np.concatenate([key.s1, key.s2])

    def dither(self):
        return self.rng.normal(0, DITHER, (L + K, N))

    def attempt(self, x, e, mu):
        """Gives the rounded commitment, c, the verdict, a seed and the locked response."""
        y = np.rint(x / SCALE + e).astype(np.int64)
        rounded = ((apply(self.key.A, y[:L]) + y[L:]) % Q * 2 ** 15 + Q) // (2 * Q) % 2 ** 14
        w1 = (rounded + 512) % 2 ** 14 // 1024
        ct, c = challenge(mu, w1)
        shift = SCALE * zmul(c, self.s)
        passes = self.rng.random() < 0.59 * np.exp(-(2 * (x * shift).sum() + (shift.astype(float) ** 2).sum()) / (2 * SIGMA ** 2))
        seed = self.rng.bytes(32)
        locked = (y[:L] + zmul(c, self.key.s1) + pad(seed)) % Q
        return dict(rounded=rounded, w1=w1, ct=ct, c=c, locked=locked, judge=x[0, 0]), passes, seed  # only the judge reads the last, to tell nonces apart

    def request(self, message):
        """Gives the public part of both attempts, and what the ideal locks open: a place and its seed, or nothing."""
        mu, new = message_hash(self.key.pk, message), lambda: (self.rng.normal(0, SIGMA, (L + K, N)), self.dither())
        follower, self.spare = self.spare or new(), None
        (first, one, seed), (second, two, seed2) = self.attempt(*new(), mu), self.attempt(*follower, mu)
        self.kept = follower, seed
        return (first, second), (0, seed) if one else (1, seed2) if two else None

    def reclaim(self, token):
        (x, e), seed = self.kept
        if self.rule and token != seed:
            return False
        self.spare, self.kept = (x, self.dither() if self.fresh else e), None
        return True


def pad(seed):
    return np.random.default_rng(list(seed)).integers(0, Q, (L, N))


def coordinator(signer, pairs, budget):
    """Lies after each opening of a follower. Gives pairs of openings on what it takes for one nonce, and counts."""
    found, last, count = [], None, dict(requests=0, signed=0, true=0, false=0)
    while len(found) < pairs and count["requests"] < budget:
        message = b"approved %d" % count["requests"]
        public, opened = signer.request(message)
        count["requests"] += 1
        if opened is None:
            last = None
            continue
        place, seed = opened
        shown = dict(public[place], z=centre(public[place]["locked"] - pad(seed)))
        sig = finish(signer.key.A, signer.key.t1, shown["w1"], shown["ct"], shown["c"], shown["z"])
        count["signed"] += bool(sig) and verify(signer.key.pk, message, sig)
        if place == 0:
            count["true"] += signer.reclaim(seed)
        elif last:
            found, last = found + [(last, shown)], None
        else:
            count["false"] += signer.reclaim(seed)
            last = shown
    return found, count


def at_once(seed, rule):
    rng = np.random.default_rng(seed)
    key = Key(rng)
    found, count = coordinator(Signer(key, rng, rule, False), 1, 200)
    (a, b), = found
    s1 = divide(a["z"] - b["z"], a["c"] - b["c"])
    text = f"{count['requests']} requests, {count['signed']} signatures, nonces taken back on a true word {count['true']}, on a false word {count['false']}"
    return bool((s1 == key.s1).all()) and forges(key.pk, s1, rng), text


def sums(job):
    """The sums of least squares over 64 pairs, at the complex roots."""
    number, rule = job
    found, count = coordinator(Signer(KEY, np.random.default_rng([7, number]), rule, True), 64, 10 ** 6)
    low = lambda o: (o["rounded"] * Q + 2 ** 13) // 2 ** 14 - apply(KEY.A, o["z"]) + mul(o["c"], KEY.t)  # the second part of the nonce plus c s2
    top, bottom = 0, 0
    for a, b in found:
        c = np.fft.fft((a["c"] - b["c"]) * TWIST)
        top, bottom = top + np.conj(c) * np.fft.fft(centre(low(a) - low(b)) * TWIST), bottom + np.abs(c) ** 2
    return top, bottom, count["requests"], sum(a["judge"] == b["judge"] for a, b in found)


KEY, TWIST = Key(np.random.default_rng(5)), np.exp(1j * np.pi * np.arange(N) / N)
if __name__ == "__main__":
    for kind, rule in (("event", False), ("control", True)):
        for seed in range(3):
            got, text = at_once(seed, rule)
            report(kind, f"dither kept, {'rule kept' if rule else 'rule dropped'}, seed {seed}: {text}", got)
    noise = np.sqrt(2 * (1810 ** 2 + (Q / 2 ** 14) ** 2 / 12))
    with Pool(4) as pool:
        for rule, sizes in ((False, (1, 4, 16)), (True, (16,))):
            parts = pool.map(sums, [(number, rule) for number in range(16)])
            for size in sizes:
                top, bottom, requests, same = map(sum, zip(*parts[:size]))
                s2 = (np.fft.ifft(top / bottom) / TWIST).real
                error, slope = np.sqrt(np.mean((s2 - KEY.s2) ** 2)), (s2 * KEY.s2).sum() / (KEY.s2 ** 2).sum()
                text = f"{64 * size} pairs in {requests} requests, {same} of them on one nonce, error {error:.1f} a coefficient of s2"
                if rule:
                    report("control", f"fresh dither, rule kept: {text}", same, ("a nonce opened twice", "no nonce opened twice"))
                else:
                    print(f"count   | fresh dither, rule dropped: {text} ({noise:.0f} / sqrt(98 n) = {noise / np.sqrt(98 * 64 * size):.1f}), "
                          f"share of s2 in the estimate {slope:.2f} +- {error / np.sqrt((KEY.s2 ** 2).sum()):.2f}")
            if not rule:
                need = noise ** 2 / 98 / 0.125 ** 2
                print(f"scaled  | an error of 1/8, at which rounding gives s2, takes 2^{np.log2(need):.1f} pairs in 2^{np.log2(need * requests / 1024):.1f} requests")
