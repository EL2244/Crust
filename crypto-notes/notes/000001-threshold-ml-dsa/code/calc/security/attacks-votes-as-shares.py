"""Votes of one message as shares of a response of ML-DSA-65 (ideas/chain/commonware.md).

Run: python3 code/calc/run.py security/attacks-votes-as-shares.py
N = 3f + 1 validators hold Shamir shares modulo q, at degree 2f, of s1 and of one nonce y for each view. The high bits
of w = A y are public before the proposal. A vote on a block is y(i) + c s1(i), for the challenge c of this block. A
dealer makes the shares, and the first f validators are corrupt.
1. Split votes. A corrupt leader shows one block to f + 1 honest validators and another to the other f. The gain is a
   signature on a new message that OpenSSL's verifier takes. All sizes are those of ML-DSA-65.
2. The birthday search. The leader hashes blocks until two give one challenge, proposes one, and moves the response to
   the other. To bring this into reach, signer and verifier draw the challenge from the first b bits of the hash.
"""
from math import comb, log2, pi, sqrt

import numpy as np

import _mldsa65 as m
from _mldsa65 import GAMMA1, L, N, Q, TAU, report
from _stock_judge import stock_takes


class Committee:
    def __init__(self, f, seed):
        self.rng, self.f, self.places = np.random.default_rng(seed), f, list(range(1, 3 * f + 2))
        self.key = m.Key(self.rng)
        self.s1 = self.share(self.key.s1)

    def share(self, value):
        poly = [value % Q] + [self.rng.integers(0, Q, (L, N)) for _ in range(2 * self.f)]
        return {i: sum(a * pow(i, k, Q) % Q for k, a in enumerate(poly)) % Q for i in self.places}

    def prepare(self):
        """The nonce of the next view. Gives the public high bits."""
        y = self.rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
        self.y, self.w1, self.voted = self.share(y), m.high(m.apply(self.key.A, y)), set()
        return self.w1

    def vote(self, i, block):
        """An honest validator votes once in a view."""
        assert i not in self.voted
        self.voted.add(i)
        return (self.y[i] + m.mul(m.challenge(m.message_hash(self.key.pk, block), self.w1)[1], self.s1[i])) % Q


def split(f, views, two_blocks=True):
    """The coalition leads these views. Gives the number of shares of s1 that it holds, and whether it forges."""
    group = Committee(f, f)
    pk, corrupt, honest = group.key.pk, group.places[:f], group.places[f:]
    held = {i: group.s1[i] for i in corrupt}
    for view in range(views):
        w1 = group.prepare()
        blocks = [b"view %d, block %d" % (view, b * two_blocks) for b in (0, 1)]
        c = [m.challenge(m.message_hash(pk, b), w1)[1] for b in blocks]
        order = honest[view * f:] + honest[:view * f]
        second, first = order[:f], order[f:]
        points = {i: group.vote(i, blocks[0]) for i in first} | {i: (group.y[i] + m.mul(c[0], group.s1[i])) % Q for i in corrupt}
        for i in second:
            gap = m.interpolate(list(points), list(points.values()), i) - group.vote(i, blocks[1])
            if (part := m.divide(gap, c[0] - c[1])) is not None:
                held[i] = part % Q
    some = list(held)[:2 * f + 1]
    return len(held), stock_takes(pk, m.centre(m.interpolate(some, [held[i] for i in some], 0)))


def birthday(bits, seed, search=True):
    """Seven validators. The leader searches in each view, until the votes of a view give a signature. Gives the number of
    blocks hashed in each view, and whether the verifier takes the second block."""
    group, whole, hashed = Committee(2, seed), m.sample_in_ball, []
    cut = lambda ct: (int.from_bytes(ct[:8], "big") >> 64 - bits).to_bytes(8, "big")
    m.sample_in_ball = lambda ct: whole(cut(ct))
    try:
        while True:
            w1, seen, pk = group.prepare(), {}, group.key.pk
            start, tail = m.shake256(pk, 64) + b"\0\0", m.pack(w1, 4)
            for calls in range(1, 1 << 30):
                block = b"block %d" % calls
                ct = m.shake256(m.shake256(start + block, 64) + tail, 48)
                if (other := seen.setdefault(cut(ct), block)) != block or not search and calls == 2:
                    break
            other = other if search else b"block 1"
            hashed.append(calls)
            votes = {i: group.vote(i, other) for i in group.places[2:]}
            z = m.centre(m.interpolate(list(votes), list(votes.values()), 0))
            first, c = m.challenge(m.message_hash(pk, other), w1)
            if sig := m.finish(group.key.A, group.key.t1, w1, first, c, z):
                assert m.verify(pk, other, sig)
                return hashed, m.verify(pk, block, ct + sig[48:])
    finally:
        m.sample_in_ball = whole


words = ("forged", "nothing")
for f in (2, 3, 8):
    for kind, views, two, name in (("event", 2, True, "two views, two blocks in each"), ("control", 1, True, "one view, two blocks"),
                                   ("control", 2, False, "two views, one block in each")):
        count, got = split(f, views, two)
        report(kind, f"{3 * f + 1} validators, {name}: {count} shares held, {2 * f + 1} needed", got, words)
for bits in (20, 26, 32):
    runs = [birthday(bits, seed) for seed in range(40)]
    hashed = [x for r in runs for x in r[0]]
    mean, formula = log2(np.mean(hashed)), log2(sqrt(pi / 2 * 2 ** bits))
    report("event", f"2^{bits} challenges, each of 40 runs", all(r[1] for r in runs), words)
    print(f"        {len(hashed)} views, 2^{mean:.1f} blocks in the mean of a view, sqrt(pi B / 2) = 2^{formula:.1f} for B challenges")
    assert abs(mean - formula) < 0.3
report("control", "2^26 challenges, two blocks with no search, 40 runs", any(birthday(26, seed, False)[1] for seed in range(40)), words)
B = log2(comb(N, TAU)) + TAU
print(f"ML-DSA-65 has 2^{B:.1f} challenges, so the formula gives 2^{B / 2 + log2(pi / 2) / 2:.1f} blocks")
