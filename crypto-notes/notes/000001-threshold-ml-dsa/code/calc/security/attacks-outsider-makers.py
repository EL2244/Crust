"""Others make the commitment (proofs/lower-bounds/plain-sums.md): who can read the key together.

Run: python3 attacks-outsider-makers.py

All signatures are ML-DSA-65's, on the rows of variants/two_halves_groups_makers.py. Tags, masks and pieces come from SHAKE256, nonces are
rounded normal values, keys and seeds are dealt, and no ledger is kept. A commitment is a hash of the rounded image, which opens with it.
A key counts as read if the guess equals s1 and signs for the stock verifier.

 1. Two outsiders, 17 of 25, shares modulo p = 2^17 - 1, the first form of section 1 there. The outsiders know both nonces, so the sum of the public values
    gives them c s1. They know all masks too, so old seeds open the responses of a recorded session after its nonces are erased.
 2. Makers among the holders, 13 of 25 with 12 corrupt. Each signer's nonce is a sum of pieces from the seeds that it shares with the makers.
    If only 12 parties make the commitment, they know all pieces, and one signature gives c s1.
 3. If only 12 parties send values for the first coefficient of z, their stores hold all that it shows of c s1. They run their own step on
    one nonce under 300 challenges and solve for the first polynomial of s1.
"""
from math import sqrt

import numpy as np

from _mldsa65 import solve
from _moving_key import H, Q, Public, centred, divide, gauss, lagrange, ml, report, ring, share, stream, times

P, N1, N2, GAP = 2**17 - 1, 1280, 1536, 11800


def rounded(w, bits): return (w << bits) // Q
def lifted(cells, bits): return ((2 * cells + 1) * Q) >> (bits + 1)
def read(pub, s1, guess, rng): return guess is not None and bool((guess == s1).all()) and pub.forges(guess, rng)


class Outsider:
    def __init__(self, group, a):
        self.g, self.a, self.seeds, self.tags, self.y = group, a, {}, {}, None

    def commit(self):
        self.y = gauss(self.g.rng, 7998, N1)
        self.cells = rounded((self.g.pub.image(self.y) + gauss(self.g.rng, 7998, N2)) % Q, 10)
        return H("commit", self.cells)

    def open(self, request, approvals):
        signers = request[1]
        if self.y is None or any(approvals.get(i) != H("approve", self.tags[i], request) for i in signers):
            return None
        value = (self.y - sum(mask(self.seeds[i], request) for i in signers)) % P
        self.spent, self.y = self.y, None
        return self.cells, value, {i: H("vouch", self.tags[i], request) for i in signers}


def mask(seed, request): return stream("mask", seed, request).integers(0, P, N1)


class Group:
    def __init__(self, seed, t=17, n=25):
        self.rng, self.t, self.n = stream("group", seed), t, n
        self.s1, s2 = gauss(self.rng, 52.8, N1), gauss(self.rng, 52.8, N2)  # Read by the dealer and by judges alone.
        self.pub, self.share = Public(65, self.rng.bytes(32), self.s1, s2), share(self.s1 % P, t - 1, range(1, n + 1), self.rng, P)
        self.outsiders = [Outsider(self, a) for a in (0, 1)]
        self.renew()

    def renew(self):
        for o in self.outsiders:
            o.seeds, o.tags = ({i: self.rng.bytes(32) for i in self.share} for _ in range(2))
        self.seeds, self.tags = ({i: [getattr(o, x)[i] for o in self.outsiders] for i in self.share} for x in ("seeds", "tags"))

    def derive(self, request, openings): return self.pub.steer(request[0], sum(lifted(o[0], 10) for o in openings), GAP)

    def respond(self, i, request, openings):
        for a, o in enumerate(openings):
            if o[2][i] != H("vouch", self.tags[i][a], request) or H("commit", o[0]) != request[2][a]:
                return None
        weight = lagrange(request[1], 0, P)[request[1].index(i)]
        return (times(self.derive(request, openings)[3], weight * self.share[i] % P) + sum(mask(s, request) for s in self.seeds[i])) % P

    def session(self, message):
        """Gives all that is public, and whether the signature verifies."""
        signers = sorted(int(i) for i in self.rng.choice(np.arange(1, self.n + 1), self.t, replace=False))
        request = (self.pub.mu(message), signers, [o.commit() for o in self.outsiders])
        openings = [o.open(request, {i: H("approve", self.tags[i][o.a], request) for i in signers}) for o in self.outsiders]
        responses = {i: self.respond(i, request, openings) for i in signers}
        offset, w1, ct, c = self.derive(request, openings)
        z = ring.centre(sum(responses.values()) + openings[0][1] + openings[1][1], P)
        return (request, openings, responses, c, z), self.pub.signs(message, w1, ct, c, z + offset)


print("1. Two outsiders make the nonce")
g = Group(0)
print(f"honest sessions: {sum(g.session(b'message %d' % k)[1] for k in range(50))} of 50 signatures verify")
for seed in (1, 2, 3):
    g = Group(seed)
    (request, openings, responses, c, z), _ = g.session(b"approved")
    one, two = g.outsiders
    report("event", f"seed {seed}: both outsiders and no signer, from the nonces", read(g.pub, g.s1, divide(z - one.spent - two.spent, c, P), g.rng))
    unmask = lambda seeds: divide(sum(v - sum(mask(s[i], request) for s in seeds) for i, v in responses.items()), c, P)
    report("event", f"seed {seed}: both outsiders, nonces erased and seeds kept, from the masks", read(g.pub, g.s1, unmask([one.seeds, two.seeds]), g.rng))
    last = request[1][-1]  # The one honest signer. The others know their shares and their masks with the honest outsider.
    theirs = sum(times(c, w * g.share[i] % P) for i, w in zip(request[1][:-1], lagrange(request[1], 0, P)))
    rest = openings[1][1] + sum(mask(g.seeds[i][1], request) for i in request[1][:-1])
    left = ring.centre(theirs + responses[last] - mask(one.seeds[last], request) + rest, P)
    report("control", f"seed {seed}: one outsider and 16 signers, left with c s1 under noise of {np.std(left - times(c, g.s1)):,.0f}", read(g.pub, g.s1, divide(left, c, P), g.rng))
    g.renew()
    report("control", f"seed {seed}: both outsiders on new seeds, with old seeds and spent nonces erased", read(g.pub, g.s1, unmask([one.seeds, two.seeds]), g.rng))


class Holders:
    """13 signers hold short summands of the key. Makers are named by numbers from 101, or are signers."""

    def __init__(self, seed, makers, first=range(1, 14)):
        self.rng, self.makers, self.signers = stream("holders", seed), makers, range(1, 14)
        self.sends = {i: (np.arange(N1) >= 256) | (i in first) for i in self.signers}  # A signer outside first sends nothing for the first polynomial.
        self.part = {i: gauss(self.rng, 28.6, N1) * self.sends[i] for i in self.signers}
        self.s1, s2 = sum(self.part.values()), sum(gauss(self.rng, 52.8, N2) for _ in self.signers)
        self.pub = Public(65, self.rng.bytes(32), self.s1, s2)
        self.seeds = {(m, i): self.rng.bytes(32) for m in makers for i in self.signers}
        self.second = sqrt((GAP**2 - 13 * 49 * 52.8**2) / 13 - (Q / 2**11) ** 2 / 12)

    def piece(self, m, i, request): return gauss(stream("piece", self.seeds[m, i], request), 2641, N1) * self.sends[i]
    def respond(self, i, request, c): return times(c, self.part[i]) + sum(self.piece(m, i, request) for m in self.makers)

    def session(self, message):
        request = H(message)
        made = [rounded((self.pub.image(sum(self.piece(m, i, request) for i in self.signers)) + gauss(self.rng, self.second, N2)) % Q, 11) for m in self.makers]
        offset, w1, ct, c = self.pub.steer(self.pub.mu(message), sum(lifted(x, 11) for x in made), GAP)
        z = sum(self.respond(i, request, c) for i in self.signers)
        return request, c, z, self.pub.signs(message, w1, ct, c, z + offset)


print("2. Makers among the holders")
helpers = list(range(101, 113))
h = Holders(0, helpers + [1])
print(f"honest sessions with 13 makers: {sum(h.session(b'message %d' % k)[3] for k in range(30))} of 30 signatures verify")
for seed in (1, 2, 3):
    for kind, makers in (("event", helpers), ("control", helpers + [1])):
        h = Holders(seed, makers)
        request, c, z, _ = h.session(b"approved")
        known = sum(h.piece(m, i, request) for m in helpers for i in h.signers)
        report(kind, f"seed {seed}: {len(makers)} makers, 12 of them corrupt, one signature", read(h.pub, h.s1, divide(z - known, c), h.rng))

print("3. The senders at one coefficient of z")
h = Holders(0, helpers + [1], range(1, 13))
print(f"honest sessions with 12 senders for the first polynomial: {sum(h.session(b'message %d' % k)[3] for k in range(10))} of 10 signatures verify")
for seed in (1, 2, 3):
    for kind, senders in (("event", range(1, 13)), ("control", range(1, 14))):
        h, rows, sums = Holders(seed, helpers + [1], senders), [], []
        for k in range(300):
            c = ml.sample_in_ball(h.pub.ps, H("trial", k, size=48))
            rows.append(np.concatenate([c[:1], -c[:0:-1], [1]]))
            sums.append(sum(h.respond(i, b"one nonce", c)[0] for i in range(1, 13)))
        got, _ = solve(np.array(rows), np.array(sums))
        report(kind, f"seed {seed}: {len(senders)} senders, 12 of them corrupt, 300 challenges, the first polynomial of s1", bool((centred(got[:256]) == h.s1[:256]).all()))
