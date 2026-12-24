"""A check on single Shamir shares, in the manner of FROST, shows the key, or lets a false share pass, or both.

Run: python3 attacks-share-check-uniform.py
Models: section 5 of proofs/aggregate-limits.md, on public Shamir shares, at ML-DSA-65's sizes. Three of five
parties sign. Party j holds shares modulo q of s1, s2 and a nonce y, and answers z_j = y_j + c s1_j. The sum of the
answers under Lagrange weights is the response. Anyone checks an answer against images that j published before.
  One block: v_j = A s1_j and w_j = A y_j. The check is A z_j = w_j + c v_j.
  Two blocks: t_j = A s1_j + s2_j and w_j = A y_j + e_j, where the e_j share a vector e. Party j also opens
  u_j = e_j + c s2_j, and the check is A z_j + u_j = w_j + c t_j. The standard's commitment A y has e = 0.
Moves:
  1. One block. A has six rows and five columns, so elimination gives s1_j from v_j, and three shares give s1.
  2. Two blocks. A cheater adds any d to z_j and takes A d from u_j. Honest shares are uniform, so no bound on their
     size can stand beside the check. All checks pass, the sum is no signature, and nobody is named.
  3. Two blocks, e = 0. The u_j of one session sum to c s2, the t_j sum to t, and A s1 = t - s2 gives s1.
Controls: move 1 on two blocks and move 2 on one block, so each form stops the move that breaks the other; both
moves on three short additive shares with two blocks and a bound on sizes in the check; and move 3 with a short e.
The last control shows only that one session and an exact division fail: the sum still shows c s2 under noise, which
is the leak of ideas/across/key-leaks.md. So one block binds and does not hide, two blocks
do not bind, and two blocks on the standard's commitment do neither.
Ideal: a dealer shares key and nonces, and a joint test lets answers out only for an attempt that the verifier
takes. The signer's test on low bits is left out, since no move reads it. The attacker reads published values alone,
and in move 2 the state of its one party. The judge is the verifier of the package cryptography.
"""
import numpy as np

from _stock65 import *

SET, MESSAGE = [1, 3, 4], b"approved"


def shamir(rng, v):
    """Shares of degree 2 at the points 1 to 5."""
    a, b = rng.integers(0, Q, (2, *v.shape))
    return {j: (v + a * j + b * j * j) % Q for j in range(1, 6)}


def short(rng, shape, bound):
    """Three short pieces and their sum."""
    pieces = {j: rng.integers(-bound, bound + 1, shape) for j in SET}
    return pieces, sum(pieces.values())


def join(form, values):
    """The value that the published shares of SET stand for."""
    return sum(values[j] for j in SET) % Q if form == "short" else interpolate(SET, [values[j] for j in SET], 0)


def preimage(A, image):
    """The x with A x = image by elimination in each coordinate, or None if the sixth row disagrees."""
    hat, out = ntt(image), np.zeros((L, N), dtype=np.int64)
    for i in range(N):
        x, fits = solve(A[:, :, i], hat[:, i])
        if not fits:
            return None
        out[:, i] = x
    return intt(out)


class Group:
    """form is "one block", "two blocks" or "short". noise bounds the entries of e."""

    def __init__(self, seed, form, noise=0):
        self.rng, self.form, self.noise = np.random.default_rng(seed), form, noise
        if form == "short":
            (self.s1, s1), (self.s2, s2) = short(self.rng, (L, N), 1), short(self.rng, (K, N), 1)
            self.key = Key(self.rng, s1, s2)
        else:
            self.key = Key(self.rng)
            self.s1, self.s2 = shamir(self.rng, self.key.s1), shamir(self.rng, self.key.s2)
        second = 0 if form == "one block" else 1
        self.images = {j: (apply(self.key.A, self.s1[j]) + second * self.s2[j]) % Q for j in self.s1}

    def session(self, cheat=None):
        """The published values of one session. cheat, if any, changes the answer of party 1."""
        key, mu = self.key, message_hash(self.key.pk, MESSAGE)
        while True:
            if self.form == "short":
                (y, y_sum), (e, e_sum) = short(self.rng, (L, N), GAMMA1 // 3), short(self.rng, (K, N), self.noise)
            else:
                y_sum = self.rng.integers(-GAMMA1 + 1, GAMMA1 + 1, (L, N))
                e_sum = self.rng.integers(-self.noise, self.noise + 1, (K, N))
                y, e = shamir(self.rng, y_sum), shamir(self.rng, e_sum)
            if self.form == "one block":
                e = {j: 0 * e[j] for j in e}
            w = {j: (apply(key.A, y[j]) + e[j]) % Q for j in SET}
            w1 = high(join(self.form, w))
            ct, c = challenge(mu, w1)
            if finish(key.A, key.t1, w1, ct, c, y_sum + zmul(c, key.s1)):
                break
        z = {j: (y[j] + mul(c, self.s1[j])) % Q for j in SET}
        u = {j: (e[j] + mul(c, self.s2[j])) % Q * (self.form != "one block") for j in SET}
        if cheat:
            z[1], u[1] = cheat(key.A, z[1], u[1])
        return dict(w=w, w1=w1, ct=ct, c=c, z=z, u=u)

    def named(self, s):
        """The parties whose answers fail the check."""
        def passes(j):
            u = s["u"][j] * (self.form != "one block")
            equal = not ((apply(self.key.A, s["z"][j]) + u - s["w"][j] - mul(s["c"], self.images[j])) % Q).any()
            size = max(np.abs(centre(s["z"][j])).max(), np.abs(centre(u)).max())
            return equal and (self.form != "short" or size <= GAMMA1 // 3 + TAU)
        return [j for j in SET if not passes(j)]

    def signs(self, s):
        sig = finish(self.key.A, self.key.t1, s["w1"], s["ct"], s["c"], centre(join(self.form, s["z"])))
        return sig is not None and verify(self.key.pk, MESSAGE, sig)

    def lost(self, s1):
        """The judge of moves 1 and 3."""
        return s1 is not None and bool((s1 == self.key.s1).all()) and forges(self.key.pk, s1, self.rng)


def from_images(pk, form, images):
    shares = {j: preimage(expand_a(pk[:32]), images[j]) for j in SET}
    return None if any(x is None for x in shares.values()) else centre(join(form, shares))


def from_session(pk, form, images, s):
    s1 = preimage(expand_a(pk[:32]), join(form, images) - divide(join(form, s["u"]), s["c"]))
    return None if s1 is None else centre(s1)


def shifted(A, z, u):
    d = np.zeros((L, N), dtype=np.int64)
    d[0, 0] = 1
    return (z + d) % Q, (u - apply(A, d)) % Q


FORMS = (("one block", 0), ("two blocks", 0), ("two blocks", 1000), ("short", 300))
for form, noise in FORMS:
    g = Group(1, form, noise)
    s = g.session()
    size = max(np.abs(centre(s["z"][j])).max() for j in SET) / (Q / 2)
    assert g.named(s) == [] and g.signs(s)
    print(f"honest  | {form}, noise {noise}: all checks pass and the sum verifies | largest entry of an answer {size:.3f} of q/2")
for seed in range(3):
    for kind, form, noise in (("event", "one block", 0), ("control", "two blocks", 0), ("control", "short", 300)):
        g = Group(seed, form, noise)
        report(kind, f"move 1, {form}, seed {seed}: s1 from the images of the shares", g.lost(from_images(g.key.pk, form, g.images)))
for seed in range(3):
    for kind, form, noise in (("event", "two blocks", 0), ("event", "two blocks", 1000), ("control", "short", 300), ("control", "one block", 0)):
        g = Group(seed, form, noise)
        s = g.session(shifted)
        assert not g.signs(s) and g.named(s) in ([], [1])
        report(kind, f"move 2, {form}, noise {noise}, seed {seed}: the sum is no signature", g.named(s) == [], ("nobody is named", "the cheater is named"))
for seed in range(3):
    for kind, noise in (("event", 0), ("control", 1000)):
        g = Group(seed, "two blocks", noise)
        report(kind, f"move 3, two blocks, noise {noise}, seed {seed}: s1 from one session", g.lost(from_session(g.key.pk, g.form, g.images, g.session())))
