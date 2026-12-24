"""Tarn's epoch on messages (proofs/moving-key.md), in ML-DSA-87's format, at widths 64 and 8 for the key, 60,000 and 15,000 for a nonce.

The steps of an epoch, for N = 3f + 1 parties and T = 2f + 1 dealers:
 1. The next committee posts encryption keys, each from a fresh seed. With x keys missing the next degree is 2f - x.
 2. Once the checkpoint is final, the holders open the pads of the commitments w_g that the last epoch's dealers posted.
    Everyone hashes the checkpoint, the dealers and the commitments to weights u_g, sums the u_g w_g, steers the sum and hashes it to c.
 3. Each holder posts one message with a proof: its share of s1 dealt again to the next committee, shares of fresh nonce
    pieces with their commitments under pads, and its share of the response, c s1^(j) + sum of u_g y_g^(j).
 4. The first T valid messages enter blocks. Anyone interpolates z and makes the hint. The holders erase their seeds.
A party keeps only its seed, and reads all else from the blocks. It posts unless a message of its own is final on the branch that it sees.
Ideal: the chain (a list for each branch), encryption, the proofs (a test of the true relation), and a dealer for the first sharing.
Real: the ring, the widths, Shamir sharing modulo q, the pads, the hashes and the stock verifier. Nonces are rounded normal values.
Rules with names: "hashed weights", "25 honest pieces", "degree follows keys", "proof checked".
"""
import hashlib
from math import ceil, sqrt

import numpy as np

from _moving_key import H, Q, Public, Sealing, at, centred, divide, first, gauss, lagrange, share, stream, times, turn

KEY, NONCE, N1, N2, PAD = (64, 8), (60000, 15000), 1792, 2048, 12
BUILDS = {"A": 15000, "B": 13000}  # Two builds differ in one constant of the score that steers.


def faults(n): return (n - 1) // 3
def pad(key): return stream("pad", key).integers(0, Q, N2)


class Sharing:
    """What the blocks say of one sharing: holders by point with their keys, the degree, and the dealers' messages."""

    def __init__(self, size, keys, degree, messages): self.size, self.keys, self.degree, self.messages = size, keys, degree, messages
    def pieces(self): return [(m["from"], k) for m in self.messages for k in range(len(m["commitments"]))]


class View:
    """What everyone derives on one branch after the pads are open."""

    def __init__(self, world, sharing, checkpoint, opened, build):
        self.checkpoint, self.opened, self.mu = checkpoint, opened, world.pub.mu(checkpoint)
        self.u = dict(zip(sharing.pieces(), world.weights(self.mu, H(sharing.pieces(), np.concatenate(opened)), len(opened))))
        self.w = sum(turn(w, e) for w, e in zip(opened, self.u.values())) % Q
        self.offset, self.w1, self.ct, self.c = world.pub.steer(self.mu, self.w, BUILDS[build])


class World:
    def __init__(self, seed, drop=()):
        self.rng, self.drop, self.box, self.proved = stream("world", seed), set(drop), Sealing(), {}
        self.s1, self.s2 = gauss(self.rng, KEY[0], N1), gauss(self.rng, KEY[1], N2)  # Read by the first dealer and by judges alone.
        self.pub = Public(87, self.rng.bytes(32), self.s1, self.s2)

    def weights(self, mu, digest, count):
        """Exponents modulo 512 of signed monomials, nine bits for each piece."""
        if "hashed weights" in self.drop:
            return [0] * count
        x = int.from_bytes(hashlib.shake_256(b"weights" + mu + digest).digest((9 * count + 7) // 8), "little")
        return [x >> 9 * k & 511 for k in range(count)]

    def degree(self, size, keys): return 2 * faults(size) - (0 if "degree follows keys" in self.drop else size - len(keys))

    def start(self, n, missing=(), corrupt=()):
        """A first committee, whose first T parties deal. Gives the parties by point and the sharing."""
        parties = {i: Party(self, corrupt=i in corrupt) for i in range(1, n + 1)}
        keys = {i: p.key() for i, p in parties.items() if i not in missing}
        degree, dealers = self.degree(n, keys), list(range(1, n - faults(n) + 1))
        parts = share(self.s1 % Q, len(dealers) - 1, dealers, self.rng)
        messages = [parties[g].deal(g, parts[g], n, keys) for g in dealers]
        return parties, Sharing(n, keys, degree, messages)

    def valid(self, sharing, view, m, size, keys):
        """The ideal proof: the message deals the share that the chain gave its sender, and answers the challenge of this view."""
        if "proof checked" in self.drop and m.get("false"):
            return True
        dealt, own, nonce = self.proved[m["proof"]]
        true = at({d["from"]: self.box._kept[d["boxes"][m["from"]]][1]["key"] for d in sharing.messages}, 0)
        z = (times(view.c, own) + sum(turn(nonce[g], view.u[g]) for g in nonce)) % Q
        return bool((own == true).all() and (dealt == true).all() and (m["z"] == z).all() and m["to"] == (size, keys))

    def close(self, sharing, view, posted, size, keys):
        """Step 4. Gives whether the checkpoint was signed, and the next sharing if enough valid messages came."""
        good = [m for m in posted if self.valid(sharing, view, m, size, keys)][: sharing.size - faults(sharing.size)]
        if len(good) <= sharing.degree:
            return False, None
        z = at({m["from"]: m["z"] for m in good}, 0) + view.offset
        return self.pub.signs(view.checkpoint, view.w1, view.ct, view.c, z), Sharing(size, keys, self.degree(size, keys), good)


def open_pads(sharing, openings):
    """Step 2, from the holders' openings by point. None if they are too few."""
    if len(openings) <= sharing.degree:
        return None
    used = first(openings, sharing.degree + 1)
    sealed = [w for m in sharing.messages for w in m["commitments"]]
    return [(w - pad(at({j: o[g] for j, o in used.items()}, 0))) % Q for g, w in zip(sharing.pieces(), sealed)]


class Party:
    def __init__(self, world, build="A", corrupt=False):
        self.world, self.build, self.corrupt, self.seed, self.dealt = world, build, corrupt, world.rng.bytes(32), {}

    def key(self): return self.world.box.public(self.seed)

    def read(self, j, sharing):
        """The share of s1, of each piece and of each pad's key at point j. None once the seed is erased."""
        got = {m["from"]: self.world.box.open(self.seed, m["boxes"][j]) for m in sharing.messages}
        if any(x is None for x in got.values()):
            return None
        part = lambda name: {(g, k): v for g, x in got.items() for k, v in enumerate(x[name])}
        return at({g: x["key"] for g, x in got.items()}, 0), part("nonce"), part("pad")

    def opening(self, j, sharing):
        held = self.read(j, sharing)
        return held and held[2]

    def deal(self, j, own, size, keys):
        """The first two parts of a message. A corrupt dealer keeps its polynomials in self.dealt, and an honest one wipes them."""
        w, rng = self.world, self.world.rng
        t, degree = size - faults(size), w.degree(size, keys)
        count = 1 if "25 honest pieces" in w.drop else ceil(25 / (t - faults(size)))
        y1, y2 = ([gauss(rng, width / sqrt(t * count), n) for _ in range(count)] for width, n in zip(NONCE, (N1, N2)))
        pads = [rng.integers(0, Q, PAD) for _ in range(count)]
        parts = dict(key=share(own, degree, keys, rng), nonce=[share(y % Q, degree, keys, rng) for y in y1], pad=[share(k, degree, keys, rng) for k in pads])
        if self.corrupt:
            self.dealt = {(j, k): parts["nonce"][k] | {0: y1[k], "second": y2[k]} for k in range(count)}
        boxes = {i: w.box.seal(ek, dict(key=parts["key"][i], nonce=[y[i] for y in parts["nonce"]], pad=[k[i] for k in parts["pad"]])) for i, ek in keys.items()}
        return {"from": j, "to": (size, keys), "boxes": boxes, "commitments": [(w.pub.image(a) + b + pad(k)) % Q for a, b, k in zip(y1, y2, pads)]}

    def post(self, j, sharing, checkpoint, opened, size, keys, final=(), shift=None):
        """Step 3. A corrupt party may deal its share plus a shift."""
        held = self.read(j, sharing)
        if held is None or any(m["from"] == j for m in final):
            return None
        own, nonce, _ = held
        view = View(self.world, sharing, checkpoint, opened, self.build)
        dealt = own if shift is None else (own + shift) % Q
        m = self.deal(j, dealt, size, keys)
        m["z"] = (times(view.c, own) + sum(turn(nonce[g], view.u[g]) for g in nonce)) % Q
        m["proof"], m["false"] = len(self.world.proved), shift is not None
        self.world.proved[m["proof"]] = (dealt, own, nonce)
        return m


def epoch(world, parties, sharing, checkpoint, size, missing=(), silent=()):
    """One epoch on one chain, to a new committee. Gives whether it signed, the new parties and the new sharing."""
    new = {i: Party(world) for i in range(1, size + 1)}
    keys = {i: p.key() for i, p in new.items() if i not in missing}
    live = [j for j in sharing.keys if j not in silent]
    opened = open_pads(sharing, {j: o for j in live if (o := parties[j].opening(j, sharing))})
    if opened is None:
        return False, parties, None
    posted = [m for j in live if (m := parties[j].post(j, sharing, checkpoint, opened, size, keys))]
    signed, after = world.close(sharing, View(world, sharing, checkpoint, opened, "A"), posted, size, keys)
    if after:
        for p in parties.values():
            p.seed = None
    return signed, new, after


class Adversary:
    """It holds the seeds of the corrupt holders and the polynomials of the corrupt dealers, and reads what is posted."""

    def __init__(self, world, sharing, parties):
        mine = {j: p for j, p in parties.items() if p.corrupt}
        self.pub, self.sharing, self.known = world.pub, sharing, {g: y for p in mine.values() for g, y in p.dealt.items()}
        self.own = {j: p.read(j, sharing)[:2] for j, p in mine.items() if j in sharing.keys}
        self.honest = [g for g in sharing.pieces() if g not in self.known]

    def points(self, view, posted):
        """Shares of c s1 plus the honest pieces: the posted ones and its own, less the pieces that it dealt."""
        z = {m["from"]: m["z"] for m in posted}
        z |= {j: times(view.c, s) + sum(turn(y[g], view.u[g]) for g in y) for j, (s, y) in self.own.items()}
        return {j: (v - sum(turn(y[j], view.u[g]) for g, y in self.known.items())) % Q for j, v in z.items()}

    def two_answers(self, a, posted_a, b, posted_b, ratios):
        """Tries each ratio r on z' - r z = (c' - r c) s1, share by share. Gives a guess of s1 and the shares of s1 that it used."""
        need, za, zb = self.sharing.degree + 1, self.points(a, posted_a), self.points(b, posted_b)
        if len(za) < len(zb):
            a, b, za, zb, ratios = b, a, zb, za, [-r % 512 for r in ratios]
        za = {j: at(first(za, need), j) if len(za) >= need else za.get(j) for j in zb}
        both, guess = [j for j in zb if za[j] is not None][:need], None
        if not both:
            return None, 0
        top_a, top_b = at({j: za[j] for j in both}, 0), at({j: zb[j] for j in both}, 0)
        for r in ratios:
            guess = divide(top_b - turn(top_a, r), b.c - turn(a.c, r))
            if self.pub.fits(guess):
                break
        return guess, len(both)
