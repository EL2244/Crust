"""The four online rounds of unaided Moulin on messages (specs/moulin-unaided.md, sections 5 and 8), at ML-DSA-65.

As specified: the standard key with its test, the small parameter set, Lift, Pack, Pick, the scalar v, Admitted, the
one-time MAC rows over F = F_P[Y]/(Y^3 - 7), the mask phi, the cover, the digest, the pads on it, C3, and the tests of
C12 on consent to the message, on the list and on spent attempts.
Ideal: a dealer hands out a ready batch on a true key, with uniform additive pieces of s1 and of each nonce. A mask and
its public tie are one shared value, so the test row carries u, Gamma' and E + r, and the public part of the nonce is
zero. Nonce and dithers are rounded normal numbers of the specified widths, void attempts are left out, and SHAKE256
stands for each hash and PRF.
One rule can be dropped: with pads_read_replies false, a pad reads the digest of the request and no reply.
"""
import functools
import importlib
import sys
from pathlib import Path

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey

from _mldsa65 import K, L, N, Q, Key, apply, centre, conjugate, finish, intt, message_hash, shake256, zmul

sys.path.insert(1, str(Path(__file__).resolve().parent.parent / "moulin"))
layer, public_steps = importlib.import_module("_moulin"), importlib.import_module("_pick")
P, SET = layer.P, layer.SETS["small"]
PART = np.repeat([0, 1], [L, K])[:, None]  # the part of each of the eleven polynomials
J = np.arange(1, 430)
EXT = np.stack([(J - 2) * (J - 3) // 2, -(J - 1) * (J - 3), (J - 1) * (J - 2) // 2], 1)  # the weights of Ext_j
POWERS = np.array([[pow(j, k, P) for j in range(1, 430)] for k in range(427)])
SIZES = {1: 768, 2: 1, 3: 3, 4: L * N}  # values of one attempt in the message of each round


class Refused(Exception):
    pass


def times(a, b):
    """a b modulo P, entry by entry."""
    a, b, out = np.asarray(a) % P, np.asarray(b) % P, 0
    for shift in (32, 16, 0):
        out = ((out << 16) + a * (b >> shift & 65535)) % P
    return out


def in_field(x, y):
    """x y in F, on the last axis."""
    m = lambda i, j: times(x[..., i], y[..., j])
    return np.stack([m(0, 0) + 7 * (m(1, 2) + m(2, 1)), m(0, 1) + m(1, 0) + 7 * m(2, 2), m(0, 2) + m(1, 1) + m(2, 0)], -1) % P


def by_powers(x):
    """The sums over j of j^k x_j, for k below 427."""
    a, b, c, d = POWERS >> 22, POWERS & 4194303, x >> 22, x & 4194303
    return (times(a @ c, 1 << 44) + times(a @ d + b @ c, 1 << 22) + b @ d) % P


def stream(key, label, count):
    """Uniform values modulo P, by rejection on words of 44 bits."""
    raw = np.frombuffer(shake256(key + label, 6 * (2 * count + 1024)), dtype=np.uint8).reshape(-1, 6).astype(np.int64)
    words = (raw << 8 * np.arange(6)).sum(1) & (1 << 44) - 1
    return words[words < P][:count]


def stock_accepts(pk, message, sig):
    try:
        MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message)
        return True
    except InvalidSignature:
        return False


class Public:
    """What all parties and the coordinator hold of a key and a ready batch."""

    def __init__(self, key, digest, pads_read_replies):
        self.pk, self.A, self.t1, self.digest, self.pads_read_replies, self.dw = key.pk, key.A, key.t1, digest, pads_read_replies, {}
        self.offsets = public_steps.Offsets(intt(key.A))
        self.pick = functools.cache(lambda mu, w: public_steps.pick(mu, np.frombuffer(w, dtype=np.int64), self.offsets))

    def __deepcopy__(self, memo):
        return self


class View:
    """The public steps of one request. Each signer runs them for itself, and the coordinator follows them."""

    def __init__(self, public, listed, message):
        self.public, self.message, self.mu, self.round = public, message, message_hash(public.pk, message), 1
        self.digest = shake256(b"sign" + public.digest + bytes([len(listed), *listed]) + message, 64)
        self.live, self.replies, self.picks, self.digests = list(listed), {}, {}, {1: self.digest}

    def split(self, values):
        return dict(zip(self.live, values.reshape(len(self.live), -1)))

    def take(self, reply):
        if len(reply) != SIZES[self.round] * len(self.live) or reply.min() < 0 or reply.max() >= P:
            raise Refused("C3")
        self.digest = shake256(b"view" + self.digest + reply.tobytes(), 64)
        self.replies[self.round] = self.split(reply)
        if self.round == 1:
            for a, W in self.replies[1].items():
                self.picks[a] = self.public.pick(self.mu, (np.stack([W, W >> 21], 1).reshape(-1) % 2**14).tobytes())
            named = (p[0].to_bytes(2, "little") + p[2] if p else b"" for p in self.picks.values())
            self.digest = shake256(b"pick" + self.digest + b"".join(bytes([len(x)]) + x for x in named), 64)
            self.live = [a for a in self.live if self.picks[a]]
        self.round += 1
        self.digests[self.round] = self.digest

    def factors(self, a):
        """The factors of v on u, Gamma' and E + r."""
        c, auto = self.picks[a][3:]
        return np.concatenate([-12 * c, -12 * SET["g"][0]**2 * auto * np.where(np.arange(128), 2, 1), [1]]) % P

    def admitted(self, a):
        return np.array([public_steps.admits(int(self.replies[2][a][0]), j, SET["window"]) for j in range(120)])

    def pad(self, key, low, high, number):
        """The stream of one pair in the message of one round, on the digest at that round."""
        digest = self.digests[number if self.public.pads_read_replies else 1]
        return stream(key, b"online" + bytes([low, high, number]) + digest, SIZES[number] * len(self.live))

    def assemble(self, a, total):
        k, w1, ct, c, _ = self.picks[a]
        z = centre(total % Q + self.public.offsets.vector(k)).reshape(L, N)
        sig = finish(self.public.A, self.public.t1, w1.reshape(K, N), ct, c, z)
        return sig if sig and stock_accepts(self.public.pk, self.message, sig) else None


class Signer:
    def __init__(self, i, public, keys, s1):
        self.i, self.public, self.keys, self.s1, self.ready, self.consent = i, public, keys, s1, {}, None

    def send(self, parts):
        out = np.concatenate([np.ravel(parts[a]) for a in self.view.live])
        for j, key in self.keys.items():
            out = out + (1 if self.i < j else -1) * self.view.pad(key, min(self.i, j), max(self.i, j), self.view.round)
        return out % P

    def request(self, listed, message):
        """C12 and round 1."""
        if self.consent != message or listed != sorted(set(listed)) or any(a not in self.ready for a in listed):
            raise Refused("C12")
        self.consent, self.rows, self.view = None, {a: self.ready.pop(a) for a in listed}, View(self.public, listed, message)
        return self.send({a: x["mw"].reshape(-1) + (self.i == 0) * self.public.dw[a] for a, x in self.rows.items()})

    def step(self, reply):
        """Rounds 2, 3 and 4."""
        self.view.take(reply)
        view, rows = self.view, {a: self.rows[a] for a in self.view.live}
        self.rows = rows if view.round < 4 else {}
        return self.send({a: (self.scalar, self.masked_check, self.covered)[view.round - 2](a, x) for a, x in rows.items()})

    def scalar(self, a, x):
        return times(self.view.factors(a), x["test"]).sum() % P

    def masked_check(self, a, x):
        view, unit = self.view, np.eye(3, dtype=np.int64)
        opened = (view.replies[1][a] - self.public.dw[a]).reshape(256, 3) % P
        digits = in_field(x["mw tags"], unit).sum((0, 1)) - in_field(opened, x["mw keys"]).sum(0)
        test = times(view.factors(a)[:, None], x["test tags"]).sum(0) - times(view.replies[2][a], x["test key"])
        cells = x["cell tags"][view.admitted(a)].sum(0) - x["cell key"]
        return (digits + test + cells - x["cover"][:3]) % P

    def covered(self, a, x):
        claim = times(EXT, self.view.replies[3][a]).sum(1) % P
        shares = (x["cover tags"] + times(claim[:, None], x["cover keys"])) % P
        z = (x["y"] + zmul(self.view.picks[a][3], centre(self.s1))) % Q
        return (z.reshape(-1) + by_powers(shares).T.reshape(-1)[:L * N]) % P


def ready_batch(size, attempts, rng, pads_read_replies=True):
    """A key that passes its test, and signers 0 to size - 1 with a ready batch. The last value is for judges alone."""
    while True:
        key = Key(rng)
        s = np.concatenate([key.s1, key.s2])
        gram = sum((16 if i >= L else 1) * zmul(s[i], conjugate(s[i])) for i in range(L + K))[:128]
        if gram[0] <= SET["caps"][0] and (gram[1:]**2).sum() <= SET["caps"][1]:
            break

    def share(x, m=P):
        parts = rng.integers(0, m, (size, *np.shape(x)))
        parts[0] = (x - parts[1:].sum(0)) % m
        return parts
    uniform = lambda *shape: rng.integers(0, P, shape)
    public, pair = Public(key, rng.bytes(64), pads_read_replies), {(i, j): rng.bytes(32) for j in range(size) for i in range(j)}
    keys = lambda i: {j: pair[min(i, j), max(i, j)] for j in range(size) if j != i}
    signers = [Signer(i, public, keys(i), piece) for i, piece in enumerate(share(key.s1, Q))]
    g, lift, width, hidden = np.take(SET["g"], PART), np.take(SET["lift"], PART), np.take(layer.dither_width("small"), PART) * P, {}
    for a in range(attempts):
        x = np.rint(rng.normal(0, layer.VAR**0.5, (L + K, N))).astype(np.int64)
        u = sum(zmul(g[i] * x[i], conjugate(s[i])) for i in range(L + K))
        noise, r = public_steps.noise(lambda bits: int(rng.integers(0, 2**bits))), int(rng.integers(0, P))
        test, cells = np.concatenate([u, gram, [noise + r]]) % P, (np.arange(120) == r // layer.CELL).astype(np.int64)
        mw, phi = uniform(256, 3), uniform(3)
        cover = times(EXT, phi).sum(1) % P
        k = {"test": uniform(3), "cell": uniform(3), "mw": uniform(256, 3), "cover": uniform(429, 3)}
        whole = {"test": test, "test key": k["test"], "test tags": times(test[:, None], k["test"]),
                 "cell key": k["cell"], "cell tags": times(cells[:, None], k["cell"]),
                 "mw": mw, "mw keys": k["mw"], "mw tags": times(mw[:, :, None], k["mw"][:, None, :]),
                 "cover": cover, "cover keys": k["cover"], "cover tags": times(cover[:, None], k["cover"])}
        dealt, total = {name: share(v) for name, v in whole.items()}, 0
        for p, piece in zip(signers, share(x)):
            e = np.rint(rng.normal(0, width, (L + K, N))).astype(np.int64)
            y = (e + centre(-times(Q, times(lift, piece)) - e, P)) % Q  # Lift
            w = public_steps.rd((apply(key.A, y[:L]) + y[L:]).reshape(-1) % Q)
            p.ready[a] = {name: v[p.i] for name, v in dealt.items()} | {"y": y[:L]}
            total = total + w[0::2] + (w[1::2] << 21) - p.ready[a]["mw"].reshape(-1)
        public.dw[a], hidden[a] = total % P, {"cells": cells, "phi": phi}
    return public, signers, (key, hidden)
