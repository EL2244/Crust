"""The parties of majority-online.py: the four rounds of helped Moulin (specs/moulin-helped.md, sections 2 to 4) and the three rounds of
majority Moulin (specs/moulin-majority-three-rounds.md, sections 2 and 3), on messages and at the sizes of ML-DSA-65.

Real: the key, the matrix, both moduli, the extension fields of each phase, noise, window and cells, Pick, the deposit, pads from
SHAKE-256 on pairwise keys, contexts, Fresh, Form, verdicts, covers, Assemble and the verifier of the package cryptography.
Ideal: a dealer stands for key generation and for the batch with the key's entry, so no context holds s~. It draws normal nonces and
dithers, makes no void attempt and hands out shares of degree f. Channels are authentic. There is no sealed layer, no six-round phase
and no erasure, and labels, byte formats and the order of values in a message are this script's own.

A play drops one rule of RULES at all parties. The class Adversary holds the coordinator and the corrupt holders. It reaches an honest
signer only through start and answer and, in one play, through Public.granted, which sets the signers' challenge hash on one input.
The class Truth serves the dealer and the judges alone.
"""
import hashlib
import random
from types import SimpleNamespace

import numpy as np
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _mldsa import Matrix, centre, decompose, encode_signature, expand_a, message_representative, pack, power2round, rotations, sample_in_ball
from _moulin import BETA, FILTER, GAMMA1, OMEGA_HINTS, P, Q, SETS, VAR, dither_width
from _pick import Offsets, admits, noise, rd

RULES = {
    "Z": "the factor Z is 1",
    "check on v": "delta leaves out its part on v - v'",
    "verdict": "a signer sends its last message with no test of its verdict",
    "kept share": "a signer sends its own share of its verdict, and asks that the reply at its place is 0",
    "nested mask": "no verdicts: the response takes a mask modulo q, a dealt vector times the check on w, inside the cover",
    "new contexts": "the pads of all rounds read the context of round 1",
    "replies in contexts": "a later context hashes the context before it alone, so pads are new in each round and follow no reply",
    "rising list": "neither Fresh nor Form asks that the list of attempts rises",
}
SET = SETS["small"]
SCALE = np.repeat(SET["g"], (1280, 1536))
ROOT = {P: 7, Q: 5}  # Z^d is 7 over F_P and 5 over F_q
DEGREES = {"four": (4, 8), "three": (8, 16)}
NONE = np.zeros(0, dtype=np.int64)


def mul(a, b, m):
    """The product modulo m, entry by entry, of values in [0, m)."""
    if m == Q:
        return a * b % m
    top = (a >> 30) * b % m
    return ((((top << 15) + (a >> 15 & 32767) * b) % m << 15) + (a & 32767) * b) % m


def turned(e, j, m):
    """Z^j e for an element e, whose length is the degree of its field."""
    return np.concatenate([ROOT[m] * e[len(e) - j:] % m, e[:len(e) - j]])


def times(vector, e, m):
    """A vector of elements, laid end to end, times one element."""
    rows = np.array([turned(e, j, m) for j in range(len(e))])
    return mul(vector.reshape(-1, len(e), 1), rows, m).sum(1).reshape(-1) % m


def inner(x, y, d):
    """The inner product of two vectors of elements of degree d over F_q."""
    table = x.reshape(-1, d).T @ y.reshape(-1, d) % Q
    return sum(turned(table[j], j, Q) for j in range(d)) % Q


def weight(points, i, x, m):
    """The Lagrange weight of point i for the value at x."""
    w = 1
    for j in points:
        if j != i:
            w = w * (x - j) * pow(i - j, -1, m) % m
    return w


def share(x, f, points, m, rng):
    rows, out = rng.integers(0, m, (f, len(x))), {0: np.zeros_like(x)}  # the coordinator, at place 0, holds no share
    for i in points:
        acc = np.zeros_like(x)
        for row in rows:
            acc = (acc + row) * i % m
        out[i] = (acc + x) % m
    return out


def digest(*parts):
    h = hashlib.shake_256()
    for x in parts:
        x = digest(*x) if isinstance(x, (list, tuple)) else x.tobytes() if isinstance(x, np.ndarray) else x if isinstance(x, bytes) else repr(x).encode()
        h.update(len(x).to_bytes(8, "little") + x)
    return h.digest(64)


def pad(i, contexts, keys, m, n):
    """The pad of party i: one stream for each peer j, on the context that the pair is to share."""
    out = np.zeros(n, dtype=np.int64)
    for j, context in contexts.items():
        raw = hashlib.shake_256(keys[j] + context + bytes([min(i, j), max(i, j), m == P])).digest(8 * n)
        out += (np.frombuffer(raw, dtype="<u8") % np.uint64(m)).astype(np.int64) * (1 if i < j else -1)
    return out % m


def correlation(c):
    """Coefficients 0 to 127 of c c*."""
    full = np.correlate(c, c, "full")[255:]
    auto = full[:128].copy()
    auto[1:] -= full[:128:-1]
    return auto


class Public:
    """The public key and the public steps of the signing layer. With cut = k, SampleInBall reads only k bits of its seed."""

    def __init__(self, rho, t, cut=None):
        a = expand_a(rho)
        self.matrix, self.offsets, self.cut, self.granted, self.picks = Matrix(a), Offsets(a), cut, {}, {}
        self.t = t(self.matrix)
        self.t1 = power2round(self.t)[0]
        self.pk = rho + pack(self.t1, 10)
        self.stock = mldsa.MLDSA65PublicKey.from_public_bytes(self.pk)

    def mu(self, message):
        return message_representative(self.pk, message)

    def seed(self, c_tilde):
        return c_tilde if self.cut is None else (int.from_bytes(c_tilde[:8], "little") % 2**self.cut).to_bytes(8, "little")

    def challenge(self, mu, k, w14):
        w1 = (self.offsets.moved(w14, k) + 512) % 2**14 // 1024
        text = mu + pack(w1, 4)
        c_tilde = self.granted.get(text) or hashlib.shake_256(text).digest(48)
        c = sample_in_ball(self.seed(c_tilde))
        return SimpleNamespace(k=k, w1=w1, c_tilde=c_tilde, c=c, auto=correlation(c), turns=rotations(c))

    def pick(self, mu, w):
        """Pick on the rounded commitment. All parties compute it alike, so the result is kept."""
        w14 = rd(w % Q)
        name = digest(mu, w14, len(self.granted))
        if name not in self.picks:
            order = np.argsort(self.offsets.scores(w14), kind="stable")[:16].tolist()
            self.picks[name] = next((x for x in (self.challenge(mu, k, w14) for k in order) if (x.auto[1:] ** 2).sum() <= FILTER), None)
        return self.picks[name]

    def high(self, z, turns):
        return decompose((self.matrix.times(z) - (turns @ self.t1.reshape(6, 256).T).T.reshape(-1) * 8192) % Q)

    def assemble(self, total, pick, y_pub):
        """Steps 1 to 3 of Assemble. It gives the parts of a signature, or None."""
        z = centre(total + self.offsets.vector(pick.k) + y_pub[:1280], Q)
        hints = self.high(z, pick.turns)[0] != pick.w1
        return (pick.c_tilde, z, hints) if hints.sum() <= OMEGA_HINTS and np.abs(z).max() < GAMMA1 else None

    def verifies(self, message, parts):
        """The verifier of FIPS 204 on the parts of a signature, with the cut if there is one."""
        c_tilde, z, hints = parts
        high, low = self.high(z, rotations(sample_in_ball(self.seed(c_tilde))))
        w1 = (high + hints * np.where(low > 0, 1, -1)) % 16
        fits = hints.sum() <= OMEGA_HINTS and np.abs(z).max() < GAMMA1 - BETA
        return bool(fits and hashlib.shake_256(self.mu(message) + pack(w1, 4)).digest(48) == c_tilde)

    def stock_verifies(self, message, parts):
        try:
            self.stock.verify(encode_signature(*parts), message)
            return True
        except InvalidSignature:
            return False


def factors(pick):
    """The public factors of v, on u and E + r and on Gamma."""
    return np.append(-12 * pick.c, 1), -12 * pick.auto * np.append(1, [2] * 127)


class Truth:
    """The key of one committee, its stored shares and pairwise keys, and the secrets of its batches."""

    def __init__(self, seed, f, n, cut=None):
        rng = np.random.default_rng(seed)
        while True:
            self.s = rng.integers(-4, 5, 2816)
            turns = [rotations(self.s[i:i + 256]) for i in range(0, 2816, 256)]
            gamma = sum((1 if i < 5 else 16) * (m.T @ m[:, 0]) for i, m in enumerate(turns))[:128]
            if gamma[0] <= SET["caps"][0] and (gamma[1:] ** 2).sum() <= SET["caps"][1]:
                break
        self.f, self.points, self.gamma, self.turns = f, list(range(1, n + 1)), 25 * gamma, np.concatenate(turns).astype(np.float64)
        self.public = Public(rng.bytes(32), lambda matrix: (matrix.times(self.s[:1280]) + self.s[1280:]) % Q, cut)
        self.stored = dict(gamma=share(self.gamma % P, f, self.points, P, rng), s1=share(self.s[:1280] % Q, f, self.points, Q, rng))
        self.keys = {(i, j): rng.bytes(32) for i in self.points for j in self.points if i < j}

    def deal(self, seed, kind, t, size, drop):
        """One batch for all parties. The signers are the first t. It gives the public part and the holders, with 0 for the coordinator."""
        rng, coins, f, (dp, dq) = np.random.default_rng(seed), random.Random(repr(seed)), self.f, DEGREES[kind]
        x = np.rint(rng.normal(0, VAR**0.5, (size, 2816))).astype(np.int64)
        width = np.repeat([((2 * f + 1) / (f + 1) * e * e + (2 * f + 2) / 12) ** 0.5 for e in dither_width("small")], (1280, 1536))
        y = np.rint(x * (1 - 1 / P) / (2 * SCALE) + rng.normal(0, 1, x.shape) * width).astype(np.int64)
        self.y_hat, self.r = rng.integers(0, Q, x.shape), [coins.randrange(P) for _ in range(size)]
        u = ((SCALE * x).astype(np.float64) @ self.turns).astype(np.int64)
        self.u = [np.append(u[a], noise(coins.getrandbits) + self.r[a]) for a in range(size)]
        y_pub = (y - self.y_hat) % Q
        image = lambda v: (self.public.matrix.times(v[:, :1280].T).T + v[:, 1280:]) % Q
        self.batch = SimpleNamespace(name=rng.bytes(64), kind=kind, size=size, holders=self.points, signers=self.points[:t], f=f,
                                     public=self.public, y_pub=y_pub, w_pub=image(y_pub), drop=drop)
        self.w = image(y % Q)
        uniform = lambda n, m: share(rng.integers(0, m, n), f, self.points, m, rng)
        once = dict(self.stored, mac_w=uniform(1536, Q), mac=uniform(dp, P))
        each = [dict(y=share(self.y_hat[a], f, self.points, Q, rng), u=share(self.u[a] % P, f, self.points, P, rng),
                     cell=share((np.arange(120) == self.r[a] >> 37).astype(np.int64), f, self.points, P, rng),
                     phi=uniform(dp, P), phi_w=uniform(dq, Q), a=uniform(1280, P), a_j=uniform(dq * t, Q)) for a in range(size)]
        for values in each:
            values["nest"] = uniform(1280 if drop == "nested mask" else 0, Q)
        mine = lambda values, i: {name: x[i] for name, x in values.items()}
        keys = lambda i: {j: self.keys[min(i, j), max(i, j)] for j in self.points if i and j != i}
        return self.batch, {i: Holder(i, self.batch, keys(i), mine(once, i), [mine(x, i) for x in each]) for i in [0] + self.points}

    def v(self, a, pick):
        on_u, on_gamma = factors(pick)
        return int(on_u @ self.u[a] + on_gamma @ self.gamma) % P

    def b(self, a, pick):
        return admits(self.v(a, pick), self.r[a] >> 37, SET["window"])

    def z(self, a, pick):
        return (self.y_hat[a, :1280] + (pick.turns @ self.s[:1280].reshape(5, 256).T).T.reshape(-1)) % Q

    def steered(self, a, message, pick):
        """Is the challenge another one than the pick on the true commitment?"""
        return not np.array_equal(pick.c, self.public.pick(self.public.mu(message), self.w[a]).c)


class View:
    """What a signer reads from the request and the replies. All of it is public, so the adversary can follow the view of each signer."""

    def __init__(self, batch, attempts, message):
        self.batch, self.round, self.mu = batch, 1, batch.public.mu(message)
        self.context = digest("th", batch.name, attempts, message, batch.kind)
        self.left = [SimpleNamespace(a=a) for a in attempts]

    def take(self, reply):
        batch, four, used = self.batch, self.batch.kind == "four", []
        for e, p, q in zip(self.left, *reply):
            if self.round == 1:
                e.w, e.chi = q[:1536], q[1536:]
                e.pick = batch.public.pick(self.mu, e.w + batch.w_pub[e.a])
                used.append([e.a, e.pick.c, e.pick.auto, e.w if four else NONE] if e.pick else [])
            elif self.round == 2:
                e.v = int(p[0])
                e.cells = np.array([admits(e.v, j, SET["window"]) for j in range(120)], dtype=np.int64)
                e.o_w, e.sums = (q, None) if four else (None, q)
                used.append([e.v, e.cells, e.o_w] if four else [e.cells])
            else:
                e.o, e.sums = p, q
                used.append([e.o])
        self.left = [e for e in self.left if e.pick]
        self.round += 1
        if batch.drop != "new contexts":
            self.context = digest("context", self.context, *([] if batch.drop == "replies in contexts" else [used, reply]))


class Holder:
    """The shares of one holder of a batch, its deposit, and its share of each sum before the pad."""

    def __init__(self, i, batch, keys, once, each):
        self.i, self.batch, self.keys, self.once, self.each = i, batch, keys, once, each
        y = np.array([x["y"] for x in each])
        for x, w in zip(each, (batch.public.matrix.times(y[:, :1280].T).T + y[:, 1280:]) % Q):
            x["w"] = w
        self.lp, self.lq = (weight(batch.signers, i, 0, m) if i in batch.signers else 0 for m in (P, Q))

    def term(self):
        """Algorithm 1 of helped Moulin: local products, the weight among the 2f + 1 least holders, and a pad over all holders."""
        batch, mac = self.batch, self.once["mac"]
        with_mac = lambda x: mul(x[:, None], mac, P).reshape(-1)
        on_p, on_q = [with_mac(self.once["gamma"])], []
        for x in self.each:
            on_p += [with_mac(x["u"]), with_mac(x["cell"]), times(x["a"], x["phi"], P)]
            on_q += [inner(self.once["mac_w"], x["w"], 8), times(x["nest" if batch.drop == "nested mask" else "a_j"], x["phi_w"], Q)]
        base, context, out = batch.holders[:2 * batch.f + 1], digest("deposit", batch.name), []
        for values, m in ((np.concatenate(on_p), P), (np.concatenate(on_q), Q)):
            w = weight(base, self.i, 0, m) if self.i in base else 0
            out.append((mul(values, w, m) + pad(self.i, dict.fromkeys(self.keys, context), self.keys, m, len(values))) % m)
        return out

    def keep(self, term):
        """A signer keeps its term, and the coordinator the sum of the helpers' terms."""
        self.once["mac gamma"] = term[0][:512].reshape(128, 4)
        for x, p, q in zip(self.each, term[0][512:].reshape(len(self.each), -1), term[1].reshape(len(self.each), -1)):
            x["mac u"], x["mac cell"], x["a phi"] = p[:1028].reshape(257, 4), p[1028:1508].reshape(120, 4), p[1508:]
            x["mac_w w"], x["key phi_w"] = q[:8], q[8:]

    def row(self, view, e):
        """The share for one attempt in the round of the view, modulo P and modulo q."""
        x, once, lp, lq, drop = self.each[e.a], self.once, self.lp, self.lq, self.batch.drop
        four, r = self.batch.kind == "four", view.round
        if r == 1:
            chi = NONE if four else (inner(once["mac_w"], x["w"], 16) - x["phi_w"]) % Q
            return NONE, np.append(x["w"], chi) * lq % Q
        on_u, on_gamma = factors(e.pick)
        v = int((on_u * x["u"] % P).sum() + (on_gamma * once["gamma"] % P).sum()) % P
        if r == 2 and four:
            return np.array([v * lp % P]), (x["mac_w w"] - lq * (inner(once["mac_w"], e.w, 8) + x["phi_w"])) % Q
        if r == 2:
            delta_w = (x["phi_w"] + e.chi - inner(once["mac_w"], e.w, 16)) % Q
            return np.array([v * lp % P]), times(x["a_j"], delta_w, Q) * lq % Q
        factor = 0 if drop == "Z" else 1
        if r == 3 and four:
            mac = mul(once["mac"], lp, P)
            on_v = (on_u[:, None] * x["mac u"] % P).sum(0) + (on_gamma[:, None] * once["mac gamma"] % P).sum(0) - mul(mac, e.v, P)
            delta = on_v * (drop != "check on v") + turned((e.cells @ x["mac cell"] - mac) % P, factor, P)
            verdicts = NONE if drop == "nested mask" else (x["key phi_w"] + times(x["a_j"], e.o_w, Q) * lq) % Q
            return (delta - mul(x["phi"], lp, P)) % P, verdicts
        z = (x["y"][:1280] + (e.pick.turns @ once["s1"].reshape(5, 256).T).T.reshape(-1)) % Q * lq % Q
        if four:
            late = NONE
            if drop == "nested mask":
                nest = (x["key phi_w"] + times(x["nest"], e.o_w, Q) * lq) % Q
                z, late = ((z + nest) % Q, NONE) if self.i else (z, nest)  # the coordinator adds its part after the sum modulo P
            return (z + x["a phi"] + mul(times(x["a"], e.o, P), lp, P)) % P, late
        delta = np.zeros(8, dtype=np.int64)
        delta[0] = (v - e.v) * (drop != "check on v")
        delta[factor] += int(e.cells @ x["cell"]) - 1
        return (z + mul(times(x["a"], delta % P, P), lp, P)) % P, NONE

    def shares(self, view):
        rows = [self.row(view, e) for e in view.left]
        return [np.array([r[k] for r in rows], dtype=np.int64) for k in (0, 1)]

    def padded(self, shares, contexts):
        return [(x + pad(self.i, contexts, self.keys, m, x.size).reshape(x.shape)) % m for x, m in zip(shares, (P, Q))]


class Refused(Exception):
    pass


class Signer:
    """An honest signer. It answers each round of a phase once. The list plain holds its shares before the pads, for a judge."""

    def __init__(self, holder):
        self.holder, self.batch, self.unused, self.approved, self.view = holder, holder.batch, set(range(holder.batch.size)), set(), None
        d = DEGREES[self.batch.kind][1]
        self.last = 4 if self.batch.kind == "four" else 3
        self.place = slice(d * self.batch.signers.index(holder.i), d * self.batch.signers.index(holder.i) + d)

    def start(self, attempts, message):
        rises = self.batch.drop == "rising list" or all(a < b for a, b in zip(attempts, attempts[1:]))
        if not (message in self.approved and attempts and rises and all(a in self.unused for a in attempts)):
            raise Refused("Fresh")
        self.unused -= set(attempts)
        self.view, self.plain = View(self.batch, attempts, message), []
        return self.send()

    def answer(self, reply):
        if self.view is None or any(x.shape != y.shape or (x < 0).any() or (x >= m).any() for x, y, m in zip(reply, self.sent, (P, Q))):
            raise Refused("Form")
        self.view.take(reply)
        return self.send() if self.view.left else None

    def send(self):
        view, drop = self.view, self.batch.drop
        shares = self.holder.shares(view)
        self.plain.append(shares)
        self.sent = self.holder.padded(shares, {j: view.context for j in self.batch.signers if j != self.holder.i})
        if view.round == self.last - 1 and drop != "nested mask":
            self.kept = np.zeros_like(self.sent[1][:, self.place])
            if drop != "kept share":
                self.kept, self.sent[1][:, self.place] = self.sent[1][:, self.place].copy(), 0
        if view.round == self.last:
            self.view = None
            if drop not in ("verdict", "nested mask") and any(((e.sums[self.place] + k) % Q).any() for e, k in zip(view.left, self.kept)):
                return [np.zeros_like(x) for x in self.sent]
        return self.sent


class Adversary:
    """The coordinator and the corrupt holders of one batch. A move turns the sum of a round into one reply for each
    honest signer and one for view 0, which the adversary's own shares follow. After the last round it may change the sum that it reads."""

    def __init__(self, batch, honest, own, terms):
        self.batch, self.honest, self.own, self.public = batch, honest, own, batch.public
        if batch.kind == "four":
            own[0].keep([sum(t[k] for t in terms) % m for k, m in enumerate((P, Q))])

    def same(self, reply):
        return {i: reply for i in [0, *self.honest]}

    def total(self):
        """The sum of a round. Corrupt signers form their shares on view 0, and pad toward each honest signer on that signer's context."""
        silent = [i for i, x in self.heard[-1].items() if not (x[0].any() or x[1].any())]
        contexts = {i: self.views[i].context for i in self.honest if i not in silent}
        self.contexts.append(contexts)
        parts = [h.padded(h.shares(self.views[0]), contexts if i else {}) for i, h in self.own.items() if i == 0 or i in self.batch.signers]
        late = parts[0][1] if self.views[0].round == 4 else None
        parts += self.heard[-1].values()
        return [sum(x[0] for x in parts) % P, late if late is not None else sum(x[1] for x in parts) % Q]

    def run(self, attempts, message, move):
        """Gives, for each attempt left, its entry in view 0, the last sum modulo P and the response that this sum shows."""
        self.message, self.views = message, {i: View(self.batch, attempts, message) for i in [0, *self.honest]}
        self.heard, self.sums, self.contexts = [{i: s.start(attempts, message) for i, s in self.honest.items()}], [], []
        last = 4 if self.batch.kind == "four" else 3
        for r in range(1, last):
            self.sums.append(self.total())
            replies = move(self, r, [x.copy() for x in self.sums[-1]])
            for i, view in self.views.items():
                view.take(replies[i])
            if not all(view.left for view in self.views.values()):
                return []
            self.heard.append({i: s.answer(replies[i]) for i, s in self.honest.items()})
        sums, late = move(self, last, self.total())[0]
        return [(e, x, (x % Q + (y if len(y) else 0)) % Q) for e, x, y in zip(self.views[0].left, sums, late)]

    def point(self, values, i, m):
        """A sharing at an honest place i is V(i) times its secret plus a part that the f corrupt points give. Gives both."""
        nodes = [c for c in self.own if c]
        assert len(nodes) == self.batch.f
        known = sum(mul(values(self.own[c]), weight([0, *nodes], c, i, m), m) for c in nodes) % m
        return weight([0, *nodes], 0, i, m), known


def prepare(truth, seed, kind, t, size, corrupt, drop=None):
    """A batch with its deposit. Honest helpers send their terms and leave."""
    assert drop is None or drop in RULES
    truth.public.picks.clear()
    truth.public.granted.clear()
    batch, holders = truth.deal(seed, kind, t, size, drop)
    terms = []
    if kind == "four":
        for i in batch.holders:
            term = holders[i].term()
            holders[i].keep(term) if i in batch.signers else terms.append(term)
        terms = terms or [[np.zeros_like(x) for x in term]]
    honest = {i: Signer(holders[i]) for i in batch.signers if i not in corrupt}
    return Adversary(batch, honest, {i: holders[i] for i in [0, *corrupt]}, terms)
