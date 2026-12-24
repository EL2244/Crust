"""Parties for randomness-faults-pieces.py, randomness-faults-sign-bit.py and randomness-nilas-vouch-fault.py: the signers of the reference programs of Rime and Nilas, with a memory that a fault can strike
and with the check of the own piece (Table D of proofs/rime.md and Table D of proofs/nilas.md)."""
import hashlib
import importlib
import io
import sys
from functools import cache, lru_cache
from math import isqrt, lcm
from pathlib import Path
from types import SimpleNamespace as Obj

import numpy as np
from Cryptodome.Hash import cSHAKE256
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

import _mldsa65 as M

NOTE = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(NOTE / "code" / "rime" / "reference"), str(NOTE / "specs" / "reference")]
fips, core, keygen, sign, suites, honest, N = map(importlib.import_module, "fips core keygen sign suites honest nilas".split())
q, le, times = core.q, core.le, core.times
STOP = 3      # failed checks after which a party with the rule "stop" ends


class Stream:
    """G of the reference of Nilas, from a library."""

    def __init__(self, label, x): self.source, self.left = cSHAKE256.new(x, custom=N.PREFIX + label.encode()), io.BytesIO()

    def read(self, n):
        out = self.left.read(n)
        if len(out) < n:
            self.left = io.BytesIO(self.source.read(max(n, 4096)))
            out += self.left.read(n - len(out))
        return out


N.G = Stream


class Faulty:
    """fault names what goes wrong at each run of the step that it strikes. check is "", "kept" (as in Table D), "again" (the commitment is
    formed again from working memory) or "shared" (the check reads the weights of the product). stop says whether the party ends after STOP failed checks."""

    def arm(self, fault="", check="kept", stop=""): self.fault, self.check, self.stop, self.failed, self.left = fault, check, stop, 0, []
    def hit(self, name): return name in self.fault.split(" + ")
    def ended(self): return self.stop and self.failed >= STOP

    def product(self, c, s1, y1):
        """y + c s1 over the integers, with the faults that strike after the commitment. It gives the values as memory then holds them."""
        c, s1, y1 = c.copy(), s1.copy(), y1.copy()
        if self.hit("wrong sign"):
            c[np.flatnonzero(c)[0]] *= -1
        if self.hit("changed share"):
            s1[2, 17] += 8
        if self.hit("changed nonce"):
            y1[0, 5] ^= 512
        if self.hit("wiped nonce"):
            y1 = 0 * y1
        v = M.zmul(c, s1)
        if self.hit("dropped polynomial"):
            v[3] = 0
        if self.hit("low bit"):
            v[0, 0] &= ~1
        for bits in (32, 18):
            if self.hit("sign bit of %d" % bits):      # The top bit of a word in two's complement is stuck at 0.
                v[0, 0] &= (1 << bits - 1) - 1
        return Obj(c=c, s1=s1, y1=y1, v=v, y_added=y1 * (not self.hit("skipped nonce")))

    def verdict(self, passed):
        """True if the piece may leave."""
        self.failed += not passed
        return passed


def ball(build, c):
    """The map from the hash to c, in a build of this name. All steps of the party read it."""
    c, j = c.copy(), np.flatnonzero(c)[0]
    c[j] = {"build flips a sign": -c[j], "build drops a term": 0}.get(build, c[j])
    return c


def stock_verifies(pk, ctx, message, sig):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, message, context=ctx)
        return True
    except InvalidSignature:
        return False


def forges(pk, s1, rng):
    """Signs a message that nobody approved from s1 and the public key alone, for the verifier of the package cryptography."""
    if s1 is None or np.abs(s1).max() > 5000:
        return False
    A, t1, mu = M.expand_a(pk[:32]), M.unpack(pk[32:], 10).reshape(6, 256), M.message_hash(pk, b"never approved")
    for _ in range(100):
        y = rng.integers(-2**18, 2**18, (5, 256))
        w1 = M.high(M.apply(A, y))
        ct, c = M.challenge(mu, w1)
        if sig := M.finish(A, t1, w1, ct, c, y + M.zmul(c, s1)):
            return stock_verifies(pk, b"", b"never approved", sig)
    return False


# Rime, suite 2 (accept bits first).

ALL_OFFSETS, STEER, BALL = core._best_offset, core.steer, fips.sample_in_ball


def first_offsets(P, rho, w):
    """Steering on 16 offsets in place of 4,096, for the long plays. The specification allows any public score."""
    a0, a1, turns = core.columns(P.suite.level, rho)
    w, r = core.phase(np.frombuffer(w, np.int64)), (isqrt(P.hid**2 + P.dsa.tau * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    near = core.excess(r, (turns[:16] + core.coarse(w + a1).astype(np.int16)) % 256 - 128).astype(np.float32)
    e = int(np.argmin(np.einsum("ep,ep->e", near, near)))
    return e, w + a1 + core.rotate(a0, e)


@lru_cache(64)
def steered(gid, mu, w, short, build):
    """Steer in a build of this name. Parties with equal builds compute the same public value."""
    core._best_offset, fips.sample_in_ball = first_offsets if short else ALL_OFFSETS, lambda level, x: ball(build, BALL(level, x))
    pick = STEER(GROUPS[gid], mu, np.frombuffer(w, np.int64))
    fips.sample_in_ball = BALL
    return pick


def steer(build): return lambda g, mu, w: steered(g.gid, mu, w.tobytes(), SHORT[0], build)


def shorten():
    """For the long plays, after key generation: fewer offsets, and SHAKE256 in place of KMACXOF256 for nonces, coins, pads and masks."""
    SHORT[0] = True
    core.F = sign.F = lambda key, purpose, counter, label: hashlib.shake_256(key + le(purpose, 1) + le(counter, 4) + label).digest(136)


GROUPS, SHORT = {}, [False]
sign.steer = steer("")


class RimeSigner(Faulty, sign.Signer):
    def __init__(self, a):
        super().__init__(a)
        self.arm()
        self.old, self.masks_read_c = {}, False

    def take(self, r, step):
        hd = r.take(64)
        core.require(hd in self.states and (self.states[hd].step == step or self.hit("no test of the step")) and not self.ended(), "no state for this step")  # (V11)
        return self.states[hd] if self.hit("no erasure") else self.states.pop(hd)

    def sign(self, request):
        sign.steer = steer(self.fault if self.fault.startswith("build") else "")
        try:
            return super().sign(request)
        finally:
            sign.steer = steer("")

    def weight(self, L, S, U, wrong): return L // len(set(S) - set(U)) * (2 if wrong and U == (3,) else 1)

    def nonce(self, s, k):
        """The state keeps each nonce and its image from Commit on."""
        if k not in vars(s).setdefault("y", {}):
            V = self.P.places[0].V
            y = super().nonce(s, k, (32 * V // 4096, V // 4096) if self.hit("narrow nonce") else None)
            y = self.old.setdefault(k, y) if self.hit("replayed nonce") else y
            s.y[k] = y, core.image(self.P, self.g.rho, y)
        return s.y[k][0]

    def reveal(self, request, approves): return super().reveal(request, (lambda *word: True) if self.hit("approval") else approves)

    def set_flags(self, s, nonces):
        super().set_flags(s, nonces)
        s.due = s.flags.copy()
        if self.hit("accept test"):
            s.flags[list(nonces)] = 1
        return core.pack(s.flags, 1)

    def responses(self, s, nonces, wanted):
        P, a, out = self.P, self.a, b""
        shat = core.scale(P, sum(self.weight(P.L, s.S, U, self.hit("wrong weight")) * x for U, x in a.pieces.items()))
        for k in map(int, np.flatnonzero(wanted)):
            m = self.product(s.picks[k].c, shat[:1280].reshape(5, 256), s.y[k][0][:1280].reshape(5, 256))
            z = (m.y_added + m.v % q * pow(P.L, -1, q)).flatten() % q
            if self.check and not self.hit("skipped check") and not self.verdict(self.tests(s, k, m, shat[1280:], z)):
                self.states.clear()      # The host ends the process.
                self.failed *= self.stop != "in memory"
                raise core.Abort("the own check")
            label = core.H(P, b"mask", [s.lb, le(k, 2)] + [s.picks[k].c.tobytes()] * self.masks_read_c)
            for j in s.S:
                if j != self.i:
                    z = z + (1 if j > self.i else -1) * core.mask(P, a.pair[j], self.i, j, label)
            out += core.pack_mod_q(z % q)
        self.left += [bool(s.due[k]) for k in np.flatnonzero(wanted)]
        return out

    def tests(self, s, k, m, shat2, z):
        P, g = self.P, self.g
        L = lcm(*range(1, min(P.T, P.N - P.T + 1) + 1))
        strings = [p.ctilde if p else bytes(48) for p in s.picks]
        c = ball(self.fault, BALL(65, strings[k]))
        shared = self.check == "shared" and self.hit("wrong weight")      # Table D forms the weights by code of its own, and this form does not.
        t = sum(self.weight(L, s.S, U, shared) * g.images[U] for U in core.subsets(P.N, P.T - 1) if self.i not in U) % q
        y2 = s.y[k][0][1280:]
        w = s.y[k][1] if self.check != "again" else core.image(P, g.rho, np.concatenate([m.y1.flatten(), y2]))
        one, two = L * m.y1.flatten() + times(c, m.s1.flatten()), L * y2 + times(c, shat2 // 4)
        both = np.concatenate([one, two])
        return bool(L == P.L and core.H(P, b"challenges", [s.ssid, b"".join(strings)]) == s.lb and (c == m.c).all() and not ((one - L * z) % q).any()
                    and not (shat2 % 4).any() and np.abs(both).max() <= L * isqrt(1152 * P.places[0].V)
                    and (core.image(P, g.rho, both) == (L * w + times(c, t)) % q).all())


@cache
def rime_key(T, N_, K, name):
    P = suites.params(suites.suite_of(2 + suites.FEWER), T, N_, K)
    world = honest.World(b"faults %d %d %d" % (T, N_, name))
    seeds, data = world.make_key(P)
    shares = {i: keygen.recover(x, world.description, data) for i, x in seeds.items()}
    GROUPS[shares[1].g.gid] = shares[1].g
    return shares


class Rime:
    """A group, with the coordinator of the reference. Party 2 is honest and faulty. An idle party 1 commits to cells of zero and never signs."""
    name = "Rime"

    def __init__(self, seed, T=2, N_=2, K=4, key=0, idle=False):
        self.rng, self.shares, self.idle = np.random.default_rng(seed), rime_key(T, N_, K, key), idle
        self.g, self.S, self.words = self.shares[1].g, (1, 2), {b"approved"}
        self.pk, self.p = self.g.pk, {i: RimeSigner(self.shares[i]) for i in self.S}
        self.faulty = self.p[2]

    def true(self, i): return core.share(self.g.P, self.shares[i].pieces, i, self.S)[:1280].reshape(5, 256)

    def commit(self):
        co = sign.Session(self.g, {i: x.offer(self.rng.bytes(48)) for i, x in self.p.items()})
        asks, co.sd = co.commit_requests({i: self.rng.bytes(32) for i in self.S}), self.rng.bytes(48)
        cm, pad = sign.commitment(self.g, 1, co.sd)
        co.take_commitments({i: cm + core.pack(pad, 10) + bytes(64) if i == 1 and self.idle else self.p[i].commit(b, self.rng.bytes(48)) for i, b in asks.items()})
        return co

    def flags(self, co, message):
        """Reveal and Sign. Party 1 approves all that it is asked."""
        asks = co.reveal_requests(b"", message)
        says = lambda i: lambda gid, S, ctx, m: i == 1 or m in self.words
        asks = co.sign_requests({i: co.sd if i == 1 and self.idle else self.p[i].reveal(b, says(i)) for i, b in asks.items()})
        return {i: self.p[i].sign(b) for i, b in asks.items() if i == 2 or not self.idle}

    def piece(self, co=None, message=b"approved", want=None):
        """One piece of party 2 is asked for. It gives the challenge, the place, and the piece less the mask that party 1 can form, or None for a refusal."""
        while True:
            now = co or self.commit()
            bits = core.unpack(self.flags(now, message)[2], 1)[:self.g.P.K] * [bool(p) for p in now.picks]
            self.p[1].states.clear()
            k = int(np.argmax(bits)) if want is None else want
            if bits[k] or co:
                break
        if not bits[k]:
            return None, k, None
        try:
            z = core.unpack(self.p[2].respond(now.m[2].hd + core.pack(np.arange(len(bits)) == k, 1)), 23)
        except core.Abort:
            return now.picks[k].c, k, None
        ssid = sign.session_id(self.g, now.mu, self.S, [m.cm for m in now.m.values()], core.pack(now.total, 10))
        lb = core.H(self.g.P, b"challenges", [ssid, b"".join(p.ctilde if p else bytes(48) for p in now.picks)])
        return now.picks[k].c, k, ((z + core.mask(self.g.P, self.shares[1].pair[2], 2, 1, core.H(self.g.P, b"mask", [lb, le(k, 2)]))) % q).reshape(5, 256)

    def signature(self, message):
        co = self.commit()
        asks = co.respond_requests(self.flags(co, message))
        return asks and co.finish({i: self.p[i].respond(b) for i, b in asks.items()})


# Nilas, 2 of 3.

@cache
def nilas_list():
    sk = {i: N.KeyGen_internal(bytes([i] * 32)) for i in (1, 2, 3)}
    return sk, bytes([65, 2, 3]) + le(1000, 8) + b"".join(k.pk for k in sk.values())


class NilasParty(Faulty, Obj):
    """Offer, Open, Finish and Reveal are those of the reference. Offer and Commit also keep the image and the committed vector."""

    def offer_(self, seed):
        reply = N.Offer(self, seed)
        self.image = (N.unpack(reply[64:], 23) - N.padded("share", self.lst.lid + bytes([self.i]) + self.offer[2], 0)[1]) % q
        return reply

    def open_(self, request, terms):
        op = N.Open(self, request, terms)
        self.image = N.X(self.opened[3][self.p], self.image) % q
        return op

    def commit(self, seed):
        row, draw = self.lst.row, N.Draw
        N.need(not self.ended(), "the run has ended")
        if self.hit("narrow nonce"):
            N.Draw = lambda st, u, n: draw(st, u, n) // 64
        if self.hit("replayed nonce"):
            N.Draw = lambda st, u, n: self.old.setdefault(n, draw(st, u, n))
        try:
            reply, nonce = N.Commit(self, seed)
        finally:
            N.Draw = draw
        self.kept[reply[:64]] = (N.unpack(reply[64:], row.bw) - N.padded("nonce", self.kid + bytes([self.i]) + nonce[0][3], row.bw)[1]) % (1 << row.bw)
        return reply, nonce

    def answer(self, bound, ops):
        N.need(bound and not self.ended(), "the nonce is spent, or the run has ended")
        (maker, kid, y1, mu, salt, F, total), row = bound.pop(), self.lst.row
        N.need(maker is self and kid == self.kid, "another run bound this nonce")
        g, (_, _, ctilde, c) = N.challenge_of(self.lst, self.kid, self.S, mu, salt, F, total, ops)
        c, turn = ball(self.fault, c), (g[self.p] + self.hit("shared rotation")) % 512
        e, waiting = N.Charge(c), self.revealed - self.answered - 1
        N.need(N.fits(self.ledger, e, waiting, row), "budget spent")
        self.ledger, self.answered = self.ledger + e * (not self.hit("ledger")), self.answered + 1
        m = self.product(c, self.s1, y1)
        reply = N.pack((N.X(turn, m.y_added) + m.v + (1 << row.bz - 1)) % (1 << row.bz), row.bz)
        vector = self.kept.pop(F[self.p])
        if self.check and not self.hit("skipped check"):
            if self.check == "again":      # The second part of the nonce is erased, so the check forms A y alone, which its bounds admit.
                vector = N.Enc(N.matvec(N.ExpandA(N.rho()), m.y1), row.bw)
            z = N.unpack(reply, row.bz) - (1 << row.bz - 1)
            N.need(self.verdict(N.TestResponse(z, turn, vector, ball(self.fault, N.SampleInBall(ctilde)), self.image, row)), "the own check")
        self.left.append(e)
        return reply


class Nilas:
    """One key of parties 1 and 2, with a coordinator as the specification has it. Party 2 is honest and faulty."""
    name = "Nilas"

    def __init__(self, seed, budget=None):
        self.rng, (sk, raw) = np.random.default_rng(seed), nilas_list()
        lst = self.lst = N.parse_list(raw)
        if budget:
            lst.row = Obj(**vars(lst.row) | {"B": budget})
        self.S, terms, salt = bytes([1, 2]), le(1, 8) + le(900, 8) + b"\0", self.rng.bytes(32)
        self.p = {i: NilasParty(sk=sk[i], lasting=self.rng.bytes(64), lst=lst, i=i, kept={}, old={}) for i in self.S}
        [x.arm() for x in self.p.values()]
        offers = [x.offer_(self.rng.bytes(64)) for x in self.p.values()]
        F = [o[:64] for o in offers]
        self.kid = N.key_id(lst, self.S, F, salt, terms)
        a = N.exponents(N.G("turn", self.kid), 2)
        total = sum(N.X(e, N.unpack(o[64:], 23)) for e, o in zip(a, offers)) % q
        ops = [x.open_(terms + self.S + b"".join(F) + salt + N.pack(total, 23), terms) for x in self.p.values()]
        self.pk = N.rho() + N.pack(N.Power2Round(N.OpenSum("share", lst.lid, self.S, F, ops, a, total, 0))[0], 10)
        [N.Finish(x, ops, self.rng.bytes(32)) for x in self.p.values()]
        self.faulty = self.p[2]

    def true(self, i): return self.p[i].s1

    def session(self, message):
        row, salt = self.lst.row, self.rng.bytes(32)
        made = [x.commit(self.rng.bytes(64)) for x in self.p.values()]
        F, mu = [m[0][:64] for m in made], N.mu_of(N.H(self.pk, 64), b"", message)
        g = N.exponents(N.G("spin", self.kid + mu + salt + b"".join(F)), 2)
        total = sum(N.X(e, N.unpack(m[0][64:], row.bw)) for e, m in zip(g, made)) % (1 << row.bw)
        request = salt + b"".join(F) + N.pack(total, row.bw) + b"\0" + message
        ops, bound = zip(*[N.Reveal(x, m[1], request, b"", message) for x, m in zip(self.p.values(), made)])
        return g, N.challenge_of(self.lst, self.kid, self.S, mu, salt, F, total, ops)[1], ops, bound

    def read(self, reply): return N.unpack(reply, self.lst.row.bz) - (1 << self.lst.row.bz - 1)

    def piece(self, message=b"approved"):
        """The challenge, the rotation of the nonce, and the piece of party 2 or None for a refusal."""
        g, ch, ops, bound = self.session(message)
        self.p[1].revealed -= 1      # The corrupt party keeps no count.
        try:
            return ch[3], g[1], self.read(self.p[2].answer(bound[1], ops))
        except N.Abort:
            return ch[3], g[1], None

    def signature(self, message):
        g, ch, ops, bound = self.session(message)
        return N.Combine([self.read(x.answer(b, ops)) for x, b in zip(self.p.values(), bound)], self.pk, ch, self.S, lambda j: True)


def group(design, seed, fault, check, stop="", **more):
    g = design(seed, **more)
    g.faulty.arm(fault, check, stop)
    return g


def long_group(design, seed, key, fault, stop=""):
    if design is Nilas:
        return group(Nilas, seed, fault, "kept", stop)
    g = group(Rime, seed, fault, "kept", stop, K=3, key=key, idle=True)
    shorten()
    return g


def row(c):
    """The first coefficient of c s is the inner product of row(c) with the first polynomial of s."""
    return M.conjugate(c)


def call(job): return job[0](*job[1:])
