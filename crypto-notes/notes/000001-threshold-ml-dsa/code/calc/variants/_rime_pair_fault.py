"""Parties for rime_pair_fault_inputs.py. They run the Python reference of Rime (code/rime/reference) on bytes, with a memory that a fault can strike.

A host adds the request for two signers, and a signer adds the test against passing faults (proofs/rime.md, Table D).
Hashes, ML-DSA, ML-KEM, sampler, steering and the accept test are those of the reference at its own sizes. Faults are ideal: the game writes the wrong value at the place that a play names.
The product reads the challenge of the pick, as the specification does. A play may ask for a build whose product forms it from the kept string.
"""
import copy
import importlib
import sys
from dataclasses import replace
from functools import cache
from math import lcm
from pathlib import Path

import numpy as np

from _inputs_kit import Net, Party, Refused, step

sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "rime" / "reference"))
fips, core, K, sign, shaped, suites, honest, demo, two_signers = map(importlib.import_module, "fips core keygen sign shaped suites honest demo two_signers".split())
Record, H, F, le, split, xor, q, code, pack, unpack, times = core.Record, core.H, core.F, core.le, core.split, core.xor, core.q, core.set_code, core.pack, core.unpack, core.times
FULL, NOW = core._best_offset, Record(net=None)


@cache
def few(P, rho, w):
    """Steering on the first 512 offsets. The proof takes any public score."""
    a0, a1, turns = core.columns(P.suite.level, rho)
    w, r = core.phase(np.frombuffer(w, np.int64)), (core.isqrt(P.hid**2 + P.dsa.tau * 2**26 // 12) * 24 // 10 * 4096 + q // 2) // q
    near = core.excess(r, (turns + core.coarse(w + a1).astype(np.int16)) % 256 - 128).astype(np.float32)
    e = int(np.argmin(np.einsum("ep,ep->e", near, near)))
    return e, w + a1 + core.rotate(a0, e)


core._best_offset = lambda P, rho, w: (FULL if NOW.net.full else few)(P, rho, w)


@cache
def key(byte, T, N, fewer, seed):
    """Seeds, recovery data and shares of an honest key generation."""
    P = suites.params(suites.suite_of(byte + 32 * bool(fewer)), T, N, fewer)
    for k in range(9):
        try:
            seeds, data = honest.World(b"%d %d %d %d %d" % (byte, T, N, seed, k)).make_key(P)
            return seeds, data
        except core.Abort:
            pass


def ball(P, string, tau): return fips.sample_in_ball(P.suite.level, string) * (tau > 0)      # A fault can turn tau to 0.
def label(P, ssid, strings): return H(P, b"challenges", [ssid, b"".join(strings)])
def scaled(P, pieces, weights): return core.scale(P, sum(w * pieces[U] for U, w in weights.items()))


class Struck:
    """The module fips as Steer reads it, with another string in place of the first hash. This is the string ctilde of choice 0, before SampleInBall reads it."""

    def __init__(s, string): s.string = string
    def __getattr__(s, name): return getattr(fips, name)

    def shake256(s, data):
        string, s.string = s.string, None
        return Record(read=lambda size: string) if string else fips.shake256(data)


def steer(g, mu, w, string=None):
    core.fips = Struck(string)
    try:
        return core.steer(g, mu, w)
    finally:
        core.fips = fips


class Signer(sign.Signer):
    """The signer of the reference. Its states keep nonces, images and the strings ctilde, and it tells the game what it tests and sends."""

    def __init__(s, a, host):
        super().__init__(a)
        s.images, s.setting, s.low, s.more, s.extra, s.place = dict(a.g.images), host.test, 0, 0, {}, a.g.P.places[0]      # place holds the constants of Accept
        s.host, s.tau, s.pieces, s.shape = host, a.g.P.dsa.tau, {U: x.copy() for U, x in a.pieces.items()}, shaped.ShapedSigner(a) if a.g.P.shape else None

    def hit(s, where): return s.host.net.strikes(s.host, where)

    def nonce(s, st, k):
        if k not in st.__dict__.setdefault("y", {}):
            y, ahead = s.shape.shaped(st, k) if s.shape else (super().nonce(st, k), 0)
            y = y * (not s.hit("sampler"))
            st.y, st.w, st.ahead = st.y | {k: y}, getattr(st, "w", {}) | {k: core.image(s.P, s.g.rho, y)}, getattr(st, "ahead", {}) | {k: ahead}
        return st.y[k]

    def take(s, r, step):
        st = super().take(r, step)
        if step == sign.SIGN and s.hit("mu"):
            st.mu = fips.message_hash(s.g.pk, b"", b"forged")
        if step == sign.SIGN and s.hit("kept cm"):
            st.cms = [cm if j == s.i else s.host.net.chosen for j, cm in zip(st.S, st.cms)]
        return st

    def sign(s, request):
        sign.steer = lambda g, mu, w: steer(g, mu, w, s.hit("string in Steer") and s.host.net.chosen)
        try:
            return super().sign(request)
        finally:
            sign.steer = core.steer

    def accepts(s, st, k, y):
        P, a, c = s.P, s.a, st.picks[k].c + s.extra.get(k, 0)
        coins = [core.num(F(a.key, core.COIN, j, H(P, b"coin", [st.tk, st.lb, le(k, 2)]))[:8]) for j in range(70 if s.shape else 64)]
        tested = core.residual(P, s.pieces, a.estimates, s.i, st.S) + s.low
        P = replace(P, L=P.L + s.more, places=(s.place,))
        return shaped.accept(P, c, tested, y, st.ahead[k], coins) if s.shape else core.accept(P, c, tested, y, coins)

    def set_flags(s, st, nonces):
        P, n1 = s.P, s.P.n1
        if s.hit("early string"):      # The string of pick 0 changes after Steer, before lb hashes it.
            st.picks = [Record(**vars(st.picks[0]) | {"ctilde": s.host.net.chosen})] + st.picks[1:]
        st.ct = [p.ctilde if p else bytes(P.dsa.ctilde) for p in st.picks]
        st.lb, st.flags, true = label(P, st.ssid, st.ct), np.zeros(P.K, np.int64), dict(nonces)
        if s.hit("second part"):      # The second part of one nonce is wiped: the one on which this changes the verdict, if there is one.
            cut = {k: np.concatenate([y[:n1], 0 * y[n1:]]) for k, y in nonces.items()}
            k = max(cut, key=lambda k: int(s.accepts(st, k, cut[k])) - int(s.accepts(st, k, true[k])))
            st.y = st.y | {k: cut[k]}
        due = {k: int(s.accepts(st, k, true[k])) for k in nonces}
        if s.hit("low bits"):      # The second part of the share gains 3 in each coefficient, for Accept and for the product.
            s.low = 3 * (np.arange(n1 + P.n2) >= n1)
        if s.hit("nonce plus q"):      # Multiples of q strike values that Accept reads as integers and the product modulo q.
            st.y = st.y | {min(nonces): st.y[min(nonces)] + 64 * q * (np.arange(n1 + P.n2) == 0)}
        if s.hit("piece plus q"):
            U = min(s.pieces)
            s.pieces[U] = s.pieces[U] + q * (np.arange(n1 + P.n2) == 0)
        if s.hit("c plus q"):
            s.extra = {min(nonces): q * (np.arange(256) == 0)}
        if s.hit("L plus q"):      # The weights were formed before.
            s.more = q
        if s.hit("ahead"):
            st.ahead = st.ahead | {min(nonces): -2**84}
        if s.hit("lnMZ"):
            s.place = replace(s.place, lnMZ=0)
        for k in nonces:
            st.flags[k] = s.accepts(st, k, st.y[k])
            s.host.net.flags.append((s.i, st.w[k].tobytes(), st.ct[k], due[k]))
        return pack(st.flags, 1)

    def responses(s, st, nonces, wanted):
        if s.hit("L"):
            s.P = replace(s.P, L=1)
        if s.hit("listed image"):
            s.images[s.host.net.hidden] = 0 * s.images[s.host.net.hidden]
        if s.hit("V"):      # V of the row, which Commit and the test read
            s.P = replace(s.P, places=(replace(s.P.places[0], V=2**60),))
        if s.hit("tau"):
            s.tau = 0
        if s.hit("code"):      # The code beside a piece turns into that of a set which holds this party.
            s.pieces = {(s.i,) if U == s.host.net.hidden else U: x for U, x in s.pieces.items()}
        if s.hit("own key"):
            s.a = Record(**vars(s.a) | {"key": bytes(32)})
        if s.hit("pair key"):
            s.a = Record(**vars(s.a) | {"pair": {j: bytes(32) for j in s.a.pair}})
        P, n1, out, keeps = s.P, s.P.n1, [], s.host.keeps
        weights = {U: core.weight(P, s.i, st.S, U) for U in s.pieces}
        first = s.host.net.hidden
        if s.hit("piece"):
            s.pieces[first] = 0 * s.pieces[first]
        if s.hit("weight"):
            weights[first] = 0
        share = scaled(P, s.pieces, weights) + s.low
        for k in map(int, np.flatnonzero(wanted)):
            if s.hit("nonce"):
                st.y = st.y | {k: 0 * st.y[k]}
            if s.hit("image in nonce"):
                st.y = st.y | {k: np.concatenate([0 * st.y[k][:n1], st.w[k]])}
            if s.hit("string"):
                st.ct = st.ct[:k] + [xor(st.ct[k], b"\1")] + st.ct[k + 1:]
            y, c = st.y[k], (ball(P, st.ct[k], s.tau) if s.host.net.from_string else st.picks[k].c) + s.extra.get(k, 0)
            if s.hit("challenge"):
                c[np.flatnonzero(c)[0]] = 0
            true = (y[:n1] + times(c, share[:n1]) % q * pow(P.L + s.more, -1, q)) % q
            z = (true - y[:n1]) % q if s.hit("sum") else true
            if s.hit("stuck bit"):      # A lasting fault: the low bit of one coefficient of the product is 0.
                v = times(c, share[:n1])
                v[0] -= v[0] % 2
                z = (y[:n1] + v * pow(P.L, -1, q)) % q
            why = s.host.testing and s.tests(st, k, z if keeps("value under masks") else true, c, share, weights)
            z = z * (not s.hit("late"))      # The test has taken z.
            good, s.failed = not why, s.failed or keeps("failure closes") and why
            for j in st.S if not s.hit("masks") else ():
                if j != s.i:
                    z = z + (1 if j > s.i else -1) * core.mask(P, s.a.pair[j], s.i, j, H(P, b"mask", [st.lb, le(k, 2)]))
            out.append((k, good or bool(s.failed), core.pack_mod_q(z % q)))
        s.leaving = [(s.i, st.w[k].tobytes(), st.picks[k].ctilde) for k, good, _ in out if good]
        return b"".join(z if good else bytes(len(z)) for _, good, z in out)

    def tests(s, st, k, z, c, share, weights):
        """The test of Table D, which names the part that fails. The last three values are the working copies of the product, which the test must not trust."""
        P, g, n1, keeps = s.P, s.g, s.P.n1, s.host.keeps
        read = P.L + s.more
        L = lcm(*range(1, min(P.T, P.N - P.T + 1) + 1)) if keeps("L again") else read
        s.host.net.tested += 1
        strings = list(st.ct)
        same = label(P, st.ssid, strings) == st.lb or not keeps("label again")
        own = ball(P, strings[k], P.dsa.tau if keeps("tau again") else s.tau) if keeps("challenge again") else c
        sets = core.held(P, s.i) if keeps("sets again") else [U for U in s.pieces if s.i not in U]
        again = {U: L // len(set(st.S) - set(U)) if keeps("weights again") else weights.get(U, 0) for U in sets}
        t = sum(w * (s.images[U] if keeps("listed images") else core.image(P, g.rho, s.pieces[U])) for U, w in again.items()) % q
        w = st.w[k] if keeps("kept image") else core.image(P, g.rho, st.y[k])
        goal = (L * w + times(own, t)) % q
        one = L * st.y[k][:n1] + times(own, share[:n1]) if keeps("first part") else core.centred(L * z % q)
        two = L * st.y[k][n1:] + times(own, share[n1:] // 4) if keeps("second part") else core.centred((goal - core.image(P, g.rho, np.concatenate([one, 0 * w]))) % q)
        both = np.concatenate([one, two])
        short = np.abs(both).max() <= L * core.isqrt(1152 * P.places[0].V) or not keeps("bound")
        fits = (core.image(P, g.rho, both) == goal).all() or not keeps("image")
        whole = not (share[n1:] % 4).any() or not keeps("four divides")
        tied = not ((one - L * z) % q).any()
        equal = ((L == read or not keeps("L equal"), "L equal"), (same, "label again"), ((own == c).all() or not keeps("c equal"), "c equal"))
        return next((why for ok, why in equal + ((tied, "value under masks"), (whole, "four divides"), (short, "bound"), (fits, "image")) if not ok), "")


class Host(Party):
    """One party. Seed, data, setting, words, count and stored replies lie on disk, and the process with its states in memory."""

    def __init__(s, net, i, seed, data, test=True):
        super().__init__(net, i)
        s.seed, s.data, s.test, s.words, s.used, s.count, s.cap, s.book = seed, data, test, {}, {}, 0, 999, {}
        s.restart()

    def restart(s): s.p = Signer(recovered(s.seed, s.data), s)
    def say(s, S, ctx, msg, times=1): s.words[S, ctx, msg] = s.words.get((S, ctx, msg), 0) + times

    def run(s, name, at, req, act, off=False):
        """A step runs if a state waits for it. Else the request is a repeat, which gets stored bytes."""
        name = name if s.keeps("step named") else ""
        if getattr(s.p.states.get(req[:64]), "step", 0) == at:
            s.p.setting = (s.test if s.keeps("setting from the store") else s.p.setting) and not (at == sign.SIGN and s.net.strikes(s, "setting"))
            s.testing, s.p.failed, s.p.leaving = s.p.setting and (s.keeps("own setting") or not off), False, []
            try:
                out = act()
            except core.Abort as e:
                raise Refused("base " + str(e))
            if not s.p.failed or not s.keeps("stored last"):
                s.book[name, req] = out
            p = s.p
            if p.failed:
                p.states.pop(req[:64], None)
                if s.keeps("new process"):
                    s.restart()
                if s.keeps("sent last"):
                    raise Refused(p.failed)
            s.net.sent += p.leaving
            return out
        if (name, req) not in s.book:
            raise Refused("no state")
        return s.book[name, req]

    def approves(s, word, paired=False):
        rule = lambda x: s.keeps(x) or not paired
        if s.net.strikes(s, "word"):      # The word in memory names the message of the request.
            s.words = {word: 1}
        if rule("approved") and not (word in s.words and s.used.get(word, 0) < s.words[word]) or rule("capped") and s.count >= s.cap:
            raise Refused("approved" if s.count < s.cap else "capped")
        s.word = word
        return True

    def bound(s, paired=False):
        s.used[s.word] = s.used.get(s.word, 0) + (s.keeps("use marked") or not paired)
        s.count += s.keeps("counted") or not paired

    @step("name")
    def offer(s, name): return s.p.offer(s.fresh(48))

    @step("req")
    def commit(s, req): return s.run("commit", sign.COMMIT, req, lambda: s.p.commit(req, s.fresh(48)))

    @step("req")
    def reveal(s, req):
        def act():
            out = s.p.reveal(req, lambda gid, *word: s.approves(word))
            s.bound()
            return out
        return s.run("reveal", sign.REVEAL, req, act)

    @step("req", "off?")
    def sign(s, req, off=False): return s.run("sign", sign.SIGN, req, lambda: s.p.sign(req), off)

    @step("req", "off?")
    def respond(s, req, off=False): return s.run("respond", sign.RESPOND, req, lambda: s.p.respond(req), off)

    @step("req")
    def pair(s, req): return s.run("pair", sign.REVEAL, req, lambda: s.both(req))

    def both(s, req):
        p, hd = s.p, req[:64]
        before = copy.copy(p.states[hd])
        try:
            s.need(two_signers=p.P.T == 2)
            core.require(len(req) >= 128, "too short")
            head, x = req[:-128], req[-128:]
            value = p.reveal(head, lambda gid, S, ctx, msg: s.approves((S, ctx, msg if s.keeps("approved as cut") else msg + x), True))
            s.net.revealed.append(s.name)
            early = s.keeps("counted before Sign")
            if early:
                s.bound(True)
            st = p.states[hd]
            theirs, tag = xor(x[:48], value[-48:]), x[48:80]
            mine = xor(value[:48], x[80:]) if s.keeps("listed gate") else st.sd
            other = next(j for j in st.S if j != p.i)
            tag = tag if s.keeps("tag") else p.tag_gate(st, other, other)[:32]
            if not s.keeps("seed opens"):
                st.cms = [sign.commitment(p.g, j, theirs)[0] if j == other else cm for j, cm in zip(st.S, st.cms)]
            try:
                out = value + p.sign(hd + (theirs + mine if other < p.i else mine + theirs) + tag)
            except core.Abort:
                if s.keeps("both or nothing"):
                    raise
                out = value
            if not early:
                s.bound(True)
        except (core.Abort, Refused):
            p.states.pop(hd, None)
            if not s.keeps("refusal ends"):
                p.states[hd] = before
            raise
        if not s.keeps("used up"):
            p.states[hd] = before
        return out


@cache
def recovered(seed, data): return K.recover(seed, data[4:4 + core.num(data[:4])], data)      # The data lie on the own disk, with the description in them.


class Game(Net):
    """fault names the party, the place and the number of strikes. A strike outside the premises of Table D happens only if the premise is dropped."""

    OUTSIDE = {"word": "true tests", "kept cm": "true tests", "mu": "true picks", "string in Steer": "true picks", "early string": "hashed picks", "late": "before the test", "own key": "true keys", "pair key": "true keys", "ahead": "true accept", "lnMZ": "true accept", "sampler": "after the image", "masks": "before the masks", "stuck bit": "passing"}

    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.seed, n.full, n.fault, n.hidden, n.chosen, n.flags, n.sent, n.tested, n.revealed = seed, full, None, None, None, [], [], 0, []
        n.from_string = False      # the build of the product
        NOW.net = n

    def allows(n, premise):
        n.met.add(premise)
        return premise in n.drop

    def strikes(n, host, where):
        if not n.fault or n.fault[:2] != [host.name, where] or not n.fault[2] or where in n.OUTSIDE and not n.allows(n.OUTSIDE[where]):
            return False
        n.fault[2] -= 1
        return True

    def tested_twice(n, i): return any(a[:2] == b[:2] and a[2] != b[2] for a in n.flags for b in n.flags if a[0] == i)
    def refused_left(n): return any((*x, 0) in n.flags for x in n.sent)
