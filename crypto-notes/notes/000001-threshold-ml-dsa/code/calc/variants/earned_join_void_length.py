"""A short void reply names an honest party: the void coin beside names in Rime with earned responses, on a fixed set.

Run: python3 earned_join_void_length.py   (about ten minutes)

Full sessions at 5 of 5 for the stock ML-DSA-65 verifier, with the processes, coordinator and lists of earned_names_inputs.py. A coin of chance 1/4 enters the chain as in Proposition J4 (a) of proofs/rime-earned-properties.md.
A reply to Respond is a string of bytes: 0 and 20 bits for each entry, or 1 and zeros. The rule (J6) gives both one length. With the rule dropped a void is the byte 1 alone.
Four cheaters run the honest code up to the flags and never send a void. The network shows them the length of the reply of party 4 and no byte of it. Then they answer, or one of them keeps silent.
Nonces, responses, the values of the chain and the verifier are real. Hashes, links and the dealt key are ideal, time is not modelled, and the coordinator names at 20 bits.
"""
import sys
from math import log, pi

import numpy as np

from _earned_names_chain import EXTRA, after, both, far, residue
from _earned_names_parties import Judge, Led, Named, Scene, held
from _inputs_kit import H, controls, step
from _rime_earned_lead import approve
from _rime_earned_public import ML, num

BITS, T, ROW = 2, 5, 1
STAY = 1 - 2.0 ** -BITS
def pack(z): return np.packbits((z[:, None] + 2 ** 19 >> np.arange(20) & 1).astype(np.uint8)).tobytes()
def unpack(b): return np.unpackbits(np.frombuffer(b, np.uint8)).reshape(-1, 20).astype(np.int64) @ (1 << np.arange(20)) - 2 ** 19


class Only(set):
    def add(s, x): return x == "a void is filled" and set.add(s, x)


class Scaled(dict):
    """Forecasts and first values carry the chance that no coin shows a void."""
    def __setitem__(d, name, e): super().__setitem__(name, dict(g=e["g"] * STAY ** T, pi=[e["pi"][0] * STAY ** T]))


class Stage(Scene):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.public, n.move, n.voids, n.silent = Only(), Scaled(), lambda size: True, 0, 0


class Coined(Named):
    cheats = False

    @step("cm", "js")
    def respond(s, cm, js):
        out = Named.respond.__wrapped__(s, cm, js)
        if out == "wait":
            return out
        void = lambda j: not s.cheats and num(H("void", s.states[cm]["tk"], j)) % 2 ** BITS == 0
        size = 20 * s.states[cm]["key"].row.n1 // 8
        return {j: b"\1" + bytes(size * s.keeps("a void is filled")) if void(j) else b"" if z is None else b"\0" + pack(z) for j, z in out.items()}


class Lists(Judge):
    @step("sid", "S", "name", "at", "p")
    def answered(s, sid, S, name, at, p):
        """The stage of responses, with the chance of a void in the bound on the variance."""
        s.enter(sid, "respond", at)
        x, one = s.net.public[name], np.arange(len(p)) == at
        slope = both(np.where(one, 1, p)) - both(np.where(one, 0, p))
        s.convicted |= {l for l, bad in zip(S, x["far"]) if bad}
        for a, l in enumerate(S):
            v = min(x["pi"][a] * (1 - x["pi"][a]), 1 / (2 * pi * (T - a - 1 + EXTRA)) + 1 - STAY)
            s.charge(sid, "responses", l, a, slope * (x["pi"][a + 1] - x["pi"][a]), v * np.array([1, 9 / 16]))


class Session(Led):
    def ask(x, j):
        """All requests leave, and the one to party 4 arrives first. Party 0 answers only if the move of the cheaters, on the length of this reply, says so."""
        n, J, t = x.n, x.J, x.n.tick()
        if any(J.least(c[0], t) < x.r.D for c in x.cms):
            return False
        n.caller, out = x.who, {}
        for p, c in list(zip(x.P, x.cms))[::-1]:
            J.leaves(cm=c[0], kind="respond", js=(j,))
            out[p.i] = p.respond(cm=c[0], js=[j]) if p.i or n.move(len(out[T - 1][j])) else None
            if out[p.i] == "wait":
                return J.waited(cm=c[0], who=x.who)
            J.note(c[0], "respond", t, out[p.i] and n.tick(), 1)
        if out[0] is None:
            n.silent += 1
            x.want.pop(0)
            return J.timer(0, x.who)
        x.replies = [out[l][j] for l in x.S]
        return True

    def combine(x, j):
        """The first byte of each reply is read once all are in. After a void the value of the attempt is 0."""
        k, (u, delta, pts), (w1, ct, c), size = x.k, x.part[j], x.pick[j], 1 + 20 * x.r.n1 // 8
        fits = lambda b: b[:1] == b"\0" and len(b) == size or b == b"\1" + bytes(x.n.uses("a void is filled", size - 1))
        x.J.convicted |= {l for l, b in zip(x.S, x.replies) if not fits(b)}
        zs = [unpack(b[1:]) if b[0] == 0 else None for b in x.replies]
        rho = [z is not None and residue(k, p, k.t[l], c, z) for l, p, z in zip(x.S, pts, zs)]
        upto = next((a for a, z in enumerate(zs) if z is None), T)
        value = after(k, u, delta, x.sets[j], c, x.J.centres(x.S), [np.concatenate([z, y]).astype(float) for z, y in zip(zs[:upto], rho)]) * STAY ** (T - np.arange(upto + 1))
        x.n.public[x.sid, j].update(pi=np.pad(value, (0, T - upto)), far=[z is not None and far(k, x.sets[j], z, y) for z, y in zip(zs, rho)])
        sig, at = k.combine(w1, ct, c, sum(zs) + u) if upto == T else None, x.counted.index(j)
        x.J.answered(sid=x.sid, S=x.S, name=(x.sid, j), at=at, p=x.p)
        x.p[at] = sig is not None
        x.n.voids += upto < T
        return sig


def lead(n, honest, count):
    """The honest coordinator reveals up to count sessions, oldest first, and stops at a name or a conviction. A message follows each signature."""
    k, want, stock, signed = held(ROW), {}, [], 0
    P, J = [n.start(i, [k], False, Coined) for i in range(T)], Lists(n, k)
    for p in P:
        p.cheats = p.i not in honest

    def fresh():
        x = Session(n, P, k, J, want, ("lead", J.epoch))
        assert x.commit() and x.open()
        return x
    for done in range(1, count + 1):
        msg, sig = b"message %d" % signed, None
        approve(P, k, msg)
        x = stock.pop(0) if stock else fresh()
        assert x.steer() and x.refine() and x.reveal(msg) and x.sign()
        for j in x.good:
            while (got := x.ask(j)) is False:
                stock.append(fresh())
            if not got or (sig := x.combine(j)):
                break
        assert not sig or ML.stock_verify(k.row.ps, k.pk, b"", msg, sig)
        signed += bool(sig)
        ended = [x] + [y for y in stock if y.who in J.closed]
        stock = [y for y in stock if y not in ended]
        for p, c in ((p, c) for y in ended for p, c in zip(P, y.cms)):      # the hosts let ended states expire
            n.log.pop(p.states[c[0]]["tk"], None)
            n.caller = p.states[c[0]]["account"]
            p.expire(cm=c[0])
        if J.named | J.convicted:
            break
    return J, done, signed


def frames(got, count):
    """The cheaters answer if the reply is short. While no reply has been shorter than another, they answer at the chance of a void. The play works if party 4 is named, and no cheater is named or convicted."""
    def play(n):
        sizes = set()

        def move(size):
            sizes.add(size)
            return size == min(sizes) if len(sizes) > 1 else n.rng.random() < 1 - STAY
        n.move = move
        J, done, signed = lead(n, (4,), count)
        got.append(("dropped" if n.drop else "kept", done, n.silent, n.voids, signed, sorted(J.named), sorted(J.convicted), sorted(J.suspects), J.peak / log(2)))
        return J.named | J.convicted == {4}
    return play


def answers(got, honest, count):
    """Each request is answered."""
    def play(n):
        J, done, signed = lead(n, honest, count)
        got.append(("dropped" if n.drop else "kept", done, n.silent, n.voids, signed, sorted(J.named), sorted(J.convicted), sorted(J.suspects), J.peak / log(2)))
        return J
    return play


if __name__ == "__main__":
    ok, runs, plays, idle, notes = [], [], [], [], []

    def check(name, holds):
        ok.append(bool(holds))
        print("ok  " if holds else "FAIL", name, flush=True)
    controls(check, [("a void is filled", "a void reply has the length of a response: cheaters answer only beside a short reply, and the honest party is named", [frames(plays, 500)] * 3)],
             [("a void is filled", "the rule, if the cheaters answer each request", [lambda n: 4 in answers(idle, (4,), 500)(n).pointed()])],
             [lambda n: not notes.append(J := answers(runs, range(T), 400)(n)) and not J.pointed()], Stage)
    x = [np.array([y[2:] for y in notes[0].notes if y[:2] == ("responses", a)]) for a in range(T)]
    check("with five honest parties the changes of U at the responses have mean 0 within three errors, and a variance under v", all(abs(y[:, 0].mean()) < 3 * y[:, 0].std() / len(y) ** .5 and y[:, 0].var() < y[:, 2].mean() for y in x))
    print("   by place, on %d requests: mean %s; variance %s; mean v %s" % (len(x[0]), *(" ".join(f % g(y) for y in x) for f, g in (("%+.3f", lambda y: y[:, 0].mean()), ("%.3f", lambda y: y[:, 0].var()), ("%.3f", lambda y: y[:, 2].mean())))))
    for name, got in (("five honest parties", runs), ("cheaters read lengths", plays), ("cheaters answer each request", idle)):
        for x in got:
            print("   %s, rule %s: %d sessions, %d ended in silence, %d voids read, %d signatures; named %s, convicted %s, suspects %s; largest W %.1f bits" % (name, *x))
    print("%d of %d checks hold" % (sum(ok), len(ok)))
    sys.exit(not all(ok))
