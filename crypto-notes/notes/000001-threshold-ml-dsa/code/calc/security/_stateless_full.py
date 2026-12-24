"""Parts of the plays at full size on the stateless signer on the Gyre circuit (proofs/stateless.md, section 2).

The parties are those of variants/stateless_gyre_full.py, with all products of an attempt of ML-DSA-65. Keys are dealt, identity signatures are ideal, and SHAKE256 stands for all hashes.
Signer adds what the plays need: rules that can be dropped by name, a view that holds the signer set, two steps for blame, two guards against faults, and places where a fault strikes.
A play sees requests and answers, and the records of corrupt parties. Only the judge reads the true key.
"""
import importlib
import sys
from pathlib import Path

import cryptography  # noqa: F401 (the modules of ../variants need it)
import numpy as np

import _mldsa65 as ml

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "variants"))
globals().update({k: v for k, v in vars(importlib.import_module("_stateless_gyre_ends")).items() if not k.startswith("_")})
NEVER = b"never approved"


def flipped(x, bit): return bytes(b ^ (1 << bit % 8 if k == bit // 8 else 0) for k, b in enumerate(x))


def other_ball(ct):
    """SampleInBall of a program that refuses a byte equal to the place it fills, where FIPS 204 takes it."""
    stream, c = hashlib.shake_256(ct).digest(600), zeros(256)
    signs, at_ = int.from_bytes(stream[:8], "little"), 8
    for i in range(256 - TAU, 256):
        while stream[at_] >= i:
            at_ += 1
        j, at_ = stream[at_], at_ + 1
        c[i], c[j] = c[j], 1 - 2 * (signs >> (i + TAU - 256) & 1)
    return c


class Signer(Holder):
    fault, locked, voted = None, frozenset(), frozenset()

    def arm(s, kind, detail=None, lasting=False): s.fault = (kind, detail, lasting)

    def struck(s, kind):
        """The detail of a fault of this kind in a list, or None. A passing fault strikes once."""
        if not s.fault or s.fault[0] != kind:
            return None
        detail, s.fault = s.fault[1], s.fault if s.fault[2] else None
        return [detail]

    def restart(s): super().restart(); s.locked, s.voted = frozenset(), frozenset()

    def setting(s, kd, ctx, msg, say):
        c = super().setting(kd, ctx, msg, say)
        if hit := s.struck("held seed"):      # after the test of the digest
            c["seeds"] = {B: flipped(k, hit[0][1]) if B == hit[0][0] else k for B, k in c["seeds"].items()}
        return c

    def names(s, c, rule, a):
        if rule == "label" and (hit := s.struck("label")):
            a ^= 1 << hit[0]
        return super().names(c, rule, a)

    def start(s, c, a):
        """If the net says so, the view also holds the signer set, as in security/randomness-stateless.md."""
        st = super().start(c, a)
        if s.net.sets:
            S = c["say"].get("set")
            s.must(isinstance(S, tuple) and rising(S) and set(S) <= set(range(1, len(c["parties"]) + 1)) and len(S) > 2 * c["d"] and s.j in S)
            st["V"] = G("V", st["V"], S)
        if not s.form("short mask label", True):      # m' reads the view in place of message and attempt
            st["mv"] = sum((vals(k, c["p"].nk, "mv", st["V"]) % 9 - 4) * lag((0,) + B, s.j)[0] % Q for B, k in c["seeds"].items()) % Q
        return dict(st, V0=st["V"])

    def round(s, c, st):
        new, x = "round" not in st["memo"], super().round(c, st)
        if new and not s.form("product mask view", True):      # the mask reads the names and the place alone
            x["l"][:len(x["mask"])] = x["mask"] = s.rand(c, len(x["mask"]), "mask", st["V0"], st["plan"][0][1])
        return x

    def absorb(s, c, st, b, free):
        new = super().absorb(c, st, b, free)
        if st["plan"][0] == ("open", "E"):
            ct = challenge(c["mu"], new["w1"])
            if hit := s.struck("challenge"):
                new["c"] = c["p"].ball(flipped(ct, hit[0]))
            if s.struck("program"):
                new["c"] = other_ball(ct)
        return new

    def vector(s, c, st):
        v, p = super().vector(c, st), c["p"]
        if st["plan"][0][1] != "psi":
            return v
        if hit := s.struck("skip"):      # the product c s1 is left out, in the listed polynomials
            for i in hit[0]:
                v[256 * i:256 * i + 256] = st["xi"][256 * i:256 * i + 256]
        if s.net.pad:      # a sharing of zero of degree 2f, on the view and on the challenge as this party holds it
            label = (st["V"], s.form("pad reads c", G(st["c"])))
            v = (v + mix([s.j ** e for e in range(1, c["d"] + 1)], [s.rand(c, len(v), "pad", label, e) for e in range(1, c["d"] + 1)])) % Q
        return v

    def opened(s, c, V, what, own, b):
        """Under the pad the response has degree 2f, so it opens on 3f + 1 points."""
        return super().opened(dict(c, d=2 * c["d"]) if s.net.pad and what == "psi" else c, V, what, own, b)

    def act(s, c, st, a, ctx, msg, rejections, do):
        if st["plan"][0][0] == "open":      # the lock of the steps for blame below
            s.need(voted=(c["mu"], a) not in s.voted)
            s.locked |= {(c["mu"], a)}
        return super().act(c, st, a, ctx, msg, rejections, do)

    def ask(s, **req):
        """With the guard twice, the party computes its answer two times from keys and request, and refuses if they differ."""
        if s.corrupt or not s.net.twice:
            return super().ask(**req)
        held = lambda: ({k: dict(v, memo={}) for k, v in mem.items()}, set(passed))
        mem, passed, out = s.mem, s.passed, []
        for _ in range(2):
            s.mem, s.passed = held()
            out.append(super().ask(**req))
        if plain(out[0]) == plain(out[1]):
            return out[0]
        s.mem, s.passed = held()
        s.net.refused.append((s.name, "ask", "twice"))

    # Two steps for blame, which rule 6 bars. They have the guard of a signer with memory. A party locks an attempt when it sends points of w1 or of the response, votes only if it has not locked, and locks only if it has not voted.
    # A point of the response needs 2f + 1 locks and a disclosure 2f + 1 votes, so with memory intact the two never meet.
    @step("kd", "ctx", "msg", "a", "rounds")
    def vote(s, kd, ctx, msg, a, rounds):
        """Tags on the word failed, if the last check of the transcript fails."""
        s.need(no_disclosure=False)
        c = s.setting(kd, ctx, msg, {})
        st = s.replay(c, a, None, rounds[:-1], None)
        s.must(st["plan"][0][0] == "check")
        s.need(locked=(c["mu"], a) not in s.locked)
        try:
            s.checked(c, st, rounds[-1])
        except Refused:
            s.voted |= {(c["mu"], a)}
            return s.tags(c, "failed", None, c["mu"], a)
        s.must(False)

    @step("kd", "ctx", "msg", "a", "votes")
    def disclose(s, kd, ctx, msg, a, votes):
        """What its seeds give for the inputs of this attempt."""
        s.need(no_disclosure=False)
        c = s.setting(kd, ctx, msg, {})
        s.need(votes=(c["mu"], a) in s.voted and sum(s.holds(c, t, "failed", i, None, c["mu"], a) for i, t in votes.items()) >= 2 * c["d"])
        return {B: vals(k, c["p"].inputs, ("input", s.names(c, "label", a))) for B, k in c["seeds"].items()}


class Full(World):
    """N parties at full size. degree is the degree of K."""

    def __init__(n, seed=0, drop=(), degree=16, pad=False, sets=False):
        super().__init__(seed, drop, full=True)
        n.pad, n.sets, n.twice = pad, sets, False

        def size(k):
            p = Size(True, k)
            p.e = degree
            return p
        n.size = cache(size)

    def born(n, N=4, f=1, C=None, yes=(M, M2)):
        n.all, n.f, n.d = tuple(range(1, N + 1)), f, f
        n.C = tuple(n.all[-f:] if C is None else C)
        n.P = {j: Signer(n, j, j in n.C) for j in n.all}
        n.good = [j for j in n.all if j not in n.C]
        n.set = dict(parties=tuple(x.vk for x in n.P.values()), f=f, d=f, blocks=tuple(combinations(n.all, f)))
        n.p = n.size(len(n.set["blocks"]))
        n.key = n.deal(b"dealer")
        n.pub = {k: n.key["pub"][k] for k in ("rho", "t")}
        [x.approve(n.key["kd"], b"", m) for x in n.P.values() for m in yes]
        return n

    def record(n, j):
        """The stored record of a party. A play calls this for corrupt or stolen parties alone."""
        return n.P[j].disk[n.key["kd"]][0]

    def wins(n, s1):
        """The judge: s1 is the true key, and it signs a message that nobody approved for the verifier of the package cryptography."""
        return bool(n.falls(s1) and n.signed(NEVER, alone(n.pub, s1, NEVER)))


def alone(pub, s1, msg, ctx=b"", seed=0):
    """A signature from s1 and the public key."""
    rng, A, t1, s1 = np.random.default_rng(seed), ml.expand_a(pub["rho"]), power2round(pub["t"])[0].reshape(6, 256), centre(s1).reshape(5, 256)
    mu = ml.message_hash(public(pub["rho"], pub["t"]), msg, ctx)
    for _ in range(300 * bool(np.abs(s1).max() <= 4)):
        y = rng.integers(-G1 + 1, G1 + 1, (5, 256))
        w1 = ml.high(ml.apply(A, y))
        ct, c = ml.challenge(mu, w1)
        if sig := ml.finish(A, t1, w1, ct, c, y + ml.zmul(c, s1)):
            return sig


class Part:
    """The net as a run on one signer set sees it."""

    def __init__(v, n, S): v.n, v.all, v.good = n, S, [j for j in S if j not in n.C]
    def __getattr__(v, k): return getattr(v.n, k)


class Path_(Run):
    """One attempt under the adversary's coordinator. With no corrupt party it forms the public values with a record of its own making, which holds no secret of the key."""

    def __init__(r, n, a=0, msg=M, ctx=b"", S=None):
        if S:
            n = Part(n, S)
        r.clerk = None
        if not n.C:
            n, r.clerk = Part(n, n.all), Signer(n, n.all[-1], True)
            rec = dict(n.key["pub"], kd=n.key["kd"], s1=zeros(n.p.nl), ck=b"", pairs={i: b"" for i in n.all[:-1]}, seeds={B: b"" for B in n.set["blocks"] if r.clerk.j not in B})
            r.clerk.disk, n.C, n.good = {n.key["kd"]: (rec, None)}, n.all[-1:], list(n.all)
        super().__init__(n, msg, a, ctx, dict(set=S) if S else None)

    def ctx_(r, c=None): return r.clerk.setting(r.key["kd"], r.ctx, r.msg, r.say) if r.clerk else super().ctx_(c)
    def state(r, c=None, j=None): return r.clerk.replay(r.ctx_(), r.a, None, r.back[j or r.c], None) if r.clerk else super().state(c, j)

    def open(r, give=None):
        if not (r.n.pad and r.state()["plan"][0][1] == "psi"):
            return super().open(give)
        got = r.vecs[r.at + 1] = {j: o for j in r.n.all for o in [r.ask(j, "open")] if o and "vec" in o}
        if len(got) < len(r.n.all):
            return False
        others = lambda j: [i for i in got if i != j]
        return r.put(lambda j: dict(v=at({i: got[i]["vec"] for i in [j] + others(j)[:2 * r.n.d]}, 0), vecs={i: got[i]["vec"] for i in others(j)[:2 * r.n.d]}, tags={i: got[i]["tags"].get(j) for i in others(j)}))

    def again(r, j, k, *do):
        """Party j loses its memory, and gets the true transcript up to step k with its cookie."""
        r.n.P[j].restart()
        return r.ask(j, *do, start=None, rounds=r.back[j][:k], cookie=r.cook.get(k, {}).get(j))


def run(n, upto=14, a=0, **kw):
    """The first attempt from a on that is not void, run on true values."""
    return next(r for b in range(a, a + 30) for r in [Path_(n, b, **kw)] if r.to(upto))


def slot_bits(r, a):
    """The bits of the slots of the first pool, from the values a whose squares opened in step 1."""
    g = r.o(1)[r.n.p.trits:]
    keep = np.flatnonzero(g)[:23 * r.n.p.sy]
    return ((1 + a[keep] * inv(roots()[g[keep]].astype(np.int64))) % Q * HALF % Q).reshape(-1, 23)


def key_by_nonce(r, bits):
    """s1 from the bits of xi and the opened psi of a true run."""
    st = r.state()
    return eighth(r.n, st["c"], st["psi"] - number(bits[st["ky"]]))


def key_by_shares(pts): return at(pts, 0) if all(x is not None for x in pts.values()) else None


def report(kind, text, n, got, words=("the key", "no key")):
    """One line for a play, with the tests by which honest parties refused since the last line."""
    why, n.refused[:] = sorted({r for j, _, r in n.refused if j not in n.C}), []
    ml.report(kind, text, got, [w + (" (refused: %s)" % ", ".join(why)) * bool(why) for w in words])
