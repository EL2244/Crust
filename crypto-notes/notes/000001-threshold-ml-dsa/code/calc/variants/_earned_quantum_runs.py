"""Parties of earned_quantum_opening.py: the five rounds on small groups with a padded opening, as steps on messages, and the load of their strings by the processes of rime_earned_groups.py."""
import hashlib
from copy import copy as shallow
from itertools import combinations

import numpy as np

from _glaze_groups import key_of
from _inputs_kit import H, Party, Refused, flow, step, wire, xor
from _rime_capped_parts import Q, mat_vec, times
from _rime_earned_dealt import P1, Dealt, cd, copy, describe, draw, drawn, lagrange, numbers, tag
from _rime_earned_members import Groups, Member
from _rime_earned_public import ML, RHO, Z, row, values

POLY = 736      # bytes of one polynomial at 23 bits
def pack(v): return ML.pack(v, 23)
def unpack(b): return np.unpackbits(np.frombuffer(b, np.uint8), bitorder="little").reshape(-1, 23).astype(np.int64) @ (1 << np.arange(23))
def plus(a, b): return (np.frombuffer(a, np.uint8) ^ np.frombuffer(b, np.uint8)).tobytes()
def faulty(n, i, pad): return plus(pad, pack(np.arange(len(pad) * 8 // 23) % 128 // 127 << 19)) if getattr(n, "fault", None) == i else pad      # a passing fault
def through(points, at): return sum(lagrange(list(points), x, at) * v % P1 for x, v in points.items()) % P1


def seal(n, name, place, sd, size):
    """The digest and the pad that a string gives."""
    x = flow(64 + size, "seal", n.uses("name in seal", name), n.uses("place in seal", place), sd)
    cut = n.uses("pad", n.uses("whole pad", size, POLY), 0)
    return x[:64], x[64:64 + cut] + bytes(size - cut)


def lone(ps, rho, t, s1, msg, rng):
    """A signature by one who knows a short preimage of t."""
    a, t1 = ML.expand_a(ps, rho), ML.power2round(t)[0]
    mu = ML.message_hash(ML.pk_encode(rho, t1), b"", msg)
    while True:
        y = rng.integers(1 - ps.gamma1, ps.gamma1, ps.n1)
        w1 = ML.decompose(ps, mat_vec(a, y % Q, Z))[0]
        ct = hashlib.shake_256(mu + ML.w1_encode(ps, w1)).digest(ps.ctilde)
        c = ML.sample_in_ball(ps, ct)
        z = y + times(c, s1)
        x = (mat_vec(a, z % Q, Z) - times(c, t1 << 13)) % Q
        h = ML.decompose(ps, x)[0] != w1
        if abs(z).max() < ps.gamma1 - ps.beta and (ML.use_hint(ps, h, x) == w1).all() and h.sum() <= ps.omega:
            return ML.sig_encode(ps, ct, z, h)


class World(Groups):
    full = True

    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.kems, n.seeds = [n.pair("kem") for _ in range(10)], [n.rng.bytes(64) for _ in range(10)]

    def disk(n, i): return n.disks.setdefault(i, dict(stores={}, approved=set(), credit={}, res={}, deals={}, sets=set(), desc={}, named=None, count=0))
    def did(n, desc): return H("did", desc, cd(desc["row"], numbers(desc["row"])))

    def certified(n, desc, record, cert):
        """(G8)."""
        kid = H("id", record)
        return record["did"] == n.did(desc) and len(cert) == desc["N"] and all(n.valid(n.ids[l][1], x, "certify", kid, l) for l, x in enumerate(cert))

    def accepts(n, desc, record, cert, msg, sig): return n.certified(desc, record, cert) and ML.stock_verify(ML.SETS[87], record["pk"], b"", msg, sig)


class Run(Party):
    """One run. It lives in memory. Tests of version 3 that the option leaves alone are made through base() and are never dropped, but for the test that a round comes once, which has one name for all rounds."""

    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.disk, s.at = i, net.disk(i), 1

    def base(s, *tests):
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at is not None, r <= (at or 0))
        s.need(round_once=at == r)

    def twin(s):
        x = shallow(s)
        x.seeds = dict(s.seeds)
        return x

    def draw(s, kind, x=0, size=32): return flow(size, "draw", s.run, kind, x)
    def root(s, j): return H("root", s.sid, (a := tuple(sorted((s.i, j)))), b"".join(x for U, x in sorted(s.seeds.items()) if set(a) <= set(U)))
    def derives(s, a, b): return (b - a) % s.r.N < s.r.T
    def stream(s, a, b): return values(P1, s.r.n1, "point" if s.derives(a, b) else "cover", s.salt, a, b, s.root(a + b - s.i))
    def agree(s, a, b, e): return H("agree", s.salt, a, b, s.root(a + b - s.i), s.stream(a, b), e)
    def between(s, a, b): return [U for U, y in s.dealers.items() if y == a and b in U]

    @step("desc", "form?")
    def one(s, desc, form=None):
        s.turn(1)
        n, i = s.net, s.i
        s.base(H(desc) == s.disk["named"], desc["opening"] in ("padded", "bare"))
        s.form = desc["opening"] if s.keeps("form of the opening") and not s.corrupt or form is None else form
        s.desc, s.r, s.nums, s.did = desc, row(desc["row"]), numbers(desc["row"]), n.did(desc)
        s.disk["count"] += 1
        s.run, s.others = flow(64, "run", n.seeds[i], s.did, i, s.disk["count"], s.fresh(64)), [j for j in range(s.r.N) if j != i]
        s.coin, h = s.draw(0, 0, 64), s.nums["h"]
        s.dealers = {U: U[x % h] for x, U in enumerate(combinations(range(s.r.N), h)) if i in U}
        s.cm, s.seeds, s.out, parcels = H("coin", s.did, i, s.coin), {U: s.draw(1, U) for U, y in s.dealers.items() if y == i}, {}, {}
        for j in s.others:
            s.out[j] = ct, ss = n.encaps(n.kems[j][1], s.draw(2, j))
            box = [xor(s.seeds[U], H("pad", s.did, i, j, s.cm, ct, ss, U)) for U in s.between(i, j)]
            parcels[j] = ct, box, H("tag", s.did, i, j, s.cm, ct, ss, box)
        s.at = 2
        return s.cm, parcels

    @step("every", "parts")
    def two(s, every, parts):
        s.turn(2)
        s.base(len(every) == s.r.N, sorted(parts) == s.others, every[s.i] == s.cm)
        s.cms, s.sid, got = every, H("view", s.did, every), {}
        for j, (ct, box, mac) in parts.items():
            got[j] = ct, ss = ct, s.net.decaps(s.net.kems[s.i][0], ct)
            s.base(len(box) == len(s.between(j, s.i)), mac == H("tag", s.did, j, s.i, every[j], ct, ss, box))
            s.seeds.update((U, xor(x, H("pad", s.did, j, s.i, every[j], ct, ss, U))) for U, x in zip(s.between(j, s.i), box))
        s.at = 3
        return s.coin, {j: H("same", s.sid, s.i, j, got[j], s.root(j)) for j in s.others}

    @step("every", "parts")
    def three(s, every, parts):
        s.turn(3)
        n, r, i, m = s.net, s.r, s.i, s.r.N - s.r.T + 1
        s.base(len(every) == r.N, sorted(parts) == s.others, *(H("coin", s.did, l, x) == s.cms[l] for l, x in enumerate(every)))
        s.base(*(parts[j] == H("same", s.sid, j, i, s.out[j], s.root(j)) for j in s.others))
        s.salt, s.a = flow(64, "toss", s.sid, every), ML.expand_a(r.ps, RHO)
        part = (copy(r, s.salt, s.sid, s.seeds, s.draw(6), s.nums, (i,), (i,)) + draw(H("centre", s.salt, i, s.draw(5)), *[8192 * m * m] * 2, r.n1, r.n2).astype(np.int64) + 16 * m) // (32 * m)
        s.f = {0: part[:r.n1] % P1} | {j + 1: s.stream(i, j) for j in s.others if s.derives(i, j)}
        e = {j: None if s.derives(i, j) else (through(s.f, j + 1) + s.stream(i, j)) % P1 for j in s.others}
        masks = sum((1 if j > i else -1) * values(Q, r.n2, "mask", s.salt, sorted((i, j)), s.root(j)) for j in s.others)
        s.op = pack((mat_vec(s.a, part[:r.n1] % Q, Z) + part[r.n1:] + masks) % Q)
        if s.form == "bare":
            s.sd = s.op, s.draw(3)
            s.entry = H("commit", s.sid, i, s.sd), b""
        else:
            s.sd = flow(64, "opener", n.uses("run in sd", s.run), n.uses("name in sd", s.sid), n.uses("op in sd", s.op))
            com, pad = seal(n, s.sid, i, s.sd, len(s.op))
            s.entry = com, plus(s.op, faulty(n, i, pad))
        s.at = 4
        return s.entry, {j: (x, s.agree(i, j, x)) for j, x in e.items()}

    @step("every", "parts")
    def four(s, every, parts):
        s.turn(4)
        n, i = s.net, s.i
        s.base(len(every) == s.r.N, sorted(parts) == s.others, *(len(x) == 2 and len(x[0]) == len(s.entry[0]) and len(x[1]) == len(s.entry[1]) for x in every))
        s.need(own_com=every[i][0] == s.entry[0], own_cov=every[i][1] == s.entry[1])
        s.share = through(s.f, i + 1)
        for j, (e, mac) in parts.items():
            s.base((e is None) == s.derives(j, i), e is None or e.shape == (s.r.n1,) and 0 <= e.min() and e.max() < P1, mac == s.agree(j, i, e))
            s.share = (s.share + (s.stream(j, i) if e is None else e - s.stream(j, i))) % P1
        s.list = every
        s.lst = H("list", s.sid, n.uses("com in lst", [x[0] for x in every]), n.uses("cov in lst", [x[1] for x in every]))
        s.at = 5
        return s.sd, {}

    @step("every", "list?")
    def five(s, every, list=None):
        s.turn(5)
        n, r, i = s.net, s.r, s.i
        kept = s.list if s.keeps("kept list") or list is None else list
        s.base(len(every) == len(kept) == r.N)
        if s.form == "bare":
            s.base(*(H("commit", s.sid, l, x) == kept[l][0] and len(x[0]) == len(s.op) for l, x in enumerate(every)))
            ops = [x[0] for x in every]
        else:
            s.base(*(isinstance(x, bytes) and len(x) == 64 for x in every), *(len(x[1]) == len(s.op) for x in kept))
            got = [seal(n, s.sid, l, x, len(s.op)) for l, x in enumerate(every)]
            s.need(own_opening=got[i][0] == kept[i][0], openings=all(got[j][0] == kept[j][0] for j in s.others))
            ops = [plus(x[1], y[1]) for x, y in zip(kept, got)]
            s.need(own_value=ops[i] == s.op)
        v = [unpack(x) for x in ops]
        s.need(values_below_q=all(x.max() < Q for x in v))
        s.t = sum(v) % Q
        t1, t0 = ML.power2round(s.t)
        s.rec = dict(row=r.number, cd=cd(r.number, s.nums), did=s.did, sid=s.sid, lst=s.lst, salt=s.salt, pk=ML.pk_encode(RHO, t1), t1=t1, t0=t0)
        s.kid = kid = H("id", s.rec)
        store = dict(own=s.draw(6), seeds=s.seeds, pair={j: H("pair key", kid, sorted((i, j)), s.root(j)) for j in s.others}, share=s.share)
        store["drawn"] = drawn(r, i, s.rec, store, s.nums)
        store["tag"] = tag(kid, i, store)
        s.base(kid not in s.disk["deals"])
        s.disk["deals"][kid], s.disk["desc"][kid] = (wire(s.rec), wire(store)), s.desc
        return n.sign(n.ids[i][0], "certify", kid, i), {}


class Keeper(Member):
    """A process that loads the string of a run with the whole certificate, and then signs as in rime_earned_groups.py."""

    @step("kid", "cert")
    def load(s, kid, cert):
        s.taken = None
        s.base(kid in s.disk["deals"] and H("id", s.disk["deals"][kid][0]) == kid and s.net.certified(s.disk["desc"][kid], s.disk["deals"][kid][0], cert))
        return Member.load.__wrapped__(s, kid)


class Made(Dealt):
    """The public values of a key that a run has made. The stores serve the judges alone."""

    def __init__(k, n, desc, record):
        k.row = r = row(record["row"])
        k.desc, k.nums, k.record, k.gid = desc, numbers(r.number), record, H("id", record)
        k.ahat, k.dev, k.m0 = ML.expand_a(r.ps, RHO), np.repeat(r.dev, [r.n1, r.n2]), key_of(r.T, r.N, k.nums["h"]).variance(r.T)
        k.t1, k.t0, k.pk, k.store = record["t1"], record["t0"], record["pk"], [n.disk(i)["deals"][k.gid][1] for i in range(r.N)]
        k.a1, k.base, k.memo, k.true = ML.columns(k.ahat)[1], -(k.t1 << 13) % Q, {}, {}


class Lead:
    """The coordinator. It relays rounds 1 to 3, and a play decides what goes on."""

    def __init__(g, n, number=34, C=range(6), runs=None, opening="padded", **more):
        g.n, g.desc, g.C = n, dict(describe(number), opening=opening), list(C)
        g.all, g.good = range(g.desc["N"]), [i for i in range(g.desc["N"]) if i not in C]
        for i in g.all:
            n.disk(i)["named"] = H(g.desc)
        g.first = {i: (runs or {}).get(i) for i in g.all}      # copies of runs, with their first messages
        g.runs = [g.first[i][0] if g.first[i] else Run(n, i, i in C) for i in g.all]
        g.sent = [g.first[i][1] if g.first[i] else g.runs[i].one(desc=g.desc, **more) for i in g.all]
        g.every = {i: (g.runs[i].twin(), g.sent[i]) for i in g.all}
        g.twins = {i: g.every[i] for i in g.good}
        for name in ("two", "three"):
            g.sent = [getattr(p, name)(every=[x[0] for x in g.sent], parts=g.parts(p.i)) for p in g.runs]
        g.list, g.sid, g.size = [x[0] for x in g.sent], g.runs[0].sid, len(g.runs[0].op)

    def parts(g, j): return {l: x[1][j] for l, x in enumerate(g.sent) if l != j}
    def seal(g, l, sd): return seal(g.n, g.sid, l, sd, g.size)
    def value(g, l, sd, list=None): return unpack(plus((list or g.list)[l][1], g.seal(l, sd)[1]))
    def put(g, list, l, v): return [(g.seal(l, g.runs[l].sd)[0], plus(pack(v % Q), g.seal(l, g.runs[l].sd)[1])) if a == l else x for a, x in enumerate(list)]

    def four(g, list=None, who=None):
        """The strings that leave in round 4. Those of cheaters are their own."""
        out = {j: g.runs[j].four(every=list or g.list, parts=g.parts(j)) for j in who or g.good}
        return None if None in out.values() else {**{l: g.runs[l].sd for l in g.C}, **{j: x[0] for j, x in out.items()}}

    def five(g, sds, to=lambda j, x: x, **more):
        """True if all honest parties sign one record. Cheaters sign any record."""
        out = {j: g.runs[j].five(every=to(j, [sds[l] for l in g.all]), **more) for j in g.good}
        if None in out.values() or len({g.runs[j].kid for j in g.good}) > 1:
            return False
        x = g.runs[g.good[0]]
        g.rec, g.t, g.cert = x.rec, x.t, [out[l][0] if l in out else g.n.sign(g.n.ids[l][0], "certify", x.kid, l) for l in g.all]
        return True

    def aim(g):
        """A stock secret and its image."""
        r = g.runs[0].r
        g.s = g.n.rng.integers(-2, 3, r.n1 + r.n2)
        g.target = (mat_vec(g.runs[0].a, g.s[:r.n1] % Q, Z) + g.s[r.n1:]) % Q
        return g.target

    def plant(g, list, seen, l=0):
        """The entry of the cheater l makes the sum equal to the aim, if the values of the others are as seen."""
        return g.put(list, l, g.aim() - sum(x for a, x in seen.items() if a != l))

    def forged(g):
        r = g.runs[0].r
        return (g.t == g.target).all() and g.n.accepts(g.desc, g.rec, g.cert, b"aim", lone(r.ps, RHO, g.t, g.s[:r.n1], b"aim", g.n.rng))

    def barred(g):
        """The shares of the first T parties give no short preimage of t."""
        r = g.runs[0].r
        s1 = through({i + 1: g.runs[i].share for i in range(r.T)}, 0)
        return abs(ML.centred((g.t - mat_vec(g.runs[0].a, ((s1 + P1 // 2) % P1 - P1 // 2) % Q, Z)) % Q)).max() > 2 ** 17

    def key(g): return Made(g.n, g.desc, g.rec)

    def start(g, k):
        g.n.true[k.pk], P = k, [Keeper(g.n, i, g.n.disk(i), form="groups") for i in g.all]
        return P if all([p.load(kid=k.gid, cert=g.cert) for p in P]) else None
