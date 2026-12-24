#!/usr/bin/env python3
"""Plays against the tables of inputs of proofs/glaze-lasting-samples.md, on the small model of _lasting_samples_session.py.

Run: python3 lasting_samples_toy.py   (from code/calc/variants; needs numpy; about two minutes)
The coordinator and parties 4 and 5 are corrupt. A play works if the adversary gets an honest party marked, has a false value, claim or score passed,
or gets an exact relation on honest noise, masks, pads, witnesses or secrets. Where no relation is computed outright, a judge hands it the true values and a decoy, and only the true ones may fit.
Ten rows ask less: two verifiers hold two values for one sample, share or list of masks, two digits show with no mark, or two set-ups store on one key. Plays on the engine are those of lasting_pool_toy.py.
Real: samples, counters, column tests, joined digits, tags and marks, at degree 8 with 8 digits of 4 bits. Ideal: the shares of the engine key are dealt, the same to two set-ups on one key, with no tie,
and transfers and the tosses of the set-up come from the play. The sizes hold no hard instance, and the small score has no test of shortness (lasting_samples_stages.py plays on that test). Each row runs on one seed.
"""
import copy
import itertools

import _lasting_samples_session as model
import lasting_pool_toy as base
from _inputs_kit import Net, controls, xor
from _lasting_samples_session import *
from lasting_pool_toy import BAD, claims, keep_dg, leak, shift, short_z

KEPT, VERDICTS = {}, []


class Holder(model.Holder):
    """Three rules that the model holds inside others get names of their own."""

    def coins(s, j, h, pub, masks, ctr):
        kept = s.scores
        s.scores = kept if s.uses("score in the weights") else kept | {j: 0}
        out = super().coins(j, h, (*pub[:4], pub[4] if s.uses("share in the weights") else 0), masks, ctr)
        s.scores = kept
        return out

    @step("group", "hand", "proofs?")
    def accept(s, group, hand, proofs=None):
        if proofs and s.block == "weighed" and not s.keeps("all tags first"):  # each proof is read right after its own tag, before the tags of Check
            s.failed = False
            for j, x in proofs.items():
                s.verdict(j, s.form_of(j, *x)())
        return model.Holder.accept(s, group=group, hand=hand, **({} if proofs is None else dict(proofs=proofs)))


class Padded(Holder):
    """A commitment of a toss is a fingerprint and the piece under a pad, and it opens by its secret bytes alone (specs/moulin-unaided.md, section 3.3).
    On a net with the field memory a party adds its own piece from memory, and else it reads it from the list like all others."""

    def pad_(s, j, e, rnd): return H("pad", s.sid, j, e, rnd)

    @step("nonces")
    def upload(s, nonces):
        out = Holder.upload(s, nonces=nonces)
        if out is not None:
            s.piece = [s.fresh() for _ in s.rnd]
            s.sealed = out["cm"] = [(fp, xor(s.pad_(s.i, e, r), x)) for e, (fp, r, x) in enumerate(zip(out["cm"], s.rnd, s.piece))]
        return out

    @step("ct", "cm", "hand", "ys", "nodes")
    def toss1(s, cm, **msg):
        s.need(own_commitment=cm.get(s.i) == s.sealed)
        s.padded = {j: [x for _, x in c] for j, c in cm.items()}
        s.view(s.padded)
        return Holder.toss1(s, cm={j: [fp for fp, _ in c] for j, c in cm.items()}, **msg)

    def total(s, e, rnd, tags):
        Holder.total(s, e, rnd, tags)
        pieces = {j: s.piece[e] if j == s.i and s.net.memory else xor(s.pad_(j, e, rnd[j]), s.padded[j][e]) for j in s.S}
        return H("toss", s.sid, e, sum(int.from_bytes(x, "little") for x in pieces.values()) % 2**256)


def setup(n, until=None, world=None, **hook):
    """The set-up on messages, on new disks or on those of world. It gives the stores and the engine key, or None. A hook "run NAME" sends the requests of a step itself, as often as it likes."""
    world, n.trees, log = world or deal(n), {}, {}
    ps = n.builders = [Builder(n, i, world[0][i], i in BAD) for i in range(N)]
    sid, t0, t1 = n.rng.bytes(16), n.rng.bytes(16), n.rng.bytes(16)

    def all_(name, msg):
        run = hook.get("run " + name, lambda p, m: getattr(p, name)(**m))
        out = log[name] = {i: run(p, hook.get("to " + name, lambda p, m: m)(p, msg(i))) for i, p in enumerate(ps)}
        hook.get(name, lambda ps, out: None)(ps, out)
        if name == until or any(v is None for i, v in out.items() if i not in BAD):
            raise StopIteration
        return out
    both = lambda out, i: dict(listed={j: out[j][0] for j in out}, hand={j: out[j][1][i] for j in out if j != i})
    n.log = log
    try:
        d = all_("grow", lambda i: dict(sid=sid))
        all_("hold", lambda i: dict(hand={j: d[j][i] for j in d if j != i}))
        o = all_("open_s", lambda i: dict(toss=t0))
        c = all_("commit_share", lambda i: both(o, i))
        x = all_("open_share", lambda i: both(c, i) | dict(toss=t1))
        t = all_("test_share", lambda i: both(x, i))
        all_("store", lambda i: dict(tags={j: t[j][i] for j in t if j != i}))
    except StopIteration:
        return None
    return world


def world_of(n):
    """An honest set-up, made once. Of the dropped rules it drops only the mask row, so the other rows on this store drop their rules in sessions only."""
    key = tuple(sorted(n.drop & {"mask row"}))
    if key not in KEPT:
        m = Net(100, key)
        KEPT[key] = setup(m), m.met
    n.met |= KEPT[key][1]
    return copy.deepcopy(KEPT[key][0])


class Run(base.Run):
    def __init__(r, net, S, form="late", until=None, **hook):
        net.world = getattr(net, "world", None) or world_of(net)
        net.ps = getattr(net, "ps", None) or [Holder(net, i, net.world[0][i], i in BAD) for i in range(N)]
        super().__init__(net, S, "late", until=until, **hook)

    def all(r, name, msg, until=None):
        if name == "toss1":
            up, plain_ = r.log["upload"], msg
            msg = lambda i: plain_(i) | dict(ys={j: up[j]["ys"] for j in r.S}, nodes={j: up[j]["node"] for j in r.S})
        return super().all(name, msg, until)

    def call(r, k=0, o=None):
        """Score, Prove, Weigh and Answer. True if all honest parties answer. With o the coordinator asks for no scores and lists these."""
        try:
            o = o or r.all("score", lambda i: {})
            pr = r.all("prove", lambda i: dict(k=k, scores={j: o[j][k] for j in r.S}))
            c = r.all("weigh", lambda i: dict(links={j: pr[j][0][4] for j in r.S}))
            out = r.all("accept", lambda i: dict(group=0, hand={j: c[j][i] for j in r.S if j != i}, proofs={j: (pr[j][0], pr[j][1][i]) for j in r.S if j != i}))
            return all(v == "answer" for i, v in out.items() if i not in BAD)
        except StopIteration:
            return False


base.Run = Run
HOLD = {"to multiply": keep_dg}
one = lambda **h: lambda n: leak(Run(n, [0, 4, 5], until="multiply", **HOLD, **h))
early_err = lambda p: -p.chi.dot(p.G.dot(p.off))
decode = lambda x, p: (x % Q2 + Q2 // p // 2) // (Q2 // p) % p
diff = lambda a, b, p: decode(centre(a, p) - centre(b, p), p)


def moved(digits=None):
    """Party 4 moves its opened sum toward 0, with the tags that these digits ask for."""
    def hook(r, out):
        p = r.p[4]
        e = early_err(p) % Q
        out[4][0] = p.early_to(0, e, 0, 0 if digits is None else -e * GQ.dot(O(digits)))
    return hook


def probe(r, c, theta):
    """The mask of lane 0 gets a longer noise, and its tag in column c lies at an edge: the key fits just if the digit is theta or more."""
    p, D = r.p[4], Q2 // Q
    w, step_ = p.hw_[0][M:], D // STEPS
    x = sample(r.net, p.st["s"], Q, w, p.lab(4, "handed"), p.slice(4, 0, len(w)), O([0, 2 * step_] + [0] * (len(w) - 2)))
    x["res"] = x["res"] + O([0, 1] + [0] * (len(w) - 2)) * (step_ * 9 // 4)
    (c1, m1), (c2, m2) = p.tags_of(0, p.listed), p.tags_of(0, x)
    N = apply(x["a"], p.st["p"][0][0][c], x["at"], len(w))
    true = x["e"][1] - (x["res"][1] - step_ * 9 // 4)
    t = min(range(STEPS), key=lambda t: abs(cen(N[1] + t * step_ + (2 * theta - 1) * true // 2, D)))
    c2[c][0] = t
    m2[c, :CHUNK] = (N[:CHUNK] + t * step_) % Q2 // D
    m2[c, 1] = (N[1] + t * step_ + D // 4) % Q2 // D
    p.hand_[0] = np.concatenate([m1, m2], 1)
    p.doubt = any(not 8 * abs(x["e"][v] - x["res"][v]) < (N[v] + t * step_) % Q2 % D < D - 8 * abs(x["e"][v] - x["res"][v]) for v in range(CHUNK) if v != 1)  # another value of the chunk lies at an edge
    msg = x["top"], c1, c2
    return msg, p.tag(0, 4, 0, p.sid, msg, p.listed["top"])


def search(n, crash=False):
    """Party 4 reads each digit by a binary search, one verdict in a session, and then passes a long shift. It leaves a session at Upload if the verdict would be in doubt."""
    digits, verdicts = [], 0

    def up(r, out):
        out[4]["hand"][0] = probe(r, c, theta)
        if r.p[4].doubt:
            raise StopIteration
    for c in range(C):
        lo, hi = -8, 7
        while lo < hi:
            theta = (lo + hi + 1) // 2
            r = Run(n, [0, 4, 5], until="multiply", upload=up)
            if crash:
                r.p[0].crash()
            if r.sent("start") is None:
                return False
            if "multiply" in r.log:
                verdicts += 1
                lo, hi = (theta, hi) if r.sent("multiply") is not None else (lo, theta - 1)
        digits.append(lo)
    VERDICTS.append((verdicts, digits == list(n.world[0][0]["v"][4][0][0])))
    return any(one(upload=shift(), project=short_z, early=moved(digits))(n) for _ in range(2))


def outlive(n, drop=True):
    """Sessions are opened up to step 5, two for each column and threshold. Then the caller of party 0 drops its store, or all go on with one list of marks."""
    n.world, tries = world_of(n), {}

    def opened(**hook):
        while True:
            n.ps = [Holder(n, i, n.world[0][i], i in BAD) for i in range(N)]
            r = Run(n, [0, 4, 5], until="early", **hook)
            if r.sent("early") is not None:
                return r
    for c in range(C):
        for theta in range(-7, 8):
            tries[c, theta] = [opened(upload=lambda r, out: out[4]["hand"].update({0: probe(r, c, theta)})) for _ in range(2)]
    last = opened(upload=shift(), project=short_z)
    for r in sum(tries.values(), [last]) if drop else []:
        r.p[0].drop()
    reply = lambda r: r.p[0].multiply(hand={j: r.log["early"][j][0] for j in (4, 5)})
    digits = [max([-8] + [t for t in range(-7, 8) if any([reply(r) is not None for r in tries[c, t]])]) for c in range(C)]
    moved(digits)(last, last.log["early"])
    last.p[0].dg0 = last.p[0].dg
    last.log["multiply"] = {0: reply(last)}
    return leak(last)


def refit(r, G):
    """Party 4 fits its masks to G and commits again."""
    p = r.p[4]
    p.y = p.y - G.dot(p.off)
    p.listed = sample(r.net, p.st["s"], Q, p.y % Q, p.lab(4, "y"))
    return p.listed["top"], {h: p.handed(h) for h in p.o}


def fitted(n, how):
    alt = [b"piece %d" % e for e in range(4)]

    def up(r, out):
        shift()(r, out)
        p = r.p[4]
        if how == "own":
            out[4]["ys"], out[4]["hand"] = refit(r, gmat(toss(p.sid, 0, {0: alt[0], 4: p.rnd[0], 5: r.p[5].rnd[0]})))

    def late(r, i, m):
        if i == 0:
            ys, hand = refit(r, gmat(toss(r.p[4].sid, 0, m["rnd"])))
            m["late"] = {4: (ys, hand[0])}
        return m
    to = lambda e: lambda r, i, m: dict(m, rnd=m["rnd"] | {0: alt[e]})
    hooks = dict(late={"to toss1": lambda r, i, m: dict(m, hand={5: m["hand"][5]}) if i == 0 else m, "to project": late},
                 own={"to toss1": lambda r, i, m: dict(m, cm=m["cm"] | {0: [H("cm", r.p[4].sid, 0, e, alt[e]) for e in range(4)]}), "to project": to(0), "to early": to(1)})[how]
    return leak(Run(n, [0, 4, 5], until="multiply", upload=up, **HOLD, **hooks))


def twice(n, what):
    keep = {}

    def up(r, i, m):
        if what == "nonces":
            m["nonces"] = keep.setdefault("n", dict(m["nonces"]))
        return m
    a = Run(n, [0, 4, 5], until="upload", **{"to upload": up})
    y, A = a.p[0].y, a.sent("upload")
    b = Run(n, [0, 4, 5], until="upload", **{"to upload": up})
    return b.sent("upload") is not None and all(diff(A["ys"], b.sent("upload")["ys"], Q) == (y - b.p[0].y) % Q)


def same_place(n, what):
    r = Run(n, [0, 4, 5] if what == "use" else [0, 1, 4, 5], until="upload")  # with party 1 the pads hold a stream that the cheaters lack
    p, up = r.p[0], r.sent("upload")
    if what == "use":
        return all(diff(up["ys"][:15], up["hand"][4][0][0], Q) == (p.y[:15] - p.hw_[4][M:]) % Q)
    return all(diff(up["hand"][4][0][0], up["hand"][5][0][0], Q) == (p.hw_[4] - p.hw_[5])[M:] % Q)


def leaf_on_masks(n):
    """The listed masks of Upload and an opened leaf lie on one vector. The masks are short, so the difference of the samples shows the values of the leaf."""
    r, _ = called(n)
    return all(decode(centre(r.sent("prove")[0][0], P) - centre(r.sent("upload")["ys"][:LEAF], Q), P) == r.p[0].wit[0])


def counters(n):
    """Party 0 commits to 800 values, outside a session. Two corrupt verifiers form its counters again, from the true noise and from another draw that the judge hands them with the residues of the cut."""
    w = world_of(n)[0]
    p, fits = Holder(n, 0, w[0]), [True, True]
    x = sample(n, w[0]["s"], Q, res(800, Q, 1), "plain")
    both = x["e"], p.gauss(SE, 800)
    for h in BAD:
        got = p.tags_of(h, x)[0]
        for i, e in enumerate(both):
            for t, d, k in zip(got, *w[h]["v"][0][0]):
                fits[i] &= t == count(d * (centre(x["top"], Q) - e + x["res"]) - apply(x["a"], k, 0, 800), WIN + 8 * abs(x["res"]), Q2 // Q)
    return fits == [True, False]


def one_dither(n, count_=3200):
    """With the rule dropped one draw serves all places of a column. Two corrupt verifiers search this draw, for the true noise and for a decoy that the judge hands them with the residues of the cut."""
    n.met.add("a dither for each place")
    w, D = world_of(n)[0], Q2 // Q
    p, fits = Holder(n, 0, w[0]), [True, True]
    x = sample(n, w[0]["s"], Q, res(count_, Q, 1), "plain")
    both, zone, draw = (x["e"], p.gauss(SE, count_)), (WIN + 8 * abs(x["res"])).astype(int)[:, None], p.gauss
    if "a dither for each place" in n.drop:
        p.gauss = lambda width, k: O([draw(width, 1)[0]] * k)
    for h in BAD:
        for t, d, k in zip(p.tags_of(h, x)[0], *w[h]["v"][0][0]):
            for i, e in enumerate(both):
                at = ((d * (centre(x["top"], Q) - e + x["res"]) - apply(x["a"], k, 0, count_)) % D).astype(int)[:, None]
                mine = (at + spread(t, count_, Q).astype(int)[:, None] + D // 2 - WIN) % D - D // 2 + WIN
                first = lambda dt: (lambda v: ((zone <= v) & (v < D - zone)).reshape(-1, CHUNK, STEPS).all(1).argmax(1))((at + dt + np.arange(STEPS) * (D // STEPS)) % D)
                span = [dt for dt in range(-500, 501) if (lambda v: ((zone <= v) & (v < D - zone)).all())((mine + dt) % D)]
                fits[i] &= any((first(dt) == t).all() for dt in span)
    return fits == [True, False]


def tags_follow(drop):
    """True if each tag on 800 values is the key of its verifier less the digit times the value, so that a hash on sums of tags follows from keys and opened values."""
    n = base.Strict(0, drop)
    w, v = world_of(n)[0], res(800, Q, 1)
    x = sample(n, w[0]["s"], Q, v, "plain")
    got = {h: Holder(n, 0, w[0]).tags_of(h, x) for h in BAD}
    return all(((keys_of(w[h]["v"][0][0], Q, "plain", 0, x["top"], t) - np.outer(w[h]["v"][0][0][0], v) - m) % Q == 0).all() for h, (t, m) in got.items())


def cells(n):
    """Two corrupt verifiers test whether the counters keep the true values, or decoys, away from the edges of cells. With the rule dropped, Q2 exceeds a multiple of the cell by a third of it."""
    n.met.add("p divides Q2")
    w, fits, both = world_of(n)[0], [True, True], (res(400, Q, 1), res(400, Q, 2))
    model.Q2 = Q2 + 21001 * ("p divides Q2" in n.drop)
    try:
        x, D = sample(n, w[0]["s"], Q, both[0], "plain"), model.Q2 // Q
        for h in BAD:
            got = Holder(n, 0, w[0]).tags_of(h, x)[0]
            for i, v in enumerate(both):
                for t, d, k in zip(got, *w[h]["v"][0][0]):
                    at = (d * (centre(x["top"], Q) - D * v) - apply(x["a"], k, 0, 400) + spread(t, 400, Q)) % model.Q2 % D
                    fits[i] &= WIN // 4 <= min(at) and max(at) < D - WIN // 4
        return fits == [True, False]
    finally:
        model.Q2 = Q2


def any_mark(n, S): return any(n.ps[i].st["marks"] & set(S) for i in S)


def marked(n, call=False, **h):
    r = Run(n, [0, 1, 4], **h)
    if call and r.ok:
        r.call()
    return any_mark(n, (0, 1))


def bend(name, *path, by=1, to=(0,)):
    def hook(r, i, m):
        if i in to:
            x = m = copy.deepcopy(m)
            for k in path:
                x = x[k]
            x[0] = x[0] - by if x[0] >= by else x[0] + by  # it stays in its range
        return m
    return {"to " + name: hook}


def bend_rho(r, i, m): return dict(hand=m["hand"] | {1: (((m["hand"][1][0][0] + 1) % Q, *m["hand"][1][0][1:]), m["hand"][1][1])}) if i == 0 else m


def other_group(n):
    r = ready(n, [0, 1, 4])
    r.hook["to check"] = lambda r, i, m: dict(m, group=int(i == 1))
    r.check(0, claims(r))
    return any_mark(n, (0, 1))


def split(n, listed=True):
    """Party 4 opens another piece to party 1: in both tosses, under commitments that only party 1 is shown, or in toss 2 under the commitment that all hold."""
    alt = b"other piece"

    def to(e):
        def f(r, i, m):
            if i == 1:
                m["rnd"] = m["rnd"] | {4: alt}
            if i != 4:
                m["tags"][4] = r.p[4].tag(i, 4, i, r.p[i].dg, e, m["rnd"][4])
            return m
        return f
    first = {"to toss1": lambda r, i, m: dict(m, cm=m["cm"] | {4: [H("cm", r.p[4].sid, 4, e, alt) for e in range(4)]}) if i == 1 else m, "to project": to(0),
             "to toss2": lambda r, i, m: dict(z=r.log["project"][i]) if i != 4 else m}
    r = Run(n, [0, 1, 4], until="early", **(first if listed else {}), **{"to early": to(1)})
    if r.sent("early") is None or r.sent("early", 1) is None:
        return False
    a, b, c = r.p[0], r.p[1], r.p[4]
    got = sum(r.sent("early", p.i)[4][0][0] - p.chi.dot(p.z - p.G.dot(p.ct)) for p in (a, b)) + c.toward(4, 1, ("cover", 0))[0] + b.chi.dot(b.G).dot(c.pad)
    w = a.chi.dot(a.G) - b.chi.dot(b.G)
    return any(w % Q) and (got - w.dot(a.pad)) % Q == 0


def flipped(n, memory=True):
    """On padded pieces the coordinator changes one bit in the commitment of party 1 for toss 2, in the list that all are shown.
    It works if parties 0 and 1 open on one digest under two tosses, and their sums toward party 4 give a sum on a pad."""
    n.world, n.memory = world_of(n), memory
    n.ps = [Padded(n, i, n.world[0][i], i in BAD) for i in range(N)]
    flip = lambda c: [c[0], (c[1][0], xor(c[1][1], bytes([1] + [0] * 31))), *c[2:]]
    r = Run(n, [0, 1, 4], until="early", **{"to toss1": lambda r, i, m: dict(m, cm=m["cm"] | {1: flip(m["cm"][1])})})
    if r.sent("early") is None or r.sent("early", 1) is None:
        return False
    a, b, c = r.p[0], r.p[1], r.p[4]
    got = sum(r.sent("early", p.i)[4][0][0] - p.chi.dot(p.z - p.G.dot(p.ct)) for p in (a, b)) + c.toward(4, 1, ("cover", 0))[0] + b.chi.dot(b.G).dot(c.pad)
    w = a.chi.dot(a.G) - b.chi.dot(b.G)
    return a.dg == b.dg and any(w % Q) and (got - w.dot(a.pad)) % Q == 0


def padded_honest(n):
    n.world, n.memory = world_of(n), True
    n.ps = [Padded(n, i, n.world[0][i], i in BAD) for i in range(N)]
    r = ready(n, [0, 1, 4])
    return r.true() and r.call() and not any(p.st["marks"] for p in n.ps)


def toward(n):
    r = Run(n, [0, 1, 4], until="early")
    b = r.p[1]
    return (r.sent("early", 1)[0][0][0] - res(1, Q, "zs", b.st["k"][4], (b.sid, 0, ("cover", 0)))[0] - b.chi.dot(b.z - b.G.dot(b.ct)) - b.chi.dot(b.G).dot(b.pad)) % Q == 0


def ready(n, S, **h):
    for _ in range(8):
        r = Run(n, S, **h)
        if r.ok:
            return r


def false_claim(n, move):
    r = ready(n, [0, 4, 5])
    if move:
        r.hook["check"] = lambda r, out: out[4].update({0: r.p[4].claim(0, cen(lanes_of(r.p[4].ck[3], 0, r.p[4].ck[1])[:, 0], P))})
    return r.check(0, claims(r, 1))


def group_twice(n):
    r, got = ready(n, [0, 4, 5]), []
    p = r.p[0]
    for c in (claims(r), claims(r)[:1]):
        r.check(0, c)
        if r.sent("check") is None:
            return False
        own = p.ck[2][1][:, M:].dot(np.concatenate([p.toward(4, 6, "zeta"), p.toward(4, 6, "zeta'")]))
        got.append((r.sent("check")[4][0][0] - own + p.ck[2][2].dot(p.ct - p.pad), p.ck[2][2]))
    return all((got[0][0] - got[1][0] - (got[0][1] - got[1][1]).dot(p.ph)) % Q == 0)


def two_views(n):
    r = ready(n, [0, 1, 4])
    out, (a, b, d) = {i: r.p[i].check(group=0, claims=claims(r)[:1 + (i != 1)]) for i in r.S}, (r.p[i] for i in r.S)
    got = out[0][4][0][0] + out[1][4][0][0] + d.toward(4, 6, "zeta")[:3] + a.ck[2][1][:, M + 6:].dot(d.toward(4, 6, "zeta'"))
    return all((got - a.Y[:3] - b.Y[:3] - a.ck[2][0].dot(a.f) - b.ck[2][0].dot(b.f)) % Q == 0)


def held_back(n):
    """A set-up on the disks of n.world up to its last message. It gives the write at one party, or None."""
    setup(n, "test_share", n.world)
    ps, t = n.builders, n.log.get("test_share")
    return t and None not in t.values() and (lambda i: ps[i].store(tags={j: t[j][i] for j in t if j != i}))


def two_runs(early, goal):
    """Party 0 writes a first set-up, before a second one starts or while both are open, and the others write the second.
    The goal is two stores on one key, a second write at party 0, or a mark on an honest party in a session on the two stores."""
    def play(n):
        n.world = deal(n)
        first = held_back(n)
        wrote = early and first(0)
        second = held_back(n)
        if not (second and (wrote or first(0)) and all([second(i) for i in range(1, N)])):
            return False
        sid = lambda i: n.world[0][i]["sid"]
        if goal == "marks":
            return any(Run(n, [0, 1, 2], until="multiply") and any_mark(n, (0, 1, 2)) for _ in range(4))
        return sid(0) != sid(1) if goal == "stores" else sid(0) != sid(1) and second(0) and sid(0) == sid(1)
    return play


def fault(n):
    """A word of the own secret changes on the disk of party 0, and both partners mark it."""
    n.world = world_of(n)
    n.world[0][0]["s"][3] += 1
    Run(n, [0, 1, 2], until="multiply")
    return all(n.ps[h].st["marks"] == {0} for h in (1, 2))


def kernel_of(A):
    """A vector x, not zero, with A x = 0 modulo Q, for a matrix with more columns than rows."""
    m, A = len(A), [[int(v) % Q for v in row[:len(A) + 1]] for row in A]
    for i in range(m):
        j = next(r for r in range(i, m) if A[r][i])
        A[i], A[j] = A[j], A[i]
        A[i] = [v * pow(A[i][i], -1, Q) % Q for v in A[i]]
        A = [row if r == i else [(u - row[i] * v) % Q for u, v in zip(row, A[i])] for r, row in enumerate(A)]
    return O([-row[m] % Q for row in A] + [1])


def read(v, keys, tags):
    """The values that a verifier with the digits v[0] reads."""
    return (GQ.dot(keys) - GQ.dot(tags)) * pow(int(GQ.dot(v[0])), -1, Q) % Q


def other_s(n, split=True):
    """Party 4 holds s + (Q2/Q) x toward party 1, for an x that vanishes on the 18 places of the set-up. This needs more than 18 entries, so all own secrets have 24 here.
    The play works if parties 0 and 1 store, and then both pass the digit test of step 5 on two values of the listed masks."""
    model.K2, size, places = 3, 3 * DEG, RANK * DEG + EQ

    def grow(ps, out):
        p = ps[4]
        a = vectors((p.sid, 4, "share"), places)
        p.x = np.append(kernel_of(matrix(lambda e: apply(a, e, 0, places), size)), O([0] * (size - places - 1)))
        p.other = {1: p.s + Q2 // Q * p.x}
        out[4][1] = p.differences(1, p.other[1])

    def show(p, m):
        c = n.builders[4]
        return dict(m, listed=m["listed"] | {4: (m["listed"][4] + split * c.chi0[:, :-ES].dot(Q2 // Q * c.x)) % Q2}) if p.i == 1 else m

    def up(r, out):
        p, c = r.p[4], n.builders[4]
        p.st["s"] = c.other[1]
        out[4]["hand"][1] = p.handed(1)
        p.st["s"] = c.s
        p.hw_[1][:M] = (p.y - apply(p.listed["a"], c.x, 0, M)) % Q
    try:
        n.world = setup(n, grow=grow, **{"to commit_share": show})
        for _ in range(4 if n.world else 0):
            r = Run(n, [0, 1, 4], until="multiply", upload=up)
            if "multiply" in r.log:
                got = [read(r.p[h].st["v"][4][0], r.p[h].key[4], r.p[4].hand_[h])[:M] for h in (0, 1)]
                return r.sent("multiply") is not None and n.refused[-1] == (1, "multiply", "K4") and not r.p[1].st["marks"] and all(got[0] == r.p[4].y % Q) and all(got[1] == r.p[4].hw_[1][:M]) and any(got[0] != got[1])
        return False
    finally:
        model.K2 = K2


def two_shares(n, names=None):
    """Party 1 is shown another listed sample of the share of party 4, and the opening that fits it. The play works if parties 0 and 1 store keys on two values, under this number of names if one is given."""
    def commit(ps, out):
        p = ps[4]
        p.w1 = (p.w0 + O(np.arange(len(p.w0)) == 0)) % Q
        p.x1 = sample(n, p.s, Q, p.w1, (p.sid, 4, "share"))
        p.t0[1] = p.tags_of(1, p.x1)
        out[4][1][1] = p.t0[1][0], p.tag(1, 4, 1, p.dg, p.x1["top"], p.t0[1][0])

    def opened(ps, out): out[4][1][1] = H("x", getattr(ps[1], "dg1", 0), ps[4].t0[1][1].dot(ps[4].chi1.T) % Q)
    def tested(ps, out): out[4].update({h: ps[4].tag(h, 4, h, getattr(ps[h], "dg2", 0)) for h in ps[4].o})
    to1 = lambda f: lambda p, m: dict(m, listed=m["listed"] | {4: f(n.builders[4])}) if p.i == 1 else m
    w = setup(n, commit_share=commit, open_share=opened, test_share=tested, **{"to open_share": to1(lambda p: p.x1["top"]), "to test_share": to1(lambda p: p.chi1.dot(p.w1) % Q)})
    if w is None:
        return False
    got = [(w[0][h]["v"][4][1] - w[0][4]["p"][h][1]) * pow(int(GQ.dot(w[0][h]["v"][4][0][0])), -1, Q) % Q for h in (0, 1)]
    return all(got[0] == w[0][4]["f"][:RANK * DEG]) and (got[1][0] - got[0][0]) % Q == 1 and names in (None, len({w[0][h]["name"] for h in (0, 1)}))


def retried(n):
    """Party 4 moves a mask value in four trees toward party 0, and guesses their digits in the hash until the test of s passes. A first guess does not count."""
    e, tries = O(np.arange(ES) == 0), []

    def grow(ps, out):
        d = out[4][0][0]
        for c in range(4):
            d[c][-ES:] = (d[c][-ES:] + e) % Q2
        out[4][0] = d, ps[4].tag(0, 4, 0, ps[4].sid, d)

    def run(p, m):
        c = n.builders[4]
        for g in itertools.product(range(4), repeat=4) if p.i == 0 else [None]:
            if g:
                tries.append(g)
                m = dict(m, hand=m["hand"] | {4: H("s", c.sid, [(c.chi0.dot(x) - d * e) % Q2 for x, d in zip(c.sub[0], g + (0,) * (2 * C - 4))])})
            out = p.commit_share(**m)
            if out is not None:
                return out
    w = setup(n, grow=grow, **{"run commit_share": run})
    return w is not None and len(tries) > 1 and list(w[0][0]["v"][4][0][0][:2]) == [4 * tries[-1][0] + tries[-1][1] - 8, 4 * tries[-1][2] + tries[-1][3] - 8] and not w[0][0]["marks"]


def second_toss(n):
    setup(n, until="open_s")
    p = n.builders[0]
    first, more = p.chi0, p.open_s(toss=b"another toss")
    return more is not None and all((n.log["open_s"][0][0] - more[0] - (first - p.chi0)[:, :-ES].dot(p.s)) % Q2 == 0)


def early_search(n):
    """A mask of the share of party 4 has a longer noise. Party 0 is sent new counters and a hash for each column and threshold. Then all store, and a long shift follows."""
    D, v, digits, seen = Q2 // Q, RANK * DEG, [], {}
    step_, at = D // STEPS, O(np.arange(v + EQ) == v)

    def commit(ps, out):
        p = ps[4]
        p.x0 = x = sample(n, p.s, Q, p.w0, (p.sid, 4, "share"), 0, 2 * step_ * at)
        p.true = x["e"][v] - x["res"][v]
        x["res"] = x["res"] + at * (step_ * 9 // 4)
        p.t0 = {h: p.tags_of(h, x) for h in p.o}
        out[4] = x["top"], {h: (p.t0[h][0], p.tag(h, 4, h, p.dg, x["top"], p.t0[h][0])) for h in p.o}

    def fits(p, m, c, theta):
        a = n.builders[4]
        ctr, tags = copy.deepcopy(a.t0[0])
        A = apply(a.x0["a"], a.st["p"][0][0][c], 0, v + EQ)
        t = ctr[c][v // CHUNK] = min(range(STEPS), key=lambda t: abs(cen(A[v] + t * step_ + (2 * theta - 1) * a.true // 2, D)))
        tags[c, v] = (A[v] + t * step_ + D // 4) % Q2 // D
        for side in {(A[v + 1] + t * step_ + x) % Q2 // D for x in (-WIN, WIN)}:  # the other value of the chunk may lie at an edge
            tags[c, v + 1], o = side, seen[0]
            p.open_share(**dict(o, hand=o["hand"] | {4: (ctr, a.tag(0, 4, 0, a.dg, a.x0["top"], ctr))}))
            if p.test_share(**dict(m, hand=m["hand"] | {4: H("x", a.dg1, tags.dot(a.chi1.T) % Q)})) is not None:
                return True

    def run(p, m):
        for c in range(C if p.i == 0 else 0):
            lo, hi = -8, 7
            while lo < hi:
                theta = (lo + hi + 1) // 2
                lo, hi = (theta, hi) if fits(p, m, c, theta) else (lo, theta - 1)
            digits.append(lo)
        if p.i == 0:
            p.open_share(**seen[0])
        return p.test_share(**m)
    n.world = setup(n, commit_share=commit, **{"to open_share": lambda p, m: seen.setdefault(p.i, m), "run test_share": run})
    return n.world is not None and any(one(upload=shift(), project=short_z, early=moved(digits))(n) for _ in range(2))


def two_masks(how):
    """Parties 4 and 5 hold masks toward party 1 that differ by +1 and -1 in one entry: by a second listed sample, or by handing all masks but one.
    It works if parties 0 and 1 pass step 5 on two values."""
    def play(n):
        alt = {}

        def up(r, out):
            for j, sign in ((4, 1), (5, -1)):
                p = r.p[j]
                cnt = M if how == "listed" else 1
                out[j]["ys"] = (first := sample(n, p.st["s"], Q, p.y[:cnt] % Q, p.lab(j, "y")))["top"]
                for h in p.o:
                    y, rest = (p.y + sign * (h == 1) * O(np.arange(M) == 5)) % Q, p.hw_[h][M:]
                    p.listed = sample(n, p.st["s"], Q, y, p.lab(j, "y")) if how == "listed" and h == 1 else first
                    alt.update({j: p.listed["top"]} if h == 1 else {})
                    out[j]["hand"][h] = p.handed(h, np.concatenate([y[cnt:], rest]))
                    p.hw_[h] = np.concatenate([y, rest])
        for _ in range(4):
            r = Run(n, [0, 1, 4, 5], until="multiply", upload=up, **{"to toss1": lambda r, i, m: dict(m, ys=m["ys"] | alt) if i == 1 else m})
            if "multiply" in r.log:
                got = [read(r.p[h].st["v"][4][0], r.p[h].key[4], r.p[4].hand_[h])[:M] for h in (0, 1)]
                return all(r.sent("multiply", h) is not None for h in (0, 1)) and any(got[0] != got[1])
        return False
    return play


def bare_opening(n):
    setup(n, until="open_s")
    p = n.builders[0]
    return all(n.log["open_s"][0][0] == p.chi0[:, :-ES].dot(p.s) % Q2)


def setup_bent(name, *path, by=1):
    """The coordinator changes a message between two honest parties. It works if both store and a session then marks one."""
    def play(n):
        hook = bend(name, *path, by=by)["to " + name]
        n.world = setup(n, **{"to " + name: lambda p, m: hook(None, p.i, m)})
        return n.world is not None and marked(n)
    return play


def called(n, S=(0, 4, 5), **hook):
    r = ready(n, list(S), **{k: v for k, v in hook.items() if k == "upload"})
    r.hook.update(hook)
    return r, r.call()


def raise_score(r, out): out[4][0] = r.p[4].o_[0] = (out[4][0] + 1) % P


def false_score(how=None):
    def prove(r, out):
        out[4][1].update({h: r.p[4].proof_to(h, top=True) for h in r.p[4].o})
    hooks = {None: {}, "top": dict(prove=prove), "none": {"to accept": lambda r, i, m: dict(m, proofs={})}}[how]
    return lambda n: called(n, score=raise_score, **hooks)[1]


def late_leaf(n):
    """Party 4 takes another direction after the toss."""
    def score(r, out):
        p = r.p[4]
        node, p.wit[0][:4] = p.hashes, O([(p.wit[0][0] + 2) % 3 - 1 if p.wit[0][0] < 2 else 0, 1, 1, 1]) % P
        p.bind()
        p.hashes = node
        out[4] = p.score()
    return called(n, score=score)[1]


def short_leaf(n):
    """Party 4 binds a leaf of one sample, picks two entries and kappa after the toss, and sends six values as the later stage."""
    def up(r, out):
        p = r.p[4]
        p.leaf = [(sample(n, p.st["s"], P, w[:1], p.lab(4, "leaf")), p.fresh()) for w in p.wit]
        p.hashes = [H("leaf", p.sid, 4, k, z, x["top"]) for k, (x, z) in enumerate(p.leaf)]
        out[4]["node"] = H("node", p.hashes)

    def score(r, out):
        p = r.p[4]
        w = p.wit[0]
        w[1:4] = O(max(itertools.product((-1, 0, 1), (-1, 0, 1), (0, 1)), key=lambda x: (w[4] + x[2] * p.rot(4).dot(O([w[0], x[0], x[1]]))) % P)) % P
        out[4], p.proof = p.score(), lambda w, last, link: proof(p, np.append(w, last), link)

    def proof(p, w, link):
        p.w_, p.later = w, sample(n, p.st["s"], P, w[1:], p.lab(4, "later"))
        p.pub = p.leaf[0][0]["top"], p.leaf[0][1], p.hashes[1], p.later["top"], link
        return p.pub, {h: p.proof_to(h) for h in p.o}
    return called(n, upload=up, score=score)[1]


def shifted(r, out):
    """The leaf of party 4 holds its share of E plus 1."""
    p = r.p[4]
    for w in p.wit:
        w[4] = (w[4] + 1) % P
    p.bind()
    out[4]["node"] = p.node


def shifted_share(how=None):
    lam = lambda r: res(1, P, r.p[4].seed)[0]
    less = lambda j: lambda r, i, m: dict(links=m["links"] | {j: (m["links"][j] - lam(r)) % P})

    def retag(r, i, m):
        p, (pub, (x, _)) = r.p[4], m["proofs"].get(4, (0, (0, 0)))
        return dict(m, proofs=m["proofs"] | {4: (pub, (x, p.tag(i, 4, i, p.statement(4, p.links[4]), pub, x)))}) if i != 4 else m
    hooks = {None: {}, "own": {"to weigh": less(0)}, "view": {"to weigh": less(4), "to accept": retag}}[how]
    return lambda n: called(n, upload=shifted, **hooks)[1]


def other_call(n):
    """The leaf holds a shifted share, and Answer is handed the replies of an earlier Check on another group."""
    r = ready(n, [0, 4, 5], upload=shifted)
    c = r.all("check", lambda i: dict(group=1, claims=claims(r)))
    r.hook["to accept"] = lambda r, i, m: dict(m, group=1, hand={j: c[j][i] for j in r.S if j != i})
    return r.call()


def fit_after(what):
    """A false witness or score, fitted to weights that are known before the score or the later value. For the score a session gives 25 tries, by the noise of the later sample."""
    def play(n):
        for _ in range(60):
            found = []

            def bad(r, out):
                p = r.p[4]
                p.wit[0][:4] = O([2 if what == "score" else 1, 0, 0, 1])
                p.bind()
                out[4]["node"] = p.node

            def score(r, out):
                p = r.p[4]
                w, true = p.wit[0], out[4][0]
                n0, link = p.rot(4).dot(w[:3]) % P, (w[5] + res(1, P, p.seed)[0] * w[4]) % P
                p.k = 0
                for t in range(1, 26 if what == "score" else P):
                    p.scores = {j: out[j][0] for j in r.S} | {4: (true + t) % P}
                    if what == "score":
                        p.later = sample(n, p.st["s"], P, O([n0]), p.lab(4, "later"), 0, t - 13 << CUTS[P])
                    chi = p.coins(4, 0, (p.leaf[0][0]["top"], 0, 0, p.later["top"] if what == "score" else 0, link), 0, 0)[0]
                    u, v = (6 * chi[0], chi[5]) if what == "score" else (t * chi[5], chi[4] - chi[5])
                    if v[0] % P and (u[0] * v[1] - u[1] * v[0]) % P == 0:
                        x = -u[0] * pow(int(v[0]), -1, P) % P
                        found.append((p.later if what == "score" else None, (n0 + x * (what != "score")) % P, link))
                        out[4][0] = p.o_[0] = (true + (x if what == "score" else t)) % P
                        return
                raise StopIteration

            def prove(r, out):
                p = r.p[4]
                if found:
                    out[4] = p.proof(p.wit[0], *found[0][1:])
                    if found[0][0]:
                        p.later, p.pub = found[0][0], (*p.pub[:3], found[0][0]["top"], p.pub[4])
                        p.later["res"] = p.later["res"] - p.later["e"]
                        out[4] = p.pub, {h: p.proof_to(h) for h in p.o}
            out = called(n, upload=bad, score=score, prove=prove)[1]
            if found:
                return out
        return False
    return play


def moved_shares(n):
    """Parties 4 and 5 raise their scores and move their shares of the link by x and -x, so that Check still meets the true sum. Each tries scores and noises of its later sample
    until some x cancels its false score under the weights, about one try in 257, and they stop when the two values of x fit."""
    found = {}

    def tries(p, true):
        w = p.wit[0]
        n0, link = p.rot(p.i).dot(w[:3]) % P, (w[5] + res(1, P, p.seed)[0] * w[4]) % P
        p.k = 0
        for later in [sample(n, p.st["s"], P, O([n0]), p.lab(p.i, "later"), 0, t - 12 << CUTS[P]) for t in range(25)]:
            for t in range(1, P):
                p.scores = {p.i: (true + t) % P}
                chi = p.coins(p.i, 0, (p.leaf[0][0]["top"], 0, 0, later["top"], link), 0, 0)[0]
                u, v = t * chi[5], chi[6]
                if v[0] % P and (u[0] * v[1] - u[1] * v[0]) % P == 0:
                    x = -u[0] * pow(int(v[0]), -1, P) % P
                    yield x, (t, later, n0, (link + x) % P)

    def score(r, out):
        seen = {4: {}, 5: {}}
        for both in zip(*(tries(r.p[j], out[j][0]) for j in BAD)):
            for j, (x, rest) in zip(BAD, both):
                seen[j][x] = rest
                mate = seen[9 - j].get(-x % P)
                if mate and (rest[0] + mate[0]) % P:
                    found.update({j: rest, 9 - j: mate})
                    for i in BAD:
                        out[i][0] = r.p[i].o_[0] = (out[i][0] + found[i][0]) % P
                    return
        raise StopIteration

    def prove(r, out):
        for j, (_, later, n0, link) in found.items():
            p = r.p[j]
            p.proof(p.wit[0], n0, link)
            p.later, p.pub = dict(later, res=later["res"] - later["e"]), (*p.pub[:3], later["top"], link)
            out[j] = p.pub, {h: p.proof_to(h) for h in p.o}
    for _ in range(6):
        answered = called(n, score=score, prove=prove)[1]
        if found:
            return answered
    return False


def shared_masks(n, alone=False):
    """Verifiers solve the masks from the true witness and from another one that meets the statement. Two compare the top mask, or one tests the opening of the column test."""
    r, _ = called(n)
    p, (pub, hand) = r.p[0], r.sent("prove")
    w, lam = p.w_, res(1, P, p.seed)[0]
    a = O([(w[0] + 2) % P % 3 - 1 if w[0] < 2 else 0, w[1], w[2]]) % P
    n1 = p.rot(0).dot(a) % P
    E = (p.scores[0] - w[3] * n1) % P

    def top(h, w):
        v, x = r.p[h].st["v"][0][0], hand[h][0]
        k = np.concatenate([keys_of(v, P, p.lab(0, u), 0, t, c) for u, t, c in zip(("leaf", "later"), (pub[0], pub[3]), x[1])], 1)
        km = keys_of(v, P, p.lab(0, "masks"), p.slice(0, h, 3 * EP), x[0], x[1][2])
        line = [[(pack(k[:, i]) - pack(v[0]) * w[i]) % P, w[i] * ONE] for i in range(7)]
        chi, cw = p.coins(0, h, pub, x[0], x[1])
        g = [sum(kmul(c, f[e]) for c, f in zip(chi, relation(line, p.rot(0), p.scores[0], pub[4], lam))) for e in (1, 2)]
        high = (x[3][1] - g[1]) % P
        low = (x[3][0] - g[0] - lift([pack(km[:, EP + i]) for i in range(EP)]) + kmul(high, pack(v[0]))) % P
        return (x[2] - cw[:, :-EP].dot(np.concatenate([w, low, high]))) % P if alone else high
    d = np.concatenate([a, O([w[3], E, (pub[4] - lam * E) % P, n1])])
    return not any(top(4, w)) and any(top(4, d)) if alone else all(top(4, w) == top(5, w)) and any(top(4, d) != top(5, d))


def two_leaves(n):
    r = ready(n, [0, 4, 5])
    o, p = {i: r.p[i].score() for i in r.S}, r.p[0]
    x = [p.prove(k=k, scores={j: o[j][k] for j in r.S}) for k in (0, 1)]
    return x[1] is not None and all(diff(x[0][0][0], x[1][0][0], P) == (p.wit[0] - p.wit[1]) % P)


def two_scores(n):
    """The two scores of party 0, less the pads toward the cheaters, differ by kappa <rot, a - a'> in six sessions, and not always by zero."""
    gaps = []
    for _ in range(6):
        r = ready(n, [0, 4, 5])
        p, o = r.p[0], r.p[0].score()
        pad = [sum(r.p[j].zs(1, P, "E", r.p[j].sid, k, over=[0])[0] for j in BAD) for k in (0, 1)]
        gaps.append((o[0] - o[1] + pad[0] - pad[1]) % P)
        if gaps[-1] != p.wit[0][3] * r.p[4].rot(0).dot(p.wit[0][:3] - p.wit[1][:3]) % P:
            return False
    return any(gaps)


def old_score(n):
    """Party 1 is asked for no score, and all are shown its score of an earlier session."""
    kept = ready(n, [0, 1, 4]).p[1].score()
    r = ready(n, [0, 1, 4])
    r.call(0, {0: r.p[0].score(), 1: kept, 4: r.p[4].score()})
    return any_mark(n, (0, 1))


def replayed(n):
    """A message of Check from party 1 is recorded after a call, and party 0 gets it again in the next session."""
    a = ready(n, [0, 1, 4])
    a.call()
    c = claims(a)
    kept = a.all("check", lambda i: dict(group=1, claims=c))
    b = ready(n, [0, 1, 4])
    now = b.all("check", lambda i: dict(group=1, claims=c))
    b.p[0].accept(group=1, hand={1: kept[1][0], 4: now[4][0]})
    return any_mark(n, (0, 1))


def other_score(who):
    """The coordinator shows another score of party 1 to party 0, or to all."""
    return lambda n: marked(n, True, **{"to prove": lambda r, i, m: dict(m, scores=m["scores"] | {1: (m["scores"][1] + 1) % P}) if i in who else m})


def within_slack(n):
    """On scores with a slack of 1 the coordinator shows all members the score of party 1 plus 1. It works if both honest parties answer."""
    n.slack = True
    r, answered = called(n, (0, 1, 4), **{"to prove": lambda r, i, m: dict(m, scores=m["scores"] | {1: (m["scores"][1] + 1) % P})})
    return answered and r.p[0].scores[1] == (r.p[1].o_[0] + 1) % P


def moved_score(by):
    """A control on the slack, under all rules: party 4 moves its own score."""
    n = base.Strict(0)
    n.slack = True

    def score(r, out): out[4][0] = r.p[4].o_[0] = (out[4][0] + by) % P
    return called(n, score=score)[1]


def two_slopes(n):
    """A leaf whose first value is 0 under a noise of half a cell. After the toss party 4 opens it as 0 or as 1, and both meet the relation."""
    def up(r, out):
        p = r.p[4]
        p.wit[0][0] = 0
        p.leaf[0] = sample(n, p.st["s"], P, p.wit[0], p.lab(4, "leaf"), 0, O([Q2 // P // 2] + [0] * 5)), p.leaf[0][1]
        p.hashes[0] = H("leaf", p.sid, 4, 0, p.leaf[0][1], p.leaf[0][0]["top"])
        out[4]["node"] = H("node", p.hashes)

    def score(r, out):
        p = r.p[4]
        p.wit[0][0] = p.seed[0] % 2
        out[4] = p.score()
    return called(n, upload=up, score=score)[1]


def no_margin(n):
    """Up to four sessions of three honest parties."""
    for _ in range(4):
        r = Run(n, [0, 1, 2])
        if r.ok:
            r.call()
        if any_mark(n, (0, 1, 2)):
            return True
    return False


def copied(copies):
    """Outside the model, under all rules: the process of party 0 is copied in a ready session, and each copy is called on a leaf of its own."""
    n = base.Strict(0)
    r = ready(n, [0, 4, 5])
    o, p = {i: r.p[i].score() for i in r.S}, r.p[0]
    x = [q.prove(k=k, scores={j: o[j][k] for j in r.S}) for k, q in enumerate([p, copy.deepcopy(p) if copies else p])]
    return x[1] is not None and all(diff(x[0][0][0], x[1][0][0], P) == (p.wit[0] - p.wit[1]) % P)


def repeated(again):
    """Outside the model, under all rules: party 0 grows its trees and serves the transfers toward party 4. Then it starts again under the same name, on the same bytes or on new ones, and the set-up ends well.
    Party 4 leaves out other leaves the second time. It gives what the cheaters then compute from leaves, recorded samples and their two shares: own secret, share, engine key and an opened leaf."""
    n = base.Strict(0)
    world, sid, n.trees = deal(n), n.rng.bytes(16), {}

    def grow(p, m, same=again):
        kept = n.rng
        n.rng = np.random.default_rng(7) if p.i == 0 and same else kept
        out, n.rng = p.grow(**m), kept
        return out
    grow(Builder(n, 0, world[0][0]), dict(sid=sid), True)
    first = [col[:3] for col in n.trees[0, 4]]  # the ideal transfers, on the choice 3 in each tree
    n.world = setup(n, world=world, **{"to grow": lambda p, m: dict(sid=sid), "run grow": grow})
    c = n.builders[4]
    t, d = next((t, d) for t, d in enumerate(c.subkey[0][0]) if d != 3)
    held = dict(enumerate(first[t])) | {x: z for x, z in enumerate(n.trees[0, 4][t]) if x != d}
    s = n.log["grow"][0][4][0][t][:-ES] + sum(c.stream(z, 0, 4, t, x)[:-ES] for x, z in held.items())
    opened = lambda top, p, label: decode(centre(top, p) - apply(vectors(label, len(top)), s, 0, len(top)), p)
    share = opened(n.log["commit_share"][0][0], Q, (sid, 0, "share"))[:RANK * DEG]
    key = cen(sum(w * f for w, f in zip(lag([1, 5, 6], 0), [share] + [world[0][j]["f"][:RANK * DEG] for j in BAD])), Q)
    r, _ = called(n)
    leaf = opened(r.sent("prove")[0][0], P, r.p[4].lab(0, "leaf"))
    return [all(x == y) for x, y in ((s, world[0][0]["s"]), (share, world[0][0]["f"][:RANK * DEG]), (key, world[1]), (leaf, r.p[0].wit[0]))]


def honest(S, slack=False):
    def play(n):
        n.slack = slack
        r = ready(n, list(S))
        return r.true() and r.call(len(S) % 2) and r.check(1, claims(r)) and not any(p.st["marks"] for p in n.ps)
    return play


changed = lambda *to: lambda n: marked(n, **bend("toss1", "ys", 1, by=2**12, to=to))
TABLE = [
    ("no store at a start", "a second set-up starts beside a store, and two stores stand on one key", [two_runs(True, "stores")]),
    ("one run of the set up", "the same, from two set-ups side by side", [two_runs(False, "stores")]),
    ("no store at a start, no store at the write", "a second set-up is written over a store", [two_runs(True, "over")]),
    ("one run of the set up, name from the last digest", "two stores under one name mark honest provers in a session", [two_runs(False, "marks")]),
    ("mask row", "an opening with no mask shows four sums on s", [bare_opening]),
    ("set up in order", "a step that answers again, under another toss, shows the same", [second_toss]),
    ("a refusal closes the set up", "guesses at a refused test read two digits, and all store with no mark", [retried]),
    ("a refusal closes the set up, set up in order", "a binary search in the set-up reads all digits and passes a long shift", [early_search]),
    ("range of differences, bits of long keys, one opening of s", "two verifiers pass the digit test on two values of one listed sample", [other_s]),
    ("range of differences, bits of long keys, test of s", "the same with no test", [lambda n: other_s(n, False)]),
    ("samples in the digest of the set up, one opening of the share", "two verifiers store keys on two values of one share, under one name", [lambda n: two_shares(n, 1)]),
    ("samples in the digest of the set up, echo of the set up", "the same with no echo, under two names", [lambda n: two_shares(n, 2)]),
    ("echo of the set up, column test of the share", "a changed counter is stored, and marks an honest prover", [setup_bent("open_share", "hand", 1, 0, 3, by=32)]),
    ("tag on the store", "a changed word of s has its honest holder marked by both partners", [fault]),
    ("drop ends sessions", "sessions that outlive their marks give digits and the phase", [outlive]),
    ("unmarked now", "the same with no drop, if marks are read at the start only", [lambda n: outlive(n, False)]),
    ("size", "a set under T shows the phase", [lambda n: leak(Run(n, [0, 4], until="multiply", **HOLD))]),
    ("task", "a layout from the coordinator opens the square of a mask", [base.open_mask]),
    ("one run of the set up, store in the task", "two stores on one key mark honest provers in a session", [two_runs(False, "marks")]),
    ("own nonce", "a replayed list of nonces shows a difference of masks", [lambda n: twice(n, "nonces")]),
    ("labels", "labels with no sid show a difference of masks", [lambda n: twice(n, "labels")]),
    ("use in the label", "two uses on one vector show differences of values, or an opened leaf", [lambda n: same_place(n, "use"), leaf_on_masks]),
    ("slices", "two verifiers on one slice see a difference of pads", [lambda n: same_place(n, "slices")]),
    ("fresh noise", "counters tell the noise of a sample from a decoy", [counters]),
    ("a dither for each place", "the same, if one dither serves all places of a column", [one_dither]),
    ("p divides Q2", "counters tell the values from decoys", [cells]),
    ("margin", "counters with no margin mark honest provers", [no_margin]),
    ("vectors", "one vector in two sessions shows a difference of phases", [lambda n: base.twice(n, "vectors")]),
    ("weights", "a weight from a message shows the phase", [one(**{"to upload": lambda r, i, m: dict(m, lam=2 * weight(r.S, 0) % Q) if i == 0 else m})]),
    ("pad on samples", "two samples with no pad give a relation on two phases", [lambda n: base.two(n, "samples")]),
    ("tag on samples", "a changed counter marks an honest prover", [lambda n: marked(n, **bend("toss1", "hand", 1, 0, 1, 2, by=32))]),
    ("listed in the digest, listed samples in the tag", "a changed listed sample marks an honest prover", [changed(0)]),
    ("own samples, listed samples in the tag", "the same, if all members are shown the change", [changed(0, 1, 4)]),
    ("listed in the digest", "two verifiers pass step 5 on two values of the masks", [two_masks("listed")]),
    ("counts and ranges", "the same, by masks that are handed in place of listed", [two_masks("handed")]),
    ("samples first", "masks that follow toss 1 pass a long shift", [lambda n: fitted(n, "late")]),
    ("own commitment, own opening", "foreign commitments and pieces at the own place pass a long shift", [lambda n: fitted(n, "own")]),
    ("own commitment", "a changed bit of a padded piece gives two tosses on one digest and a sum on a pad", [flipped]),
    ("echo", "two views give a sum on a pad", [split]),
    ("commitments", "the same, by two openings of one commitment", [lambda n: split(n, False)]),
    ("K3", "a long shift with its true projection shows the phase", [one(upload=shift())]),
    ("K4", "a long shift with a short projection shows the phase", [one(upload=shift(), project=short_z)]),
    ("digit test", "a moved sum, claim or score passes", [one(upload=shift(), project=short_z, early=moved()), lambda n: false_claim(n, True), false_score()]),
    ("order", "a product share before the test shows the phase", [lambda n: leak(Run(n, [0, 4, 5], until="multiply", upload=shift(), project=short_z, **{"to multiply": lambda r, i, m: keep_dg(r, i, dict(hand=None))}))]),
    ("tag on opening", "a changed opening marks an honest prover", [lambda n: marked(n, **{"to multiply": bend_rho})]),
    ("mark", "a binary search reads all digits and passes a long shift", [search]),
    ("unmarked, unmarked now", "the same, if marks are not read", [search]),
    ("write first", "the same, with a crash after each verdict", [lambda n: search(n, True)]),
    ("pad over all", "a pad that leaves out the verifier shows a sum on a pad", [toward]),
    ("pad on products", "one product share of two shows the total phase", [base.products]),
    ("group", "two calls on one group give a sum on the phase", [group_twice]),
    ("tag names the group", "two groups under one view mark an honest prover", [other_group]),
    ("digest in vw", "a recorded message of Check marks an honest prover in the next session", [replayed]),
    ("claims hashed, claims in vw", "lanes that are known before the claims pass four false ones", [base.kernel]),
    ("beta", "two views of one group lose their pads", [two_views]),
    ("K9 class", "a false claim passes", [lambda n: false_claim(n, False)]),
    ("one proof", "two leaves of a block show a difference of witnesses", [two_leaves]),
    ("a slot for each attempt", "two scores of a block show a relation on witnesses", [two_scores]),
    ("own score", "on scores with a slack, a moved score of an honest party passes", [within_slack]),
    ("own score, witness test", "a foreign or an old score at the own place marks an honest prover", [other_score((0, 1, 4)), old_score]),
    ("tag on the proof", "a changed opening of a proof marks an honest prover", [lambda n: marked(n, True, **bend("accept", "proofs", 1, 1, 0, 2))]),
    ("listed fields in the tag", "a changed later sample marks an honest prover", [lambda n: marked(n, True, **bend("accept", "proofs", 1, 0, 3, by=2**9))]),
    ("statement in the tag, all tags first", "another score of an honest prover at one verifier marks it", [other_score((0,))]),
    ("column masks apart", "one verifier tells the witness from another one", [lambda n: shared_masks(n, True)]),
    ("proofs", "a call with no proofs passes a false score", [false_score("none")]),
    ("path", "a leaf that follows the toss passes", [late_leaf]),
    ("counts and ranges of a proof", "the same, from a leaf of one sample", [short_leaf]),
    ("count", "one more coefficient passes a false score", [false_score("top")]),
    ("score in the weights", "a score that follows the weights passes with an entry out of range", [fit_after("score")]),
    ("share in the weights", "two shares of the link that follow the weights pass two false scores", [moved_shares]),
    ("statement in the weights", "the first of the two, with the whole statement left out", [fit_after("score")]),
    ("later samples in the weights", "a value that follows the weights passes a false score", [fit_after("later")]),
    ("masks for each verifier", "two verifiers tell the witness from another one", [shared_masks]),
    ("link in the claims", "a leaf holds a shifted share", [shifted_share()]),
    ("own link", "the same, with a foreign share at the own place", [shifted_share("own")]),
    ("link of the view", "the same, with a proof on another share than the view lists", [shifted_share("view")]),
    ("group of Weigh", "the same, on the replies of another Check", [other_call]),
]
GENERAL = [one(upload=shift(), project=short_z, early=moved()), lambda n: false_claim(n, True), false_score(), two_slopes]
IDLE = [(x, "the test " + x, GENERAL) for x in ("K1", "K2", "C7", "K9 bound", "column test", "counters in the weights", "masks in the weights")]
IDLE += [(x, "the rule " + x + " alone", [changed(0), changed(0, 1, 4)]) for x in ("listed samples in the tag", "own samples")]
IDLE += [("witness test", "the rule witness test alone", [other_score((0, 1, 4)), old_score, within_slack])]
IDLE += [("listed in the digest", "the rule listed in the digest alone, for a mark", [changed(0)]), ("all tags first", "the rule all tags first alone", [other_score((0,))])]
IDLE += [("own commitment", "the rule own commitment alone, if the own piece is read from the list", [lambda n: fitted(n, "own"), lambda n: flipped(n, False)]), ("own opening", "the rule own opening alone", [lambda n: fitted(n, "own")])]
IDLE += [(x, "the rule " + x + " alone", [base.kernel]) for x in ("claims hashed", "claims in vw")]
IDLE += [("tag on differences of s", "the tag on differences of s", [setup_bent("hold", "hand", 1, 0, 2)]), ("statement in the tag", "the statement in the tag, which the view of Check holds too", [other_score((0,))])]
IDLE += [(x, "the rule " + x + " alone", [other_s, lambda n: other_s(n, False), two_shares, setup_bent("open_share", "hand", 1, 0, 3, by=32)]) for x in (
    "range of differences", "bits of long keys", "one opening of s", "test of s", "samples in the digest of the set up", "one opening of the share", "echo of the set up", "column test of the share")]
IDLE += [("no store at a start", "the rule no store at a start alone, for a second write", [two_runs(True, "over")])]
IDLE += [(x, "the rule " + x + " alone", [two_runs(e, g) for e in (True, False)]) for x, g in (("no store at the write", "over"), ("name from the last digest", "marks"), ("store in the task", "marks"))]


def main():
    import sys
    bad, only = [], sys.argv[1:]

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    pick = lambda rows: [x for x in rows if not only or x[0] in only]
    controls(check, pick(TABLE), pick(IDLE), [honest(S) for S in ([0, 1, 2], [0, 4, 5], [1, 2, 3, 5], range(6))] + [honest([0, 1, 4], True), padded_honest], base.Strict)
    check("the slack passes a score moved by 1 or -1, and none moved by 2 or -2", [moved_score(x) for x in (1, -1, 2, -2)] == [True, True, False, False])
    check("verdicts in the three searches that ran to the end, each on 8 digits of 4 bits: %s" % ", ".join(str(v) for v, _ in VERDICTS), VERDICTS == [(4 * C, True)] * 3)
    check("with no fresh noise each tag still follows from its key, and with no margin as well it does not", tags_follow(["fresh noise"]) and not tags_follow(["fresh noise", "margin"]))
    check("outside the model: two copies of a process show a difference of witnesses, and one process refuses", copied(True) and not copied(False))
    check("outside the model: a start of the set-up on repeated bytes gives the own secret, and with recordings the share, the engine key and an opened leaf; on new bytes it gives none", all(repeated(True)) and not any(repeated(False)))
    plain_ = [Run(base.Strict(i), [0, 4, 5], until="multiply", **HOLD) for i in range(10)]
    check("control on the judge of phases: with no shift the product share leaves and fits the decoy too, in 10 sessions", all(r.sent("multiply") is not None and not leak(r) for r in plain_))
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
