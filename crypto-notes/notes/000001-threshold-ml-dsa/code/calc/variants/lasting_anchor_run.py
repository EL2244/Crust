#!/usr/bin/env python3
"""proofs/glaze-lasting-anchor.md at full size, with signatures for a stock ML-DSA-87 verifier.
Run: python3 lasting_anchor_run.py   (from code/calc/variants; needs packages of ../requirements.txt, numba among them; six to ten minutes on one thread)

A store is dealt to 17 of 25 with tied links. These parties make an anchor, others join, and sets of 17 that hold joined parties sign in anchored sessions.
A link is ideal: it commits the share that its prover holds when it is made, with no tie. _lasting_full.py and _lasting_whole.py say what else is cut or ideal.
Controls run under all rules, where the named test must refuse. Most run again with this test dropped, or with the early test of the base, where the parties that judge must send the next message.
"""
import sys

import _lasting_whole as whole
from _lasting_whole import *

ROWS_A, NARROW = 69, np.arange(-60, 61)
narrow = lambda g, n: obj(NARROW[np.searchsorted(np.cumsum(np.exp(-NARROW**2 / (2 * 4.2**2))), g.random(n) * np.exp(-NARROW**2 / (2 * 4.2**2)).sum())])
vectors = lambda f, store, sid: f.ring.to(f.res(ROWS_A * f.nx, "anchor", store, sid).reshape(ROWS_A, f.rank, f.deg))
image = lambda f, a, own: f.ring.back(f.ring.add(f.ring.mul(a, own[:, None, :f.rank]), 2), f.Q).reshape(-1)
across = lambda f, g, chi: join(g.T.astype(float) @ limbs(chi, f.size)) % f.Q


class Stores(Disk):
    """Shares, anchors and links of one store. A party reads its own parts only."""

    def __init__(k, form, net, first):
        super().__init__(form, net, T, N)
        k.net, k.held, k.parts, k.images, k.links, k.tied, k.anchors, k.matrix = net, {}, {}, {}, {}, set(), {}, {}
        k.share, k.seeds = k.parts.__getitem__, lambda j, h: grown(k.links[j, h][0], form.nc)
        for i in first:
            k.put(i, functools.reduce(lambda y, c: y * (i + 1) + c, k.co[::-1]) % form.Q)
        k.truth, k.co = k.co[0], None
        for j in first:
            k.tied |= {k.link(j, h) for h in first if h != j}

    def put(k, i, f):
        val = np.transpose(limbs(k.f.rows(f[:k.f.nx]), k.f.size), (1, 0, 2))
        k.held[i], k.parts[i] = f, (k.f.ring.to(k.f.cut(f)), np.ascontiguousarray(val))
        k.images.pop(i, None)

    def link(k, j, h):
        k.links[j, h] = k.net.rng.bytes(64), k.parts[j][1]
        return k.links[j, h][0]

    def both(k, n, S): return [k.link(*x) for j in S if j != n for x in ((n, j), (j, n))]
    def digits(k, j, h): return np.frombuffer(flow(k.f.nc, "digits", k.links[j, h][0]), np.uint8).astype(np.int64) % (1 << DIGIT)
    def tags(k, j, h, part): return fast(k.f.w, k.links[j, h][1].shape[:2], H("tags", k.links[j, h][0]))
    def keys(k, j, h, part): return k.digits(j, h)[:, None, None] * k.links[j, h][1] - k.tags(j, h, part)
    def name_of(k, sid, t): return flow(64, "anchor name", k.name, sid, t)

    def rows_of(k, sid):
        if sid not in k.matrix:
            k.matrix[sid] = vectors(k.f, k.name, sid)
        return k.matrix[sid]

    def image(k, i, sid):
        if i not in k.images:
            k.images[i] = image(k.f, k.rows_of(sid), k.parts[i][0])
        return k.images[i]


@functools.cache
def grown(name, columns): return [[flow(16, name, c, x) for x in range(1 << DIGIT)] for c in range(columns)]


class Pinned:
    """Step 0 pins the links, and their names stand in strings and labels."""

    def pin_links(s):
        s.need(links=all((s.i, j) in s.disk.links and (j, s.i) in s.disk.links for j in s.o))
        s.pin = s.now()

    def now(s): return {j: sorted((s.disk.links[s.i, j][0], s.disk.links[j, s.i][0])) for j in s.o}
    def tag(s, frm, to, *m): return H("tag", s.disk.pair(frm, to), s.disk.name, frm, to, s.pin[to if frm == s.i else frm], m)
    def label(s, j, h, use): return H(s.disk.name, s.sid, j, h, use, s.pin[h if j == s.i else j])

    def turn(s, *at):
        super().turn(*at)
        s.need(pinned_links=s.pin == s.now())

    def hand_rows(s, vals):
        f, hand, s.fresh_rows = s.f, {}, {}
        for h in s.o:
            s.vals = vals(h) % f.Q
            rows = f.rows(s.vals)
            diff, more, tag, cov = s.commit(h, rows, [s.toward(h, 1, ("cover", 0))[0]], "rows")
            s.fresh_rows[h], hand[h] = (s.vals, rows, tag, cov), (diff, more, s.tag(s.i, h, 1, s.sid, diff, more))
            s.count("corrections", (diff, f.w), (more, f.w), 32)
        s.rnd = [s.fresh(64) for _ in range(2)]
        s.cms, s.at = [flow(128, "cm", s.sid, s.i, e, x) for e, x in enumerate(s.rnd)], 1
        return hand


class Maker(Pinned, Engine):
    """The anchor run: steps 0 to 5 of the base on tied links, with narrow noise and no cut."""
    task, n = "anchor", ROWS_A * 256

    @step("nonces")
    def upload(s, nonces):
        s.pin_links()
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce, tied_links=all(x in s.disk.tied for pair in s.pin.values() for x in pair))
        f = s.f
        s.sid = s.dg = flow(64, "sid", s.disk.name, s.S, s.task, nonces)
        s.a, s.lam, s.own = s.disk.rows_of(s.sid), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ph, s.pad, s.y = narrow(s.net.rng, s.n), s.zs(s.n, "upload", s.sid), chain(s.net.rng, f.r["y"], f.m)
        s.ct = (s.lam * image(f, s.a, s.own[0]) + s.ph + s.pad) % f.Q
        s.count("samples", (s.ct, f.w))
        return dict(ct=s.ct, hand=s.hand_rows(lambda h: s.y), cm=s.cms)

    @step("ct", "cm", "hand")
    def toss1(s, ct, cm, hand):
        s.turn(1)
        s.need(form=len(ct) == s.n and 0 <= min(ct) and max(ct) < s.f.Q, own_commitment=cm.get(s.i) == s.cms, differences_first=set(hand) == set(s.o),
               tag_on_differences=lambda: all(x[2] == s.tag(j, s.i, 1, s.sid, *x[:2]) for j, x in hand.items()))
        s.sum, s.cm, s.key = ct, cm, {j: s.keyed(j, *x[:2], "rows") for j, x in hand.items()}
        s.view(ct, cm)
        return s.opening(0, 2)

    @step("got")
    def project(s, got):
        s.turn(2)
        f, seed = s.f, s.total(0, got)
        s.gm, top = f.once(lambda: matrix(seed, f.m, s.n), "G", seed, s.n)
        s.need(K2=s.within("K2 in the anchor run", top, 1.2 * s.n * 128**2))
        s.z, s.at = s.y + small_dot(s.gm, s.ph), 3
        s.count("projections", (s.z + (1 << f.r["zbits"] - 1), f.r["zbits"]))
        return s.z

    @step("hand")
    def anchored(s, hand):
        s.turn(5)
        s.need(K4=s.verify(0, hand, s.chi.dot(s.zsum - s.z) - s.g.dot(s.sum - s.ct + s.pad), "early test"))
        name = s.disk.name_of(s.sid, s.sum)
        s.disk.anchors[s.i, name] = s.sid, s.sum
        return name


class Anchored(Pinned, Signer):
    """The anchored session in the late form. The first field of the task is the name of the anchor."""
    fitted = None  # a cheater may project the anchor on another vector than it committed

    @step("nonces")
    def upload(s, nonces):
        s.pin_links()
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce, anchor_held=(s.i, s.task[0]) in s.disk.anchors)
        f, r, g, n = s.f, s.f.r, s.net.rng, s.n
        s.asid, s.t = s.disk.anchors[s.i, s.task[0]]
        s.sid = s.dg = flow(64, "sid", s.disk.name, s.S, s.task, nonces)
        s.a, s.lam, s.own = f.vectors(s.disk.name, s.sid, n), f.weight(s.S, s.i), s.disk.share(s.i)
        s.ax = s.lam * image(f, s.a, s.own[0]) % f.Q
        nz, s.pad = chain(g, r["nz"], n), s.zs(n, "upload", s.sid)
        sa = (s.ax + nz + s.pad) % f.Q
        s.ct = (sa >> f.t << f.t) + (1 << f.t - 1)
        s.res, s.y = sa - s.ct, chain(g, r["y"], f.m)
        s.ph = nz - s.res
        s.sh, s.Y, s.groups = f.ring.slots(s.ph), near(chain(g, r["Y"], 5 * s.G), 0), set(range(s.G))
        hand = s.hand_rows(lambda h: np.concatenate([s.y, s.Y + s.toward(h, 5 * s.G, "zeta"), s.toward(h, 5 * s.G, "zeta'")]))
        s.count("samples", (sa >> f.t, f.w - f.t))
        return dict(ct=sa >> f.t, cm=s.cms, hand=hand, more=s.listed())

    @step("got")
    def project(s, got):
        s.turn(2)
        f, seed = s.f, s.total(0, got)
        s.tossed(got)
        (s.gm, top), (s.ga, more) = f.once(lambda: (matrix(seed, f.m, s.n), matrix(H(seed, "anchor"), f.m, len(s.t))), "G", seed, s.n)
        s.need(K2=s.within("K2", top, 1.2 * f.r["slots"] * 128**2), K2_on_the_anchor=s.within("K2'", more, 1.2 * len(s.t) * 128**2))
        own = s.disk.image(s.i, s.asid) if s.fitted is None else s.fitted
        s.z, s.at = (s.y + small_dot(s.gm, s.ph) - small_dot(s.ga, s.lam * own % f.Q, 9)) % f.Q, 3
        out = (s.z + s.zs(f.m, "project", s.dg)) % f.Q
        s.count("projections", (out, f.w))
        return out

    @step("z")
    def toss2(s, z):
        s.turn(3)
        f = s.f
        s.need(form=len(z) == f.m and 0 <= min(z) and max(z) < f.Q)
        shown = cen(z + f.once(lambda: small_dot(s.ga, s.t, 9), "Gt", s.dg) + small_dot(s.gm, s.res), f.Q)
        s.need(K3_anchored=s.within("K3'", 8 * sum(shown**2), (8 * len(s.S) - 7) * f.r["b1"]))
        s.zsum = z
        s.view(z)
        return s.opening(1, 4)

    @step("got")
    def early(s, got):
        s.turn(4)
        f, seed = s.f, s.total(1, got)
        s.chi = f.res(f.m, seed)

        def make():
            g, back = across(f, s.gm, s.chi), lambda u, a: f.adjoint(flip(f.cut(u)).reshape(-1), a)
            w = -back(g, s.a) - back(across(f, s.ga, s.chi), s.disk.rows_of(s.asid))
            return g, [f.weights([w])], s.fresh_weights(np.append(s.chi, obj([0] * (len(s.vals) - f.m))))
        s.g, W, wf = f.once(make, "early", s.dg)
        s.at = 5
        return s.test(0, W, wf, "early test")


class Unanchored(Anchored):
    """The same session with the early test of the base, which reads no anchor."""
    project, toss2, early = Signer.project, Signer.toss2, Signer.early


class Member(Engine):
    """Steps J0 to J2, at a holder or at the joiner."""

    @step("name", "anchor", "S", "n")
    def begin(s, name, anchor, S, n):
        s.need(join_size=T <= len(S) == len(set(S)) <= 32 and set(S) <= set(range(N)), joiner=n in range(N) and n not in S and s.i in S + [n])
        s.need(own_record=name == s.disk.name and (s.i, anchor) in s.disk.anchors if s.i in S else True, no_store_stands=s.i in S or s.i not in s.disk.held)
        s.S, s.o, s.task, s.nonce, s.at, s.sent = S, [j for j in S if j != s.i], ("join", name, anchor, S, n), s.fresh(64), 0, Counter(nonces=64)
        return s.nonce

    def named(s, nonces):
        s.turn(0)
        s.need(own_nonce=nonces.get(s.i) == s.nonce and set(nonces) == set(s.S) | {s.task[4]})
        s.sid = flow(64, "sid", s.task, nonces)

    def covers(s, froms, count): return join(sum(stream(s.f.w, count, s.disk.pair(j, s.task[4]), "join cover", s.sid, j, s.task[4]) for j in froms))

    @step("nonces")
    def give(s, nonces):
        s.named(nonces)
        n, f, (a, b) = s.task[4], s.disk.held[s.i], lag([j + 1 for j in s.S], s.task[4] + 1)[s.S.index(s.i)]
        out = (a * pow(b, -1, s.f.Q) % s.f.Q * f + s.zs(len(f), "join pad", s.sid) + s.covers([s.i], len(f))) % s.f.Q
        s.count("share", (out, s.f.w), 32)
        return out, s.tag(s.i, n, "join", s.sid)

    @step("nonces", "total", "tags", "sid", "t")
    def take(s, nonces, total, tags, sid, t):
        s.named(nonces)
        s.need(join_tags=all(tags.get(j) == s.tag(j, s.i, "join", s.sid) for j in s.S), form=len(total) == s.f.nx + len(s.f.pairs) * s.f.deg and 0 <= min(total) and max(total) < s.f.Q,
               anchor_fits=s.disk.name_of(sid, t) == s.task[2], no_store_stands=s.i not in s.disk.held)
        s.disk.put(s.i, (total - s.covers(s.S, len(total))) % s.f.Q)
        s.disk.anchors[s.i, s.task[2]] = sid, t
        return True


class Session(Run):
    cancel = None

    def __init__(x, world, S, task, kind=Anchored):
        super().__init__(world, S, task)
        x.p, x.anchored = {i: kind(x.net, i, x.disk) for i in S}, kind is Anchored
        for p in x.p.values():
            p.setup(x.grp, task)

    def lie(x, name, v): return super().lie(name, v) % x.f.Q if name == "z" and x.anchored else super().lie(name, v)

    def each(x, name, who=None, **m):
        got = super().each(name, who, **m)
        if got and name == "multiply" and x.cancel:
            x.spoilt = decode(x.f, list(got.values()))[0]
            got[x.S[0]] = got[x.S[0]] - x.cancel(x.p[x.S[0]])
        return got


def anchor_run(w, S, lies=None, judge=None):
    x = Run.__new__(Run)
    x.net, x.disk, x.f, x.S, x.lies, x.p, x.judge = w[0], w[1], w[1].f, S, lies or {}, {i: Maker(w[0], i, w[1]) for i in S}, judge
    x.f.memo.clear()
    for p in x.p.values():
        p.only = judge
    up = x.each("upload", nonces=x.each("start", S=S, task="anchor"))
    got = up and x.each("toss1", ct=x.lie("ct", sum(m["ct"] for m in up.values())) % x.f.Q, cm={j: m["cm"] for j, m in up.items()}, hand=x.handed({j: m["hand"] for j, m in up.items()}))
    got = got and x.each("project", got=x.echo(got))
    got = got and x.each("toss2", z=x.lies.get("z", lambda z, p: z)(sum(got.values()), x.p[S[0]]))
    got = got and x.each("early", got=x.echo(got))
    return got and x.each("anchored", judge, hand=x.handed(got)), x


def joined(w, S, n, anchor):
    """The holders answer. It gives a function that hands a sum, changed or not, to a copy of the joiner."""
    p = {i: Member(w[0], i, w[1]) for i in S + [n]}
    nonces = {i: x.begin(name=w[1].name, anchor=anchor, S=S, n=n) for i, x in p.items()}
    got = {i: p[i].give(nonces=nonces) for i in S}
    total, tags, (sid, t) = sum(m[0] for m in got.values()) % w[1].f.Q, {i: m[1] for i, m in got.items()}, w[1].anchors[S[0], anchor]

    def hand(lie=lambda v: v, drop=None):
        w[1].held.pop(n, None)
        return copy.copy(p[n]).take(nonces=nonces, total=lie(total), tags={i: v for i, v in tags.items() if i != drop}, sid=sid, t=t)
    return hand, p[S[0]].sent


def at_zero(disk, S): return sum(disk.f.weight(S, i) * disk.held[i] for i in S) % disk.f.Q


def main():
    net = Net(9)
    net.nodes, net.theta, net.room = {}, {}, {}
    first = list(range(T))
    w = net, Stores(Form("late 256"), net, first), Group(net.rng)
    disk, f = w[1], w[1].f
    say = lambda good, text: (print("ok  " if good else "FAIL", text, flush=True), bool(good))[1]
    got, x = anchor_run(w, first)
    anchor = got[0]
    noise = cen(disk.anchors[0, anchor][1] - image(f, disk.rows_of(x.p[0].sid), f.ring.to(f.cut(disk.truth[:f.nx]))), f.Q)
    ok = say(len(set(got.values())) == 1 and max(abs(noise)) < 200, "the anchor run among 17 ends with one anchor; its noise has deviation %.1f; a party sent %s bytes" % (noise.astype(float).std(), dict(x.p[0].sent)))
    judge, room, far, near_ = [0, 1, 2], dict(net.room), f.r["X0"] * 9 // 8, f.r["X0"] // 4

    def both_ways(text, play, rules):
        good = control(w, text, play, rules[:1])
        net.drop, stream_ = set(rules), net.rng.bit_generator.state
        went = play()
        net.drop, net.rng.bit_generator.state = set(), stream_      # the second run takes nothing from the draws of later sessions
        return say(went, "the same goes through with these tests dropped: " + ", ".join(rules)) and good

    def follow(z, p):
        z = z + obj(p.gm[:, 5]) * near_
        assert max(abs(z)) < T << f.r["zbits"] - 1
        return z
    ok &= both_ways("an anchor that is off by more than X_0", lambda: anchor_run(w, first, {"ct": bump(5, far)}, judge)[0], ["K4"])
    ok &= both_ways("an anchor that is off by a quarter of X_0, with its true projection, which fits the bits of z", lambda: anchor_run(w, first, {"ct": bump(5, near_), "z": follow}, judge)[0], ["K3"])
    net.room = room
    disk.matrix = {x.p[0].sid: disk.rows_of(x.p[0].sid)}
    holders = first
    for n in (17, 21, 24):
        S = holders[-T:]
        hand, sent = joined(w, S, n, anchor)
        ok &= say(hand() and all(at_zero(disk, S[1:] + [n]) == disk.truth % f.Q), "party %d joins from %d to %d, and its point fits key and square; a holder sent %s bytes" % (n, S[0], S[-1], dict(sent)))
        holders = holders + [n]
        disk.both(n, holders)
    ok &= control(w, "a join with one tag missing", lambda: hand(drop=S[4]), ["join tags"])
    hand()
    disk.both(24, holders)
    ok &= control(w, "an anchor run on a link that is not tied", lambda: anchor_run(w, holders[-T:])[0], ["tied links"])

    tally, last = Counter(), None
    whole.Run = lambda w_, S, task: Session(w_, sorted(holders[T:] + net.rng.choice(T, T - 3, replace=False).tolist()), task)
    while tally["sessions"] < 3 or last is None and tally["sessions"] < 6:
        y = honest(w, (anchor, 19, 2, 2), tally)
        last = y if y.called is not None else last
    print("anchored sessions of sets of 17 with three joined parties:", ", ".join("%s %d" % v for v in tally.items()))
    print("largest share of each bound that an honest party met:", ", ".join("%s %.3g" % v for v in net.room.items()))
    ok &= say(tally["signed"] == tally["verified"] >= 1 and tally["coins"] == tally["true coins"] > 0 and not any(k.startswith("refused") for k in tally)
              and tally["false slots"] == tally["forged"] == tally["signed with one response left out"] == 0, "all coins are true, and the stock verifier accepts each signature")
    p = last.p[last.S[0]]
    model = {a: b for a, b, _ in fields(T, p.n, len(p.opened), 0, f.name, 10 * p.G)}
    ok &= say(p.sent["projections"] == 792 == model["projections"] + 354 and all(p.sent[k] == model[k] for k in ("samples", "corrections", "tosses", "early test", "products")),
              "bytes sent: projections %d in place of %d, and the other fields as in the base" % (p.sent["projections"], model["projections"]))
    judge = last.S[:3]
    ok &= both_ways("a shifted sum of samples", lambda: shifted_sum(last, judge, False), ["K4"])
    ok &= both_ways("the same with its true projection modulo Q", lambda: shifted_sum(last, judge, True), ["K3 anchored"])

    S, task = holders[-T:], (anchor, 4, 1, 1)

    def small_run(change=None, judged=True, kind=Anchored, then=None):
        y = Session(w, S, task, kind)
        change and change(y)
        y = y.upload() and (y.branch({}, S[:3]) if judged else y)
        got = y and y.multiply(b"control" if then else None)
        return got and (then(y) if then else judged or (y.false == 0 or not y.cancel) and y.program())

    def phase(y):
        """The judge's reading: the length of the sum of samples less its image of the key, over X_0."""
        h = y.p[S[0]]
        return sqrt(sum(cen(h.sum - image(f, h.a, f.ring.to(f.cut(disk.truth[:f.nx]))), f.Q) ** 2)) / f.r["X0"]

    def offset(fit, kind=Anchored, then=None):
        cheat, true = S[5], disk.held[S[5]]
        kept = disk.image(cheat, p.asid)
        disk.put(cheat, bump(3, 1, f.Q)(true))
        disk.both(cheat, holders)

        def change(y): y.p[cheat].corrupt, y.p[cheat].fitted = True, kept if fit else None
        out = small_run(change, True, kind, then)
        disk.put(cheat, true)
        disk.both(cheat, holders)
        return out

    def called(mend):
        """The coordinator returns the opened squares, or all slots, with its error taken off. A party that does not judge moves its score on attempt 1 into the window, and it is called."""
        def then(y):
            y = y.branch({"hidden": lambda v: np.where(np.isin(np.arange(len(v)), y.p[S[0]].opened) | mend, v, y.spoilt)}, S[:3])
            if not y.program():
                return None
            move_score(y, 1, y.p[S[0]].known[1][MASKS])
            return y.call(1, 0) or any(y.p[h].marks for h in S[:3])
        return then

    def false_point(at, cancel=False, then=None):
        hand(bump(at, 1, f.Q))
        disk.both(24, holders)

        def undo(lead):
            term = f.weight(S, 24) * f.ring.back(f.squares(disk.name, lead.sid, lead.n)[:, :, 0], f.Q).reshape(-1) * pow(P, -1, f.Q) % f.Q
            return ((term << bt(T) + 1) + f.Q) // (2 * f.Q)

        def change(y): y.cancel = undo if cancel else None
        return small_run(change, at < f.nx, Anchored, then)

    ok &= say(small_run() and small_run(judged=False), "a small session on new links passes the early test and its program")
    ok &= control(w, "an offset of 1 in a share on new links", lambda: offset(False), ["K3 anchored"])
    long, short = offset(False, Unanchored, phase), small_run(None, True, Unanchored, phase)
    ok &= say(long and long > 1 > short, "with no anchor in the early test the same passes K3 and K4, and product shares leave on a phase of 2^%.0f times X_0, against 2^%.0f with no offset" % (log(long or 1, 2), log(short, 2)))
    ok &= both_ways("the offset, with the projection of the true share", lambda: offset(True), ["K4"])
    ok &= both_ways("a false point of the key in a join", lambda: false_point(3), ["K3 anchored"])
    ok &= control(w, "a false point of the square in a join", lambda: false_point(f.nx), ["C7"])
    ok &= say(false_point(f.nx, True), "the veto: the coordinator that made this error takes it off the products, and all slots are true")
    ok &= control(w, "a call after this, on a moved score, marks nobody", lambda: false_point(f.nx, True, called(True)), ["proofs"])
    ok &= control(w, "the same with the error taken off the opened squares only", lambda: false_point(f.nx, True, called(False)), ["K9 class"])
    print("all checks and controls hold" if ok else "FAILED")
    return ok


if __name__ == "__main__":
    sys.exit(0 if main() else 1)
