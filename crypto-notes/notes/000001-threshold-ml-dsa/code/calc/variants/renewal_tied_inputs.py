#!/usr/bin/env python3
"""A model on messages of the tied renewal (proofs/glaze-renewal.md), at 3 of 5 and 4 of 6, on the places of _renewal.py.
Run: python3 renewal_tied_inputs.py   (from code/calc/variants; needs numpy; under a minute)

The steps are those of section 10 and Table T, on messages that are copied between parties. Hashes, the KEM, signatures, slot 0 and signing are ideal, and values are linear forms.
The key has two values, its image is their sum, and the measure is the variance that their difference keeps. So one exact equation gives the key here. renewal_tied_faults.py counts the passes at full size.
The projection has one row with centred entries in steps of 2^-8, and the probe compares the matrix only. There is no version, modulus, ledger of looks, guard, length or failed draw.
A value is short if it holds no uniform variable and its constant lies under the bar. Places 0 and 1 cheat on both sides unless a play says otherwise, and three old places deal.
The KEM key stands for the lasting seed. A key is lost if no T honest places hold true shares under a name that they can load. The plays on limits work under all rules.
"""
import sys

import renewal_inputs as base
from _inputs_kit import controls
from _renewal import *

SCREEN, BAR, LONG, LOOK, failed, small = 4000, 1000, 10 ** 9, 8 / 12000, [], []  # LOOK bounds the precision of one look beside three honest screens
MINE = {"own image", "degree of images", "image at zero", "own z", "degree of z", "size", "coin after the points", "coins open", "own cm", "tags on the pass", "dv in the pass", "coins in the matrix",
        "a fresh screen", "cm in the streams", "width from the code", "covers on screens", "degree of screens", "lists in the record", "an approval is spent",
        "probe", "weights tested", "seed in a run", "count in a run", "count on disk", "cap on passes", "passes on disk", "one pass at a time",
        "each round once", "erase runs", "a run ends with its last round"}
image = lambda f: np.array([f[0] + f[1]], object)
first = lambda points, t: {x: points[x] for x in list(points)[:t]}


def check(what, ok):
    print("ok  " if ok else "FAIL", what, flush=True)
    ok or failed.append(what)


def gone(left):
    """Each variance under 0.9 counts, where the budget leaves 1. A last check asks that it is then zero."""
    left < 0.9 and small.append(left)
    return left < 0.9


class Only(set):
    def add(s, x): x in MINE and super().add(x)


class Tie(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.met, n.looks, n.words, n.bytes = Only(), set(), 0, "fresh"

    def left(n):
        key, n.key = n.key, [n.key[0] - n.key[1]]
        out, n.key = super().left() / 2, key
        return out

    def matrix(n, pid, coins, build=0, probe=False):
        x = flow(4, "project", build, pid, coins if probe or n.has("coins in the matrix") else 0)
        return tuple(Fr(int.from_bytes(y, "big") % 1024 - 512, 256) for y in (x[:2], x[2:]))

    def probe(n, dv, cms, build): return repr(n.matrix(dv if n.has("dv in the pass") else 0, cms, build, True)) if n.has("probe") else 0
    def short(n, f): return all(v in n.normal or v == 0 for v in f.c) and all(abs(ratio(c)) < BAR for c in f.c.values())


class Tied(Place):
    build, bent, count, passes = 0, 1, 0, 0

    def forget(s):
        super().forget()
        s.aside = []  # passes beside the one in hand, each with its round; an honest place has none under the rule

    def only(s, f, *a, **msg):
        """An act that ends the pass in hand and no other."""
        aside = s.aside
        try:
            return f(*a, **msg)
        finally:
            s.aside = aside

    def end(s): s.only(super().end)
    def last(s, r): return s.only(super().last, r)
    def reveal(s): super().reveal(), s.net.show(s.aside)
    def anew(s): s.keeps("one pass at a time") and super().anew()
    def hold(s): s.run is None or s.keeps("one pass at a time") or s.aside.append((s.run, s.round))

    def turn(s, r):
        if r in (5, 6) and s.run is not None and s.round >= r:
            s.need(each_round_once=False)
            s.round = r - 1
        super().turn(r)

    @ends
    @step("cm")
    def resume(s, cm):
        """The coordinator names the pass that it goes on with."""
        if s.run is None or s.run["cm"] != cm:
            at = [x for x in s.aside if x[0]["cm"] == cm]
            if not at:
                raise Refused("one pass at a time")
            s.aside = [x for x in s.aside if x[0]["cm"] != cm]
            s.hold()
            s.run, s.round = at[0]
        return True

    def restart(s):
        s.machine.start()
        s.count, s.passes = s.count * s.keeps("count on disk"), s.passes * s.keeps("passes on disk")

    def draw(s):
        """The run of a pass, from the lasting seed, the count and 64 bytes that may be equal or known."""
        n, s.count = s.net, s.count + 1
        if s.corrupt:
            return s.fresh()
        x = H("equal", s.name) if n.bytes == "equal" else s.fresh()
        n.bytes == "known" and n.tell(x)
        count = s.count if s.keeps("count in a run") else 0
        return n.F(s.dk, "run", s.did, s.i, count, x) if s.keeps("seed in a run") else n.F(x, "run", s.did, s.i, count)

    @step("D")
    def begin(s, D):
        s.need(cap_on_passes=s.passes < s.desc.get("cap", 4))
        s.passes += 1
        xs, t = [i + 1 for i in D], CODE[s.source["class"]][0]
        s.need(weights_tested=all(sum(s.bent * basis(xs, a, 0) * a ** k for a in xs) == (k == 0) for k in range(t)))
        return True

    def veil(s, b, kind, i, j, cm): return s.net.stream(s.pair(b, i + j - s.i), 1, kind, b["salt"], i, j, cm if s.net.has("cm in the streams") else 0)
    def near(s, i, j): return 0 < (j - i) % s.N < s.T - (not s.net.has("degree of screens"))

    def screens(s, value):
        b, cm = s.births[s.run["sid"]], s.run["cm"]
        f = {0: value, **{j + 1: s.veil(b, "point", s.i, j, cm) for j in s.others() if s.near(s.i, j)}}
        s.run["own"] = through(f, s.i + 1)
        return {j: None if j + 1 in f else through(f, j + 1) + (s.veil(b, "cover", s.i, j, cm) if s.net.has("covers on screens") else 0) for j in s.others()}

    def open(s, **msg):
        n = s.net
        s.hold()
        if not s.only(s.four, **msg) or not s.begin(D=[x["i"] for x in msg["parcels"]]):
            s.round = -1
            return s.end()
        draw = s.draw()
        s.run["share"] = s.run["share"] * s.bent
        s.run["draw"], s.run["coin"] = draw, n.F(draw, "coin")
        s.run["cm"] = H("later", s.did, s.i, s.run["coin"])
        wide = SCREEN if s.keeps("width from the code") else s.desc.get("screen", SCREEN)
        chi = n.gauss(draw if s.keeps("a fresh screen") or s.corrupt else s.births[s.run["sid"]]["own"], wide, "screen")[:1]
        out = dict(cm=s.run["cm"], to=s.screens(chi))
        s.keeps("coin after the points") or out.update(coin=s.run["coin"])
        return n.show(out)

    def tag(s, i, j): return s.net.F(s.pair(s.births[s.run["sid"]], i + j - s.i), "pass", s.run["pid"], i, j)

    @ends
    @step("all", "points")
    def five(s, all, points):
        n, r = s.net, s.run
        s.turn(5)
        if len(all) != s.N or sorted(points) != s.others() or any((points[i] is None) != s.near(i, s.i) for i in points):
            raise Refused("form")
        s.need(own_cm=all[s.i] == r["cm"])
        b = s.births[r["sid"]]
        got = [s.veil(b, "point", i, s.i, all[i]) if e is None else e - (s.veil(b, "cover", i, s.i, all[i]) if n.has("covers on screens") else 0) for i, e in points.items()]
        r.update(cms=all, X=sum(got, r["own"]), pid=H("pass", s.did, r["sid"], r["dv"] if n.has("dv in the pass") else 0, all, n.probe(r["dv"], all, s.build)))
        s.round = 5
        s.corrupt and n.show(got)
        return n.show(dict(coin=r["coin"], to={j: s.tag(s.i, j) for j in s.others()}))

    @ends
    @step("coins", "tags")
    def six(s, coins, tags):
        n, r = s.net, s.run
        s.turn(6)
        s.need(tags_on_the_pass=all(tags.get(j) == s.tag(j, s.i) for j in s.others()), coins_open=all(H("later", s.did, j, c) == x for j, (c, x) in enumerate(zip(coins, r["cms"], strict=True))))
        p = n.matrix(r["pid"], coins, s.build)
        r["sent"], s.round = (image(r["share"]), r["share"][:1] * mod(p[0]) + r["share"][1:] * mod(p[1]) + r["X"]), 6
        s.corrupt or n.looks.add(r["pid"])
        return n.show(dict(y=r["sent"][0], z=r["sent"][1]))

    @ends
    @step("ys", "zs")
    def seven(s, ys, zs):
        n, r = s.net, s.last(7)
        if len(ys) != s.N or len(zs) != s.N:
            raise Refused("form")
        y, z = ({j + 1: v for j, v in enumerate(x)} for x in (ys, zs))
        flat = lambda w: not any(not same(through(first(w, s.T), x), v) for x, v in w.items())
        s.need(own_image=same(ys[s.i], r["sent"][0]), own_z=same(zs[s.i], r["sent"][1]), degree_of_images=lambda: flat(y), image_at_zero=lambda: same(through(first(y, s.T), 0), image(n.key)),
               degree_of_z=lambda: flat(z), size=lambda: n.short(through(first(z, s.T), 0)[0]))
        return s.store(r, H("lst", r["dv"], r["pid"], (ys, zs) if n.has("lists in the record") else 0))


base.Place = Tied


class Group(base.Group):
    def dealt(g, own): super().dealt(own), g.n.show(image(g.n.key))

    def take(g, sid, parcels, ask=True, keep=True, each={}, early=None, cms=None, coins=None, lists=None, past=None, back=None, halt=None, moved=None):
        """One pass. early lets cheaters change their screens after round 4, and cms, coins and lists give what a place is shown.
        past replays the honest commitments, strings and coins of an earlier pass. back calls round 5 on the replies of an earlier round 4, with no word and no start, and halt names the round after which the pass stops.
        moved changes the strings for a place in round 5, on the replies of the places before it."""
        n, P, kid = g.n, g.P, g.old.kid
        if ask and not back:
            n.words += 1
            [p.admit(sid, kid, p.corrupt) for p in P]
        start = lambda p: p.open(sid=sid, kid=kid, agree={j: g.agree[sid][j][p.i] for j in p.others()}, parcels=[x[p.i] for x in each.get(p.i, parcels)])
        four = [p.resume(cm=back[p.i]["cm"]) and back[p.i] if back else start(p) for p in P]
        if not all(four):
            return None
        early and early(four)
        four = g.four = [past[0][p.i] if past and not p.corrupt else x for p, x in zip(P, four)]
        if halt == 4:
            return None
        listed = lambda p: cms(p, [x["cm"] for x in four]) if cms and not p.corrupt else [x["cm"] for x in four]
        five = []
        for p in P:
            points = {i: g.toward(four, i, p, listed(p)) for i in p.others()}
            five.append(p.five(all=listed(p), points=moved(p, points, five) if moved else points))
        if not all(five) or halt == 5:
            return None
        five = g.five = [dict(x, coin=past[1][p.i]["coin"]) if past and not p.corrupt else x for p, x in zip(P, five)]
        # pid hashes public values only, so cheaters tag the pid of each place
        tags = lambda p: {j: P[j].net.F(P[j].pair(P[j].births[sid], p.i), "pass", p.run["pid"], j, p.i) if P[j].corrupt else five[j]["to"][p.i] for j in p.others()}
        six = [p.six(coins=coins(p, [x["coin"] for x in five]) if coins and not p.corrupt else [x["coin"] for x in five], tags=tags(p)) for p in P]
        if not all(six) or halt == 6:
            return None
        ys, zs = ([x[a] for x in six] for a in "yz")
        seven = {p.i: p.seven(**dict(zip(("ys", "zs"), lists(p, ys, zs) if lists else (ys, zs)))) for p in P}
        kids = {j: H("id", x["record"]) for j, x in seven.items() if x and not P[j].corrupt}
        for j, k in kids.items():
            g.cert(k)[j], g.kid, g.gives = seven[j]["sig"], k, [dict(i=x[0]["i"], kid=kid, digest=x[0]["digest"], sig=x[0]["sig"]) for x in parcels]
        for k in set(kids.values()):
            g.forge(k)
            [P[c].loaded.add(k) for c in g.bad if k in P[c].strings]
        return len(kids) == len(g.honest()) and all([g.finish(j, k, keep) for j, k in kids.items()])

    def toward(g, four, i, p, listed):
        """A cheater forms its string anew if the place is shown another cm for it, so that its point stays."""
        e, q = four[i]["to"][p.i], g.P[i]
        if not q.corrupt or e is None or listed[i] == four[i]["cm"] or not g.n.has("covers on screens"):
            return e
        b = q.births[q.run["sid"]]
        return e - q.veil(b, "cover", i, p.i, four[i]["cm"]) + q.veil(b, "cover", i, p.i, listed[i])


def pair(n, cls="35w2", **over):
    A = Group(n)
    B = Group(n, cls, A, **over)
    return A, B, B.birth()


def fitted(B, what, at):
    """Cheaters list values so that the first T points give the value at zero."""
    def lists(p, ys, zs):
        w = dict(y=list(ys), z=list(zs))
        f = {0: at(B.n), B.T: w[what][B.T - 1]}
        w[what][:2] = through(f, 1), through(f, 2)
        return w["y"], w["z"]
    return lists


def lie(add, lists=None, **how):
    def run(n):
        A, B, sid = pair(n)
        ps = B.parcels(D=(0, 1, 2))
        B.take(sid, [B.lie(0, add=const(*add))] + ps[1:], lists=lists and lists(B), **{a: f(B) for a, f in how.items()})
        return base.lost(n, A, B)
    return run


t_of, nought, SHORT, KERNEL = (lambda n: image(n.key)), (lambda n: const(0)), (1, 0), (LONG, -LONG)
level = lambda what, at: lambda B: lambda p, ys, zs: ([at(B.n)] * len(ys), zs) if what == "y" else (ys, [at(B.n)] * len(zs))
around = lambda B: lambda p, ys, zs: (ys, [through({0: const(0), p.i + 1: zs[p.i]}, j + 1) for j in range(len(zs))])


def cancel(B):
    """Place 0 moves its screen by the projection of the lie, whose weight is 3, if it can form the matrix after round 4."""
    def early(four):
        n, c = B.n, B.P[0]
        coins, cms = [x.get("coin") or (p.run["coin"] if p.run["coin"] in n.close() else b"") for x, p in zip(four, B.P)], [x["cm"] for x in four]
        p = n.matrix(H("pass", c.did, c.run["sid"], c.run["dv"], cms, n.probe(c.run["dv"], cms, 0)), coins)
        four[0]["to"] = n.show(c.screens(const(0) - const(1) * mod(3 * (p[0] - p[1]) * LONG)))
    return early


def shows(passes=1, over={}, **how):
    def run(n):
        A, B, sid = pair(n, **over)
        for _ in range(passes):
            B.take(sid, B.parcels(D=(0, 1, 2)), keep=False, **{a: f(B) for a, f in how.items()})
        return gone(n.release())
    return run


other = lambda B: lambda p, coins: [H("another", p.i)] + coins[1:]


def split(B):
    B.alt = {j: B.n.rng.bytes(32) for j in range(len(B.P))}
    return lambda p, cms: [cms[0], H("later", B.did, 1, B.alt[p.i])] + cms[2:]


def unasked(n):
    A, B, sid = pair(n)
    B.take(sid, B.parcels(D=(0, 1, 2)), keep=False), B.take(sid, B.parcels(D=(0, 1, 2)), keep=False, ask=False)
    return len(n.looks) > n.words


def faulty(**fault):
    """One honest place runs a build with another matrix or other weights."""
    def run(n):
        A, B, sid = pair(n)
        [setattr(B.P[3], a, x) for a, x in fault.items()]
        B.take(sid, B.parcels(D=(0, 1, 2)), keep=False)
        return gone(n.release())
    return run


def source(kind, play):
    def run(n):
        n.bytes = kind
        return play(n)
    return run


def again(passes, restart, worked):
    def run(n):
        A, B, sid = pair(n, cap=2)
        for _ in range(passes):
            B.take(sid, B.parcels(D=(0, 1, 2)), keep=False)
            restart and [p.restart() for p in B.honest()]
        return worked(n)
    return run


def replay(n, words=24):
    """The coordinator lists the commitments, strings and coins of the first pass at all honest places."""
    A, B, sid = pair(n, cap=words)
    start = n.release()
    B.take(sid, B.parcels(D=(0, 1, 2)), keep=False)
    past = B.four, B.five
    for _ in range(words - 1):
        B.take(sid, B.parcels(D=(0, 1, 2)), keep=False, past=past)
    return 1 / n.left() - 1 / start > LOOK * n.words


def held(n, first):
    """Two passes stop after round 4, on two words. The coordinator then calls both to their end. first says for each place which of its two passes goes into the first list."""
    A, B, sid = pair(n)
    ps, start = B.parcels(D=(0, 1, 2)), n.release()
    fours = [B.take(sid, ps, halt=4) or B.four for _ in range(2)]
    ended = [B.take(sid, ps, keep=False, back=[fours[x ^ a][j] for j, x in enumerate(first)]) for a in (0, 1)]
    looked = len(n.looks) > n.words or 1 / n.left() - 1 / start > LOOK * n.words
    B.kid and [B.finish(p.i, B.kid) for p in B.honest()]
    return all(ended), looked or gone(n.release()) or base.lost(n, A, B)


HELD = (0, 0, 0, 0, 0), (1, 1, 1, 1, 1), (0, 1, 0, 1, 0)


def rerun(n):
    """A pass stops after round 6. Rounds 5 and 6 are called again on the same screens, under another commitment and coin of a cheater."""
    A, B, sid = pair(n)
    ps, alt = B.parcels(D=(0, 1, 2)), n.rng.bytes(32)
    B.take(sid, ps, halt=6)
    B.take(sid, ps, back=B.four, halt=6, cms=lambda p, c: [c[0], H("later", B.did, 1, alt)] + c[2:], coins=lambda p, c: [c[0], alt] + c[2:])
    return gone(n.release())


def refit(n):
    """A pass on a false parcel stops after round 5, when the coins are open. Round 5 is called again on a screen that is fitted to the matrix."""
    A, B, sid = pair(n)
    ps = [B.lie(0, add=const(*KERNEL))] + B.parcels(D=(1, 2))
    B.take(sid, ps, halt=5)
    B.take(sid, ps, back=B.four, early=cancel(B))
    return base.lost(n, A, B)


def halted(n):
    """A target of lower order stops after round 4. Its machines take a higher trigger and are read later."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    low = Group(n, "35w3", A)
    low.take(low.birth(), low.parcels(D=(0, 1, 2)), halt=4)
    B = Group(n, "35w3", A, order=2)
    return B.take(B.birth(), B.parcels(D=(0, 1, 2))) and B.tell(A, low) and ([m.read() for m in low.M], gone(n.left()))[1]


def late(n):
    """Two honest places never come to Kept. They are read after the next renewal."""
    A = Group(n, "35w3", plan=(3, 3, 3))
    B = Group(n, "35w3", A)
    B.take(B.birth(), B.parcels(D=(0, 1, 2)), keep=(2,))
    C = Group(n, "35w3", B)
    return C.take(C.birth(), C.parcels(D=(0, 1, 2))) and C.tell(B) and ([m.read() for m in B.M], gone(n.left()))[1]


def seen(n):
    """Two places are read after their pass, and no other new place cheats."""
    A, B, sid = pair(n, bad=())
    B.take(sid, B.parcels(D=(0, 1, 2)), keep=False), B.read((2, 3))
    return gone(n.release())


def apart(n):
    """Among the new places only 0 cheats. Places 1 and 2 take the first three dealers, and places 3 and 4 each take another set."""
    A, B, sid = pair(n, bad=(0,))
    ps = B.parcels()
    B.take(sid, ps[:3], each={3: ps[1:4], 4: ps[2:]})
    return gone(n.release()) or base.lost(n, A, B)


def spends(n):
    """Nobody cheats. The coordinator changes one listed value in round 7 of each approved pass. Each pass opens a look, none ends, and the cap is used up."""
    A = Group(n, bad=())
    B = Group(n, old=A, bad=(), cap=2)
    sid = B.birth()
    ended = [B.take(sid, B.parcels(D=(0, 1, 2)), lists=lambda p, ys, zs: (ys, [zs[0] + const(1)] + zs[1:])) for _ in range(2)]
    return not any(ended) and len(n.looks) == 2 and not B.take(sid, B.parcels(D=(0, 1, 2))) and len(n.looks) == 2


def once(read):
    """Old place 0, whose weight is 3, adds a vector of the kernel to its point for new place 4, and no new place cheats. Place 4 is read after round 4, which shows its coin.
    The coordinator calls round 5 there last, and moves the string of place 1 by the projection of the lie. All sign, load and keep, and place 4 holds a false share."""
    def run(n):
        A, B, sid = pair(n, bad=())

        def moved(p, points, five):
            if p.i != 4:
                return points
            cms, dv = [x["cm"] for x in B.four], H("deal", B.did, sid, A.kid, [0, 1, 2], [x[0]["digest"] for x in ps])
            m = n.matrix(H("pass", B.did, sid, dv, cms, n.probe(dv, cms, 0)), [x["coin"] for x in five] + [p.run["coin"] if p.run["coin"] in n.close() else b""])
            return {**points, 1: points[1] - const(1) * mod(3 * (m[0] - m[1]) * LONG)}
        ps = [B.lie(0, bend={4: const(*KERNEL)})] + B.parcels(D=(1, 2))
        if not (B.take(sid, ps, early=lambda four: read and B.M[4].read(), moved=moved) and B.tell(A, B)):
            return False
        true = lambda S: same(through({j + 1: B.P[j].strings[B.kid]["share"] for j in S}, 0), n.key)
        return all(true(S) == (4 not in S) for S in combinations(range(5), 3))
    return run


def chain(steps, bad=(0, 1), D=None, stall=0, live=True):
    def run(n):
        g = Group(n, steps[0], bad=bad, plan=(CODE[steps[0]][3],) * len(steps))
        spent = cost(steps[0], len(bad))
        for c in steps[1:]:
            new = Group(n, c, g, bad)
            sid, ps = new.birth(), new.parcels(D=D or range(g.T))
            n.release()
            if any(new.take(sid, [new.lie(0, add=const(*KERNEL))] + ps[1:]) for _ in range(stall)):
                return False
            new.P[-1].restart()
            if not (new.take(sid, ps) and new.tell(g, new) and (n.alive() or not live)):
                return False
            [m.read() for m in g.M]
            g, spent = new, spent + cost(c, len(bad))
        return len(n.looks) <= n.words and n.release() > 1 / (spent + LOOK * n.words) - 1e-6
    return run


ROWS = [
    ("size", "a long vector of the kernel: lost", [lie(KERNEL)]),
    ("image at zero", "a short shift of the share: lost", [lie(SHORT)]),
    ("degree of images", "the same under fitted images: lost", [lie(SHORT, lambda B: fitted(B, "y", t_of))]),
    ("degree of z", "the long vector under fitted values: lost", [lie(KERNEL, lambda B: fitted(B, "z", nought))]),
    ("own image", "a list of images from the coordinator: lost", [lie(SHORT, level("y", t_of))]),
    ("own z", "a list of values from the coordinator: lost", [lie(KERNEL, level("z", nought))]),
    ("lists in the record", "a list for each place: lost", [lie(KERNEL, around)]),
    ("coin after the points", "a screen that is fitted to the matrix: lost", [lie(KERNEL, early=cancel)]),
    ("coins in the matrix", "a matrix that is known ahead: lost", [lie(KERNEL, early=cancel)]),
    ("coins open", "another coin for each place: the key", [shows(coins=other)]),
    ("tags on the pass", "another commitment for each place: the key", [shows(cms=split, coins=lambda B: lambda p, c: [c[0], B.alt[p.i]] + c[2:])]),
    ("a fresh screen", "two passes on one screen: the key", [shows(2)]),
    ("cm in the streams", "two passes on one cover: the key", [shows(2)]),
    ("width from the code", "a width from the description: the key", [shows(over=dict(screen=0))]),
    ("covers on screens", "points of screens in clear: the key", [shows(over=dict(bad=(0, 2)))]),
    ("degree of screens", "a degree of T' - 2: the key", [shows()]),
    ("an approval is spent", "a second pass on one word, inside the cap", [unasked]),
    ("own cm", "an earlier pass is listed again: looks past the count", [replay] * 2),
    ("cap on passes", "three words on a cap of two: the same", [again(3, False, lambda n: len(n.looks) > 2)]),
    ("passes on disk", "the same across restarts", [again(3, True, lambda n: len(n.looks) > 2)]),
    ("probe", "one build with another matrix: the key", [faulty(build=1)]),
    ("weights tested", "one build with other weights: the key", [faulty(bent=2)]),
    ("seed in a run", "known bytes: the key, or lost", [source("known", shows()), source("known", lie(KERNEL, early=cancel))]),
    ("count in a run", "equal bytes in two passes: the key", [source("equal", again(2, False, lambda n: gone(n.release())))]),
    ("count on disk", "equal bytes after a restart: the key", [source("equal", again(2, True, lambda n: gone(n.release())))]),
    ("each round once", "rounds are called again in one pass: the key, or lost", [rerun, refit]),
    ("erase runs", "a pass stays in memory under a higher trigger: the key, at a late read", [halted]),
]
IDLE = [
    ("one pass at a time", "one pass at a time", [lambda n, x=x: held(n, x)[1] for x in HELD]),
    ("dv in the pass", "dv in the name of a pass", [apart]),
    ("a run ends with its last round", "the erasure of a pass in round 7", [late, seen]),
]
HONEST = [chain(("35w2", "35w2")), chain(("35w2", "46w2")), chain(("46w2", "35w2")), chain(("35w3", "46w3", "35w3")), chain(("35w2", "35w2"), D=range(5)), chain(("35w2", "35w2"), stall=2),
          chain(("35w1", "35w1", "35w1"), (0,)), chain(("35w1", "46w1"), ()),
          chain(("46w2", "46w2"), (0, 1, 2), stall=2, live=False), source("equal", chain(("35w2", "35w2"), stall=2)), source("known", chain(("35w2", "35w2"), stall=2))]

if __name__ == "__main__":
    controls(check, ROWS, IDLE, HONEST, Tie)
    check("two passes that are held together both end, and only without one pass at a time", all(held(Tie(0, ["one pass at a time"]), x)[0] and not held(Tie(), x)[0] for x in HELD))
    check("each play that shows the key leaves it no variance: %d plays, under 10^-9" % len(small), max(small) < 1e-9)
    check("limit, under all rules: the coordinator alone spends a look in each approved pass and ends the target", spends(Tie()))
    check("limit, under all rules: a new place that is read once in a pass keeps a false share under the certified name; control, with no read the pass is refused", once(True)(Tie()) and not once(False)(Tie()))
    print("all checks hold" if not failed else "A CHECK FAILS")
    sys.exit(1 if failed else 0)
