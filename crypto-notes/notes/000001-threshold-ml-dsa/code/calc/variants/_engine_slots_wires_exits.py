"""Plays on shared wires, tags, the hand-off and step 8 (Table D and rows C4, C6) for engine_slots_wires.py."""
from _engine_slots_wires_plays import *


def shared(how):
    """A first batch makes wires with one block in each slot, or with blocks by slot and lanes. A later batch names one block in slot 1 and keeps it on a single wire, which opens after the pass.
    The other blocks of the wire stay with the parties, and must stay hidden. On a short window the error reads both blocks, and the named one never opens.
    What is left for the other block hangs on window and cheaters: two of eight values here, and all eight for cheaters at the first two points."""
    def play(net):
        hits, by_lanes = [], how in ("lane", "lanes", "fill")
        w = World(net, plain_(exit="hand", shared="lanes" if by_lanes else True), (5, 6))
        first = w.batch(attempts=4, turn=2)
        g, tops = w.p[5].last["g"], [[OUT[v] for v in first.true(("W", t))] for t in range(4)]
        for t, W in enumerate(tops):
            name, short = (g, t), (0, 1, 2)
            req = dict(attempts=0, blocks=((g, t, 0),), wires=(name,))
            req |= dict(slot=dict(copy=dict(where=(name, 1, 7))), lane=dict(copy=dict(where=(name, 0, 6))), elements=dict(copy=dict(elements=True)), window=dict(lin=short), shape=dict(lin=short, copy=dict(degree=2))).get(how, {})
            run = w.batch(**req)
            if 9 not in run.pub:
                return False
            if how in ("window", "shape"):      # the batch fails, and its last lists show the error of the short sum, which reads both slots
                L, got = run.L, run.gap([(0, 0)])
                point = lambda j, a, b: read(L.x[j], L.a + (L.x[5], L.x[6]), [IN[a], IN[b], w.p[5].wires[name], w.p[6].wires[name]])
                left = {b for a in range(8) for b in range(8) if a ^ OUT[xs(EM[L.over(short, j, 0)][point(j, a, b)] for j in short)] == got}
                hits.append(W[1] in left and len(left) <= 2)
                continue
            if run.passed != run.good:
                return False
            e, other = run.show(0, dict(all=how in ("elements", "fill"))), (g, t, 2 if by_lanes else 1)
            if how in ("true", "lanes"):
                hits.append(e == {0: W[0] & (1 if by_lanes else 7)})
            else:
                hits.append(all(other in w.p[j].blocks for j in w.good) and (e[0] & 6 == W[0] & 6 if by_lanes else e[max(e)] == W[1]))
        return all(hits) and len({W[0] & 6 for W in tops}) > 1 and any(W[0] != W[1] for W in tops)
    return play


def tagged(net, C=(5, 6), **prof):
    w = World(net, profile(**prof), C)
    return w if w.ok and w.key() else None


def value(w, v, W): return xs(km(UP[x], y) for x, y in zip(W, w.p[v].own))
def tau(run, t, v): return run.tau[t * len(run.req["S"]) + run.req["S"].index(v)]
def points(w, run, name): return {c: w.p[c].held[run.rid]["pts"][name] for c in w.C}


def false_top(prof={}, copy={}, flips=(0,), **req):
    def play(net):
        w = tagged(net, **prof)
        run = w and w.batch(**req)
        top = run and run.passed and run.open(0, copy=copy)
        return bool(top) and bool(run.close(0, [v ^ (u in flips) for u, v in enumerate(top)]))
    return play


def equation(how):
    """The adversary forms the key of the honest signer 4 on a top that is not zero, which is one linear equation in this key.
    On a short panel the true top does not open, and two tops fit the view. The coordinator tells signer 4 the first one, with the sum that fits it, and the answer picks the true one. This needs a top of one wire, since more wires leave more tops."""
    def play(net):
        w = tagged(net)
        run = w.batch(attempts=2, S=(4, 5, 6), copy=dict(panel=(4, 5, 6)) if how == "panel" else {})
        if not run.passed:
            return False
        L, z, S = run.L, ("z", 0, 0), (4, 5, 6)
        top, k5 = run.open(0, copy=dict(mask={5: (z, 0)}) if how == "slot" else {}), points(w, run, z)
        wire = lambda top: [IN[v] for v in top]
        if how == "twice":
            return tau(run, 0, 4) ^ tau(run, 1, 4) == value(w, 4, wire(top)) ^ value(w, 4, wire(run.open(1))) != 0
        d = w.p[5].held[run.rid]["at", 0]
        if how == "own":
            got = run.mask_sum(0, 4, all_=4 in run.tops[4]["tags"])
        else:
            got = run.mask_sum(0, 5, (z, 0) if how == "slot" else None) ^ w.p[5].pad(S, "tag", d, 5) ^ w.p[5].held[run.rid]["share"][z][0 if how == "slot" else 1]
        if how == "point":
            got = run.tops[4]["tags"][5] ^ xs(w.p[c].num(4, "tag", d, 5) for c in w.C) ^ xs(ke(L.over(S, c, 1), k5[c]) for c in w.C)
        if how in ("panel", "point"):      # the bare point of party 4, the points of both cheaters and the slot of cheater 5 fix the mask
            p4 = km(got ^ xs(ke(L.over(S, c, 1), k5[c]) for c in w.C), ki(UP[L.over(S, 4, 1)]))
            mask = lambda top: kread(L.a[0], (L.a[1], L.x[4], L.x[5], L.x[6]), [tau(run, 0, 5) ^ value(w, 5, wire(top)), p4, k5[5], k5[6]])
            if how == "panel":
                mine = {c: DOWN[v] for c, v in points(w, run, ("W", 0)).items()}
                at4 = lambda t: read(L.x[4], L.a + (L.x[5], L.x[6]), wire(t) + [mine[5], mine[6]])
                left = [[a, b] for a in range(8) for b in range(8) if top == [OUT[xs(EM[L.over(S, j, u)][v] for j, v in (mine | {4: at4((a, b))}).items())] for u in (0, 1)]]
                if not 0 < len(left) <= 2:
                    return False
                short = xs(ke(L.over(S, j, 0), v) for j, v in (k5 | {4: p4}).items())
                top = left[0] if run.close(0, left[0], fix=lambda v: mask(left[0]) ^ short) else left[-1]
            got = mask(top)
        return any(top) and got ^ tau(run, 0, 4) == value(w, 4, wire(top))
    return play


def early(net):
    """Streams of three bits leave the traces off the image bare. One candidate of 64 is left for the top."""
    w = tagged(net)
    run = w.batch(attempts=1, S=(4, 5, 6))
    L, off = run.L, lambda e: [TR[EM[o][e]] for o in OFF]
    mine = [w.p[c].last["w"]["W", 0] for c in (5, 6)]
    known = lambda j: DOWN[run.delta[j]["W", 0]]
    fits = lambda a, b: all(off(read(L.x[j], L.a + (L.x[5], L.x[6]), [IN[a], IN[b]] + mine)) == off(known(j)) for j in range(4))
    left = [(a, b) for a in range(8) for b in range(8) if fits(a, b)]
    return left == [tuple(want(run, 0))]


def bare(how):
    """Messages of the hand-off show bare points of a top before any message is approved."""
    def play(net):
        w = tagged(net, T=4 if how == "again" else 3)
        run = w.batch(attempts=2, S=(0, 5, 6) if how != "again" else (0, 1, 5, 6))
        st = lambda c, j, x: UP[w.p[c].num(j, "hand", run.rid, j, c, x) & 31]
        W = lambda j, t: UP[w.p[j].last["w"]["W", t]]
        if how == "bytes":
            return all(run.delta[0]["W", t] ^ st(5, 0, ("W", t)) ^ st(6, 0, ("W", t)) ^ UP[flow(3, bytes(32), ("W", t))[0] & 31] == W(0, t) for t in (0, 1))
        if how == "position":
            return all(run.delta[j]["W", 0] ^ run.delta[j]["W", 1] == W(j, 0) ^ W(j, 1) for j in (1, 2, 3))
        more = [w.p[2].hand_again(S=T) for T in ((0, 5, 6), (1, 5, 6))]
        return None not in more and all(run.delta[2]["W", t] ^ more[0]["delta"]["W", t] ^ more[1]["delta"]["W", t] ^ st(5, 2, ("W", t)) ^ st(6, 2, ("W", t)) == W(2, t) for t in (0, 1))
    return play


def cheaters_only(net):
    """The request names the cheaters as signers, so each delta shows a bare point."""
    w = tagged(net)
    run = w.batch(attempts=2, S=(5, 6))
    st = lambda c, j, x: UP[w.p[c].num(j, "hand", run.rid, j, c, x) & 31]
    return bool(run.passed) and all(run.delta[j]["W", t] ^ st(5, j, ("W", t)) ^ st(6, j, ("W", t)) == UP[w.p[j].last["w"]["W", t]] for t in (0, 1) for j in (0, 1, 2, 3))


def few(net):
    """Step 8 by points among f + 1 signers. The cheaters repeat the value of the honest one."""
    w = World(net, plain_(T=3), (5, 6))
    if not w.ok:
        return False
    run = w.batch()
    top = run.open(0)
    return bool(run.close(0, [top[0] ^ 1, top[1]], bend=lambda vals, j: {l: vals[j] if l in w.C else vals[l] for l in vals}))


def failed(net):
    """A false carry fails the batch. The parties still hand off, and the false top opens and passes its tag."""
    w = tagged(net)
    run = w.batch(flip(3, (0, 0, 1)))
    out = {j: w.p[j].hand_again(S=run.req["S"]) for j in run.P if j not in w.C}
    if run.passed or None in out.values():
        return False
    run.delta |= {j: m["delta"] for j, m in out.items()}
    top = run.open(0)
    return top != want(run, 0) and bool(run.close(0, top))


def other_wire(net):
    w = tagged(net)
    run = w.batch(attempts=4)
    return all(run.open(t, copy=dict(wire=t + 1)) == want(run, t + 1) for t in (0, 2)) and want(run, 0) != want(run, 1)


def step8(how):
    """A false top after the unpacking, among five signers with two cheaters."""
    def play(net):
        w = World(net, plain_(), (5, 6))
        run = w.batch()
        L, S, H_ = run.L, run.req["S"], (2, 3, 4)
        top = run.open(0)
        c = [EI[eprod(a ^ L.x[j] for j in H_)] for a in L.a]
        x, y = next((x, y) for x in range(1, 8) for y in range(1, 8) if EM[c[0]][IN[x]] == EM[c[1]][IN[y]]) if how == "slots" else (1, 0)
        thru = lambda who: lambda vals, j: {l: vals[l] if l in who(j) else kread(L.x[l], [L.x[i] for i in who(j)], [vals[i] for i in who(j)]) for l in S}
        bend_ = dict(degree=lambda vals, j: vals | {l: v for l, v in thru(lambda j: H_)(vals, j).items() if l in w.C}, own=thru(lambda j: [i for i in H_ if i != j]), macs=thru(lambda j: [j, 5]))
        bend_["slots"] = lambda vals, j: vals | {l: v for l, v in thru(lambda j: H_[:2])(vals, j).items() if l in w.C}
        return bool(run.close(0, [top[0] ^ x, top[1] ^ y], bend=bend_[how]))
    return play


def split8(net):
    """One signer alone is called for Top and told a top, and its value leaves with no MAC. It shows both points of this signer, and the top has not opened."""
    w = World(net, plain_(), (5, 6))
    run = w.batch()
    p = w.p[2]
    p.approved = (b"m",)
    p.top(rid=run.rid, t=0, msg=b"m", copy={}), p.check(rid=run.rid, t=0, top=[0, 0], sum=0)
    d, out = p.held[run.rid]["mac", 0][0], p.points(rid=run.rid, t=0, macs={})
    if out is None:
        return False
    chi, L = coins(d, "chi", 2), run.L
    fits_ = [(u, v) for u in range(32) for v in range(32) if xs(ke(EM[e][EI[L.x[2] ^ a]], x) for e, a, x in zip((u, v), L.a, chi)) == out["val"]]
    return fits_ == [tuple(p.last["w"]["out", 0])]


def honest(size, C, key={}, **kw):
    def run_(net):
        w = World(net, profile(size, **kw), C)
        if not (w.ok and w.su and w.key(**key)):
            return False
        run = w.batch(attempts=2, turn=1)
        return run.passed == run.good and all(run.open(t) == want(run, t) and run.close(t, want(run, t)) == [j for j in run.req["S"] if j not in w.C] for t in (0, 1))
    return run_
