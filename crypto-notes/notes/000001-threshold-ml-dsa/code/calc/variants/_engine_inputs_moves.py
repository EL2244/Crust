"""Plays on programs, rounds and the check, for large_engine_inputs.py."""
from math import gcd, prod

from _engine_inputs_plays import *

E, R = RINGS["E"], RINGS["R"]
KER = np.tile((I(8)[1] - I(8)[1] @ E.OUT @ E.IN) % 2, 2)
def now(r, x): w = r.pr.w[x]; g = r.pf.G(w["ring"]); who = tuple(r.w.good[:4]); return r.pf.vals(w["ring"], w["dom"], w["single"], mm(np.concatenate([r.batch(j)["pt"][x][0] for j in who])[None], g.through(0, who), g.R.mod).reshape(7, -1))      # for the judge only


def shows(how, key, ph, got, want, move=None, **a):
    """A value of a lasting wire follows from what has shown up to the phase ph."""
    def play(n):
        r = Run(world(n, **a), "copy_", how=how, key=key, move=move); keep = {}
        r.go(ph)
        if not r.alive(): return False
        keep.update(r.batch(0)); ok = r.upto(ph)
        return ok and np.array_equal(np.ravel(got(r, keep)) % Q, np.ravel(want) % Q)
    return play


def ratio(a, c):
    """The cheater's wire y takes the points L_a / L_c."""
    def stage(h):
        L = h.pf.G("F").L[..., 0]; h.shift("y", (np.array([int(L[a, j]) * inv(L[c, j]) % Q for j in ALL]).reshape(1, 7, 1) - h.batch(0)["full"]["y"]) % Q, ALL)
    return {("stage", "deal"): stage}


def carried_mask(n):
    """The mask is a carried wire that opened in the batch which made it."""
    w = world(n); m = Run(w, "make", kind="opened").go(); r = Run(w, "copy_", how="carried", key="packed", wires={"w": (m.g, "w")}, addrs=[(m.rid, 0), (m.rid, 1)]).go()
    return m.all and r.all and list((r.view["x"] + m.view["o"]) % Q) == [77, 99]


def one_zero_cover(n):
    """The difference of the messages at two open places gives the points of the wire, and so its hidden slot."""
    w = World(n); r = Run(w, "two_open").go()
    if not r.all: return False
    c = w.pf.In("F", [1, 0])[0, :, 0]; pts = [int((r.seen[2][j]["terms"]["x"] - r.seen[2][j]["terms"]["y"])[0]) * inv(c[j]) % Q for j in range(4)]
    return r.view["x"][1] == 0 and at_slot(w, pts, range(4), 1) == r.out("u")[1]


def under_bundle(public): return lambda n: (lambda r: r.upto(2) and list((r.shown["x"] - r.shown["y"]) % Q) == [77, 99])(Run(world(n), "piece", public=public))


def cover_read(n):
    """The cover cancels but for a slice that the coordinator handed out. Slot 2 follows from four messages, and its address serves again."""
    w, req, A, true = made(n); k = {}
    r = Run(w, "on_cover", addrs=[A(0)], move={("stage", "deal"): lambda h: k.update(cut=h.cuts["z"].copy())}, **req)
    if not r.upto(3): return False
    c = w.pf.In("F", [1, 0])[0, :, 0]; pts = [(int(r.seen[2][j]["terms"]["x"][0]) - int(np.ravel(k["cut"][:, j])[0])) * inv(c[j]) % Q for j in range(2, 6)]
    if at_slot(w, pts, range(2, 6), 1) != true[1]: return False
    s = Run(w, "use", addrs=[A(1)], **req).go()
    return s.all and s.out("x")[1] == true[1]


def on_source(n):
    """The cover of a kept product is a source word of degree 3. Seven messages and the points of the cheaters fix both this word and the lasting factor."""
    w = world(n); r = Run(w, "copy_", how="on source", key="packed").go(2)
    if not r.alive(): return False
    y, at, x = r.batch(0)["full"]["y"][0, :, 0], r.pr.find("x")["at"], [int(v) for v in w.pf.G("F").p[:, 0]]
    if not r.upto(2): return False
    rows = [[int(y[j]) * pow(x[j], e, Q) % Q for e in range(4)] + [-pow(x[j], e, Q) % Q for e in range(4)] + [(int(r.seen[1][j]["terms"]["x"][0]) + int(r.pool[at[:2]][at[2], -1][j, 0])) % Q] for j in ALL]
    rows += [[pow(x[j], e, Q) for e in range(4)] + [0] * 4 + [int(w.pts["packed"][0, j, 0])] for j in (0, 1)]
    A, piv = echelon(np.array(rows, np.int64), Q, range(8))
    return len(piv) == 8 and [sum(int(A[e, 8]) * pow(int(a), e, Q) for e in range(4)) % Q for a in w.pf.G("F").a[:, 0]] == [77, 99]


def equal_slots(narrow):
    """A request names the address of one coordinate of a wire with equal whole slots. The other seven show in slot 2, and their addresses stay free."""
    def play(n):
        w, req, A, true = made(n, "same"); r = Run(w, "show_same", narrow=narrow, addrs=[A(0)], **req).go()
        return r.all and list(r.view["o"]) == list(true[1:]) and all(free(w, A(i)) for i in range(1, 8))
    return play


def other_lanes(n):
    """A request names lane 4 of each slot, which is all that coordinate 1 reads of the wire alone. The factors of the cheater make it read the other six bits, and their addresses stay free."""
    w, req, A, true = made(n, "bits"); ys = np.arange(256)[:, None] >> np.arange(8) & 1; seen = E.mul(E.IN[None], ys[:, None])[..., 0] % 2
    w.p[0].lie = {("y", i): lambda s, b, v, i=i: np.tile(ys[(seen == I(4)[i]).all(1)][0], 2) for i in range(3)}
    r = Run(w, "crossed", addrs=[A(3), A(7)], **req).go()
    if not r.all: return False
    s = Run(w, "crossed", mask=True, wires={"m": (r.g, ("mask", ("t", 0)))}, addrs=[(r.rid, v) for v in (0, 8, 1, 9, 2, 10)]).go(); at = [0, 4, 1, 5, 2, 6]
    return s.all and list((np.concatenate([r.shown["t", i] for i in range(3)]) + s.view["o"]) % 2) == list(true[at]) and all(free(w, A(v)) for v in at)


def three_factors(n):
    """A request names lane 1 of each slot. Three factors mix the lanes, so the kept wire holds sums of lane 1 with each other lane. All eight bits follow, and a free address serves again."""
    w, req, A, true = made(n, "bits"); r = Run(w, "threefold", addrs=[A(0), A(4)], **req).go()
    if not r.all: return False
    s = Run(w, "show_bits", wires={"w": (r.g, "z")}, addrs=[(r.rid, i) for i in range(8)]).go()
    if not s.all or list((s.view["o"] + np.repeat(r.view["o"][[0, 4]], 4)) % 2) != list(true) or not all(free(w, A(i)) for i in (1, 2, 3, 5, 6, 7)): return False
    return Run(w, "show_bits", lane=1, addrs=[A(1)], **req).go().all


def old_wire(carried):
    """Pass or stop tells a bit of the wire that holds the row, in each of eight runs: the lasting bits in turn, or a bit of a carried wire whose address stays free."""
    def play(n):
        w, seen = world(n), []
        for i in range(8):
            m = carried and Run(w, "make", kind="bits").go(); r = Run(w, "onto", key="w", at=3, wires={"w": (m.g, "w")}, addrs=[(m.rid, 0)]) if carried else Run(w, "onto", key="bits", at=i)
            if not r.alive() or carried and not free(w, (m.rid, 3)): return False
            seen.append((int(m.out("w")[3]) if carried else KEY["bits"][3][i], int(r.go().all)))
        return all(a == b for a, b in seen) and len(set(seen)) == 2
    return play


def two_rows_(how):
    """The coordinator leaves out one of its two addends to the slices. The batch passes just when the lasting bit is 0, in each of eight runs."""
    def play(n):
        w, seen = world(n), []
        for i in range(8):
            calls = []
            def drop(h, e): calls.append(e); return 0 * e if len(calls) == (1 if how == "mask" else 2) else e
            r = Run(w, "two_rows", how=how, at=i, move={("s", 0) if how == "cut" else "x": drop})
            if not r.alive(): return False
            seen.append((KEY["bits"][3][i], 1 - int(r.go().all)))
        return all(a == b for a, b in seen) and len(set(seen)) == 2
    return play


def kept_rho(n):
    """The square of a lifted source shows k^2 + k for eight lasting bits k, read modulo 16."""
    bits = n.rng.integers(0, 2, 8); w = World(n); w.key(k=("R", "lanes", False, bits)); r = Run(w, "copy_", how="kept rho", key="k").go()
    return r.all and np.array_equal(r.shown["sq", "s"] // 2, bits)


def owned_rho(n):
    """Party 0 owns the wire of a lifted source, so it knows the eight bits."""
    r = Run(World(n), "lifts", how="owned rho").go(2)
    if not r.alive(): return False
    rho = r.batch(0)["own"]["rho", "s"][0]; r.go()
    return r.all and np.array_equal(r.out("s"), rho % 2)


def bare_row(how, passes):
    """The batch passes just when the lasting bit has this value, in each of eight runs."""
    def play(n):
        seen = []
        for bit in (0, 1, 1, 0, 1, 0, 0, 1):
            w = World(n); w.key(ebit=("E", "equal", False, [bit])); r = Run(w, "copy_", how=how, key="ebit")
            if not r.alive(): return False
            seen.append(r.go().all == (bit == passes))
        return all(seen)
    return play


def in_column(n):
    """The row is the mask plus a column of party 0."""
    r = Run(world(n), "copy_", how="column", key="packed").go(2)
    if not r.alive(): return False
    c = r.batch(0)["own"]["c"][0]; r.go()
    return r.all and list((r.view["x"] + r.view["o"] - c) % Q) == [77, 99]


def under_link(n):
    """The quotients are zero, since the number is. Their list and the list of the program leave under one mask."""
    r = Run(World(n), "quotients").go(2)
    if not r.alive(): return False
    a = r.batch(3)["own"]["a"][0]
    return r.upto(4) and np.array_equal(r.view["x"][0] ^ r.view["k", 3][0], a)


def rings(n, ring="R"):
    """The coordinator moves the factor u out of its domain. If u lies in another ring than the further row, the last list is zero just when the lasting bit is."""
    hits = []
    for bit in (0, 1, 1, 0, 1, 0):
        w = World(n); w.key(ebit=("E", "equal", False, [bit]))
        r = Run(w, "copy_", how=dict(R="rings", E="one ring")[ring], key="ebit", move={("stage", "deal"): lambda h: h.shift("u", h.bend(ring, np.r_[0 * R.one, R.one]), ALL)}).go("last")
        if not r.alive(): return False
        g = w.pf.G("E"); mu = mm(np.stack([r.msgs[j]["pts"]["E"] for j in range(3)], 1).reshape(9, -1), g.through(0, (0, 1, 2)), 2).reshape(9, 7, 8)
        hits.append(int(KK.add(KK.pack(g.slots(mu)[:, :8]), r.view["blind"]["E"]).any()) == bit); r.msgs = {}; r.end()
    return all(hits)


def sums(kind):
    """A cheater's wire leaves the domain under which a sum is carried."""
    def play(n):
        seen = []
        for bit in (0, 1, 1, 0, 1, 0) if kind != "lanes" else (0,):
            w = World(n); w.key(ebit=("E", "equal", False, [bit])); w.p[0].lie = {"c": lambda s, b, v: KER if kind == "lanes" else np.array([0, 1])}
            if kind == "plain":
                r = Run(w, "copy_", how="plain", key="ebit"); ran = r.alive(); seen.append(ran and r.go().all == (bit == 0))
                continue
            m = Run(w, "make", kind=kind).go()
            if not m.all: return False
            if kind == "equal": seen.append(Run(w, "copy_", how="sum", key="ebit", wires={"w": (m.g, "w")}, addrs=[(m.rid, 0)]).go().all == (bit == 0))
            else: r = Run(w, "guess", how="lanes", wires={"a": (m.g, "w")}, addrs=[(m.rid, v) for v in range(8)]).go(); seen.append(r.all and (r.out("z") != r.out("a") * r.out("w")).any())
        return all(seen)
    return play


def by_lists(n, end="lists"):
    """The coordinator moves the factor u out of its domain, and reads the error of the check from the last lists. It is a known sum plus a known multiple of the lasting value."""
    w = world(n, end=end); r = Run(w, "copy_", how="layout", key="equal", move={("stage", "deal"): lambda h: h.shift("u", h.bend("F", [0, 9]), ALL)}).go("last")
    if not r.alive(): return False
    g, B, b = w.pf.G("F"), BIGS["F"], r.batch(0); pts = np.stack([r.msgs[j]["pts"]["F"] for j in ALL], 1); (a, a2), off = b["weights", "F"], int(w.pf.off("F", "equal", False)[0, 1, 0])
    if end == "lists": x, y, z = pts.reshape(3, 3, 7, 1); S = B.sub(B.sum(B.lm(g.slots(x).T, g.slots(y).T)), g.slots(z)[:, 0])
    else: S = B.add(g.slots(pts)[:, 0], r.view["blind"]["F"])
    D = B.lm(S, B.inv(b["st"]["F"]["lead"])); r.msgs = {}; r.end()
    return list(B.lm(B.sub(D, B.lm(a[2], a2[0]) * (9 * off % Q) % Q), B.inv(B.lm(a[1], a2[0]) * 9 % Q))) == [555, 0, 0]


def few(kind):
    """Each sum shows the point of one honest sender. The coordinator then answers with the true value."""
    def play(n):
        w, pts, req = World(n), [], {}
        if kind in ("shapes", "packed", "called single"):      # a sum of a single and a packed wire is kept as a single one, or the request or the program calls a packed wire single
            m = Run(w, "make", kind="shapes" if kind == "shapes" else "packed").go()
            if not m.all: return False
            req = dict(wires={"u": (m.g, "w")}, addrs=[(m.rid, 0)], shape={"u": ("whole", True)} if kind == "packed" else {})
        def true(h, pub):
            pts[:] = [int(h.batch(j)["pt"]["u"][0, 0]) for j in (0, 1)]
            for i in (2, 3): L = w.pf.over("F", (0, 1, i))[0, :, 0]; pts.append((int(h.shown["o", i][0]) - int(L[0]) * pts[0] - int(L[1]) * pts[1]) * inv(L[2]) % Q)
            return {x: np.array([at_slot(w, pts, range(4), 0)]) for x in pub}
        r = Run(w, "small", kind=kind, move={("pub", 3): true}, **req).go()
        if req: return r.all and at_slot(w, pts, range(4), 1) == at_slot(w, [w.p[j].mem["wires"][m.g, "w"]["pt"][0, 0] for j in w.good[1:]], w.good[1:], 1)
        return r.all and at_slot(w, pts, range(4), 1) == r.out("u")[1]
    return play


def follows(by):
    """The parties 2 and 3 get their reply first. What they send shows a value, and the others take points that follow it."""
    late, x = by in ("late", "late sum", "list"), "u" if by in ("covered", "kept", "loose", "all") else "b"
    def stage(h):
        got = dict(h.give(*(3,) if by == "list" else (2, 3)))
        for j in (0, 1): twin = copy.deepcopy(h.w.p[j].mem); got[j] = h.w.p[j].reply(**h.reps[j]); h.w.p[j].mem = twin
        if any(v is None for v in got.values()) or by != "list" and "o" not in got[2]["terms"]: return
        u = got[3]["pub"]["o"][0] if by == "list" else np.resize(sum(got[j]["terms"]["o"] for j in range(4)) % Q, 2)
        h.shift(x, h.bend("F", dict(covered=7 - u, kept=7 - u, all=7 - u, loose=-u).get(by, u), (2, 3)), (0, 1, 4, 5, 6))
    def play(n):
        r = Run(World(n), "follow", by=by, move={("stage", 2 if late else "deal"): stage}).go()
        if not r.all: return False
        return list(r.w.p[4].mem["kept"]["view"]["o"]) == [7, 7] if by in ("covered", "kept", "all") else (r.out(("mask", "o")) == r.out("u")).all() if by == "loose" else r.out("b")[0] == r.out("v" if by == "list" else "u")[0]
    return play


def slowly(how):
    """As in follows(), on the slices of round 2. The opened value is 7 in both slots, or the wire b takes the value that showed."""
    x = "u" if how in ("drawn", "kept") else "b"
    def stage(h):
        r, c = h.pr.w[x]["ring"], h.hand(x); m = RINGS[r].mod
        for j in ALL[2:]: h.reps[j].update(slices=dict(h.reps[j]["slices"], **{x: c[:, j]}))
        got = dict(h.give(2, 3))
        for j in (0, 1): twin = copy.deepcopy(h.w.p[j].mem); got[j] = h.w.p[j].reply(**h.reps[j]); h.w.p[j].mem = twin
        u = sum(got[j]["terms"]["o"] for j in range(4)) % m
        h.shift(x, h.bend(r, (7 - u if x == "u" else u - h.batch(0)["own"]["c"][0] if how == "mixed" else u) % m @ h.pf.G(r).inn % m, (2, 3)), (0, 1, 4, 5, 6))
    def play(n):
        r = Run(World(n), "slow", how=how, move={("stage", 2): stage}).go()
        return r.all and (list(r.view["o"]) == list(r.out("u")) == [7, 7] if x == "u" else np.array_equal(r.out("b"), r.out("u")))
    return play


def wide_wire(n):
    """With zero slices the points of the wire are the bits of its draft. The syndrome of the points listed at Form leaves one of 256 masks."""
    zeros = lambda h: [h.reps[j].update(slices={x: 0 * v for x, v in h.reps[j]["slices"].items()}) for j in ALL]
    w = world(n); r = Run(w, "other_ring", move={("stage", 2): zeros}).go("form")
    if not r.alive(): return False
    gE, gR, B, c = w.pf.G("E"), w.pf.G("R"), BIGS["R"], r.corr["x"][0]
    syn = lambda y: (y - mm(y[:, :4].reshape(len(y), -1), gR.through(0, (0, 1, 2, 3)), 16).reshape(y.shape)) % 16
    seen, count = syn(np.stack([r.msgs[j]["pts"]["R"] for j in ALL], 1)), sum(v["n"] * (1 + v["single"]) for x, v in r.pr.w.items() if v["ring"] == "R" and x != ("by", "R"))
    alpha, ms = B.rnd((count,), "form", "R", r.batch(0)["view"]["form coin"])[0], np.arange(256)[:, None] >> np.arange(8) & 1
    drafts = (gE.poly(ms @ gE.inn % 2, np.tile(np.concatenate([(r.batch(j)["draft"]["x"][0] - c[j]) % 2 for j in (0, 1)]), (256, 1))) + c) % 2
    fit = [m for m, d in zip(ms, drafts) if (syn(B.bits(B.lm(B.up(d), alpha)).transpose(1, 0, 2)) == seen).all()]; r.msgs = {}; r.end()
    return len(fit) == 1 and list((r.shown["x"] + fit[0]) % 2) == KEY["bits"][3]


def after_coin(how):
    """Party 0 fits two values of round 4 to the first coin, if it has shown, so that both sums of the false tie hold."""
    def lie(s, b, v):
        if ("coin", 0) not in b["view"]: return v
        (a, c, e), (g, h, k) = [(int(l[0]), int(l[4]), int(l[1])) for l in lam(b["rid"], b["view"]["coin", 0], 0)]; d = inv((a * h - c * g) % Q)
        return np.array([(e * h - c * k) * d % Q, (a * k - e * g) * d % Q])
    def play(n):
        w = World(n); w.p[0].lie = {"n": lie}; r = Run(w, "noted", how=how, r1=2).go()
        return r.all and r.out("zb")[1] == 1
    return play


def hidden(rule, got, want="a", move=None, lie=None, **a):
    """All pass, and the adversary computes a hidden output from the view."""
    def play(n):
        w = World(n); w.p[0].lie = lie or {}; r = Run(w, rule, move=move, **a).go()
        return r.all and np.array_equal(got(r) % Q, want(r) % Q if callable(want) else r.out(want))
    return play


def later(rule, x, addrs, got, want, **a):
    """All pass, a later batch opens the output x under these addresses, and another hidden value follows."""
    def play(n):
        w = world(n); r = Run(w, rule, **a).go()
        if not r.all: return False
        s = Run(w, "show", how="slot" if len(addrs) == 1 else "all", wires={"w": (r.g, x)}, addrs=[(r.rid, v) for v in addrs]).go()
        return s.all and np.array_equal(got(r, s.view["o"]) % Q, want(r) % Q)
    return play


def copied(how, seen): return later("copy_", "copy", [("copy", 0), ("copy", 1)], lambda r, o: getattr(r, seen)["x"] + o, lambda r: np.array([77, 99]), how=how, key="packed")      # a place of round 3 keeps a copy of the mask


def steep_form(both):
    """Seven points do not fix a form of degree 7. The kept bit is off by a sum of lasting bits that the cheaters can name, so the batch passes just when this sum is 0, in each of eight runs. A run in which the sum reads no lasting bit is left out.
    At degree 6 no bit is off, and the move works if any of 16 batches stops."""
    def play(n):
        seen, ks = [], np.arange(256)[:, None] >> np.arange(8) & 1
        for _ in range(16):
            at = int(n.rng.integers(256)); w = World(n); w.key(k=("E", "lanes", False, ks[at])); r = Run(w, "steep", both=both).go(2)
            if not r.alive(): return False
            g = w.pf.G("E"); x = g.poly(ks @ g.inn % 2, np.tile(np.concatenate([r.batch(j)["pt"]["k"][0] for j in (0, 1)]), (256, 1)))
            c = w.pf.In("E", sel(range(8 if both else 4), 8) @ g.inn)[0]; off = (g.values(E.mul(c, E.mul(x, r.batch(0)["full"]["y"][0])))[:, 0] + ks[:, 0]) % 2
            if both and not r.go().all: return True
            if off.sum() == 128 and len(seen) < 8: seen.append((int(off[at]), 1 - int(r.go().all)))
        return len(seen) == 8 and all(a == b for a, b in seen) and len(set(seen)) == 2
    return play


def oracle(how):
    """Pass or stop tells a hidden bit, in each of eight runs, and both bits come up."""
    def play(n):
        w, seen = World(n), []
        for _ in range(8):
            req = {}
            if how == "owner":
                m = Run(w, "make", kind="owner").go()
                if not m.all: return False
                req = dict(wires={"a": (m.g, "w")}, addrs=[(m.rid, v) for v in range(8)])
            if how == "called, drawn": req = dict(move={("stage", "deal"): lambda h: h.shift("a", np.zeros((1, 7, 8), np.int64), (0,))})      # party 0 takes its draft as its point
            r = Run(w, "scale", move={"c": lambda h, e: np.array([Q // 2, 0])}).go(3) if how == "stop" else Run(w, "guess", how=how, **req).go(2)
            if not r.alive(): return False
            bit = int(r.batch(3)["own"]["a"][0, 0] + Q // 2 < Q) if how == "stop" else int(r.batch(3)["own"]["a"][0, 0]) if how == "called, listed" else int(now(r, "a")[0]); r.batch(0)["own"]["z"] = sel([0], 8)[None]
            seen.append((bit, int(r.upto(4) if how == "stop" else r.go().all)))
        return all(a == b for a, b in seen) and len(set(seen)) == 2
    return play


def replay(n):
    w = World(n); r = Run(w, "scale", move={"c": lambda h, e: np.array([1, 1])}); r.go(4); first = r.msgs[3]["pub"]["x"][0]; r.msgs = {}; r.end()
    s = Run(w, "scale", salts=r.req["salts"], move={"c": lambda h, e: np.array([2, 2])}).go()
    return s.all and ((s.view["x"][0] - first) % Q == s.out("a")).all()


def second_reply(n):
    w = World(n); r = Run(w, "basic").go(2); true = copy.deepcopy(r.step()); r.shift("z1", np.ones((1, 7, 1), np.int64), (2, 3))
    false = {j: w.p[j].reply(**r.reps[j]) for j in (2, 3)}; r.reps = true; r.msgs = r.give(*w.good, 0, 1)
    if not r.alive(): r.end(); return False
    pts = [r.batch(j)["pt"]["a"][0, 0] for j in (0, 1)] + [(false[j]["terms"]["z3"] - r.msgs[j]["terms"]["z3"])[0] % Q for j in (2, 3)]; r.go()
    return r.all and [at_slot(w, pts, range(4), s) for s in (0, 1)] == list(r.out("a"))


def false(x, move=None, ring="F", lie=None, terms=None, **args):
    """All pass, and the output x is false or fits no polynomial."""
    def play(n):
        w = World(n, **(terms or {})); w.p[0].lie = lie or {}; r = Run(w, "basic", ring=ring, move=move, **args).go(); m, one = RINGS[ring].mod, np.arange(w.pf.G(ring).V) % 2
        if not r.all: return False
        got, of = r.view["o"] if x == "o" else r.out(x), ("a", "d", ("row", 0), "z1", "lb")
        if got is None or x in ("ua", "us", "uc", "ul", ("um", 0), ("s", 0)): return got is None
        if x == "g": return (got * got % m != got).any()
        return (got != (r.out(of[x[1]]) * r.out("b") % m if x[0] == "times" else r.out("a") * r.out("b") % m if x in ("z1", "z2") else r.shown["o"] if x == "o" else one)).any()
    return play


moved = lambda x, ph, r="F", to=(1, 0), zero=(0, 3), single=False: {("stage", ph): lambda h: h.shift(x, h.bend(r, to, zero, single), ALL)}
lone = lambda x, ph: {("stage", ph): lambda h: h.shift(x, np.ones((1, 7, h.pf.G(h.pr.w[x]["ring"]).R.w), np.int64), (6,))}
plus = lambda h, e: (e + [1, 0]) % Q


def fitted(g):
    """Errors on two rows of two values that cancel under the weights of the digest g."""
    a, a2 = weights("F", g, 2, 2)
    return kernel(np.array([BIGS["F"].lm(a[i], a2[v]) for i in range(2) for v in range(2)]).T, Q).reshape(2, 2)


def copies(how):
    def early(h):
        notes = [bytes(32) if how == "fake" else H("note", h.rid, j) for j in ALL]; d = fitted(H("chain", 2, H("chain", 1, h.batch(0)["g"], h.reps[0]["pub"]), dict(notes=notes)))
        for i in range(2): h.shift("r%d" % (i + 1), h.bend("F", d[i]), ALL)
    def after(h):
        d = fitted(H("chain", 2, h.batch(0)["g"], h.reps[0]["pub"]))
        for j in ALL: h.reps[j]["slices"] = {x: (h.first[x][:, j] + h.bend("F", d[i])[:, j]) % Q for i, x in enumerate(("r1", "r2"))}
    def save(h): h.first = h.cuts
    move = {("stage", 2): save, ("stage", "notes"): after} if how == "late" else {("stage", 2): early, **({"notes": lambda h, pub: dict(notes=[bytes(32)] * 7)} if how == "fake" else {})}
    return lambda n: (lambda r: r.all and (r.out("r1") != r.out("u1")).any())(Run(World(n), "back", move=move).go())


def ends(how):
    """A false copy. Party 2 lists first, and the others get a last sum that fits."""
    def play(n):
        w = World(n); r = Run(w, "back", move={"r1": plus}).go("blind"); g = w.pf.G("F"); r.step(); got = r.give(2, 0, 1)
        mu = mm(np.stack([got[j]["pts"]["F"] for j in range(3)], 1).reshape(3, -1), g.through(0, (0, 1, 2)), Q).reshape(3, 7, 1)
        for v in (3, 4, 5, 6): r.reps[v]["pub"] = {"F": -(mu[:, v, 0] if how == "mirror" else g.slots(mu)[:, 0]) % Q}
        r.msgs = r.give(3, 4, 5, 6); r.step()
        for v in (3, 4, 5, 6) if how == "mirror" else (): r.reps[v].update(pub=dict(pts={"F": np.stack([mu[:, v]] * 3, 1)}), sum=total(r.msgs[v]["macs"].values()))
        r.msgs = r.give(*ALL); r.end(); read = lambda x: at_slot(w, [next(v["pt"][0, 0] for k, v in w.p[j].mem["wires"].items() if k[1] == x) for j in r.ok], r.ok, 0)
        return r.passed == 4 and read("r1") != read("u1")
    return play


def bent(h, step=0):
    """Each honest party gets a last list that meets the last sum, through its own point or through that of the next party."""
    for i, v in enumerate(h.w.good):
        u = h.w.good[(i + step) % len(h.w.good)]; e, own = h.view["blind"]["F"], h.msgs[u]["pts"]["F"]
        h.reps[v]["pub"] = dict(pts={"F": mm(np.c_[-e[:, None] % Q, own, 0 * own], h.pf.G("F").through(1, (u, 0)), Q).reshape(3, 7, 1)[:, :3]})


def free_line(h):
    """The other end of the check. x has degree 4, so the four other honest points leave one direction free. The cheaters form their MACs on their new points."""
    g, B = h.pf.G("F"), BIGS["F"]; pts = h.reps[0]["pub"]["pts"]["F"]; x, y, z = pts.reshape(3, 3, 7, 1); D = B.sub(B.sum(B.lm(g.slots(x).T, g.slots(y).T)), g.slots(z)[:, 0])
    for v in h.w.good:
        rest = [j for j in h.w.good if j != v]; P = np.array([prod(int(p) - int(g.p[j, 0]) for j in rest) % Q for p in g.p[:, 0]])
        t = B.neg(B.lm(D, B.inv(B.sum(B.lm(B.up(g.slots(P.reshape(7, 1))[:, None]), g.slots(y).T)))))
        new = pts.copy(); new[:3] = (new[:3] + (t[:, None] * P[None] % Q)[..., None]) % Q
        h.reps[v].update(pub=dict(pts={"F": new}), sum=total([h.msgs[j]["macs"][v] for j in rest] + [h.w.p[j].mac(h.batch(j), "last", j, v, [new[:, j]]) for j in (0, 1)]))


def reopen(h):
    """The reply of Open moves by lead / c0 in both slots, so that the error of a false copy cancels."""
    B, st = BIGS["F"], h.batch(0)["st"]["F"]; d = B.lm(st["lead"], B.inv(st["c"][0])); pub = h.reps[0]["pub"]
    for j in ALL: h.reps[j]["pub"] = dict(pub, shown={"F": B.sub(pub["shown"]["F"], d)})


def false_copy(move, **terms): return lambda n: (lambda r: r.all and r.out("r1")[0] != r.out("u1")[0])(Run(World(n, **terms), "back", move={"r1": plus, **move}).go())


def own_moved(back, v=3):
    """Party v takes a false slice on the wire c of party 3, in Deal or in round 2. In the second case the slice is taken back in round 3, and a product with c has shown a point of b."""
    def play(n):
        w = World(n); g, k = w.pf.G("F"), {}; L = g.L[..., 0].astype(object)
        put_ = lambda d: lambda h: h.reps[v].update(slices=dict(h.reps[v]["slices"], c=(k["cut"] + d) % Q))
        def deal(h): k["cut"] = h.cuts["c"][:, v]; back or put_(1)(h)
        def o(h, e):
            bv = int(e[0]) * inv(L[0, v]) % Q; b1 = (int(e[1]) - L[1, v] * bv) % Q
            k["b"] = [int(h.batch(j)["pt"]["b"][0, 0]) for j in (0, 1)] + [bv, b1]; return np.array([0, b1])
        r = Run(w, "basic", move={("stage", "deal"): deal, "o": o, **({("stage", 2): put_(1), ("stage", 3): put_(0)} if back else {})}).go()
        return r.all and RINGS["F"].lagrange(np.r_[g.p[[0, 1, v]], g.a[1:]], g.a[:1])[0, :, 0].astype(object) @ k["b"] % Q == r.out("b")[0]
    return play


def digits(late): return lambda n: (lambda r: r.all and (r.out("x") != r.out("u") // 1024).all())(Run(World(n), "digit", late=late, move={("pub", 3): lambda h, pub: dict(pub, o=pub["o"] + Q)}).go())


def unblind(h, e): b = h.batch(0); (a, a2), B = b["weights", "F"], BIGS["F"]; return {"F": B.add(e["F"], B.lm(b["st"]["F"]["lead"], B.lm(a[0], a2[0])))}
def factor(r, b): B, c = BIGS["F"], b["st"]["F"]["c"]; return [B.lm(B.sub(y[0], c[0]), B.inv(c[3])) for y in r.view["form"]["shown"]["F"]]


def lifted(judge, move=None, **a): return lambda n: (lambda r: r.all and bool(judge(r)))(Run(World(n), "lifts", move=move, **a).go())
wrong = lambda r: any(r.out(x) is None for x in "xy") or (r.out("x") != r.out("a") * r.out("b")).any() or (r.out("y") != 4 * r.out("s")).any()


K0 = (I(8)[1] - I(8)[1] @ R.OUT @ R.IN) % 16      # out reads it as zero
off_rho = {("stage", "deal"): lambda h: h.shift(("rho", "l"), h.bend("R", np.tile(2 * K0 % 16, 2)), ALL)}


def off_iota(h):
    k0 = K0; r1 = root(h.shown["sq", "l"], h.shown["e", "l"], 4).reshape(2, 4)
    h.shift(("iota", "l"), h.bend("R", np.concatenate([R.mul(k0, R.inv((R.one + 2 * v @ R.IN) % 16)) for v in r1])), ALL)


def parities(r):
    vs = np.array([[v >> i & 1 for i in range(4)] for v in range(16)]); x = vs @ E.IN % 2; sq = (E.mul(x, x) + x) % 2
    fit = [vs[(sq == r.slots["sq", "l"][8 * s:8 * s + 8]).all(1)] for s in range(2)]
    return all(len(f) <= 2 and any(((f[i] + r.shown["e", "l"][4 * s:4 * s + 4]) % 2 == r.out("l")[4 * s:4 * s + 4]).all() for i in range(len(f))) for s, f in enumerate(fit))
