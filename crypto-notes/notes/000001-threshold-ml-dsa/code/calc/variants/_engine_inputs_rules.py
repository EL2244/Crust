"""The programs that the profiles of large_engine_inputs.py give. Some break one test of Table C, as the rule of a faulty profile would."""
from _engine_inputs_hub import *

ALL = tuple(range(7))
def rule(fn): RULES[fn.__name__] = fn; return fn
def idle(p): p.keep("idle", "F", 2, [(None, p.drawn("spare", "F"), None, None)]); return p
fresh = lambda n, m=Q, k=1: lambda env: np.resize(env["fresh"] >> np.arange(k)[:, None], (k, n)) % m
zero = lambda n=2: lambda env: np.zeros(n, np.int64)
sel = lambda at, n=2: np.array([int(v in at) for v in range(n)])
def copy_out(p, x): r = p.w[x]["ring"]; p.out(p.keep("copy", r, 3, [(None, x, None, None)]), {("copy", v): v for v in range(p.pf.G(r).V)})      # a kept copy, which a later batch may open


@rule
def basic(ctx, ring="F", public=False, unowned=False, unlisted=False):
    """Drawn, chosen, listed and late wires, aims that keep, turn, unpack and copy, a place by values, an open place and an own claim."""
    p = Prog(ctx.pf); V = ctx.pf.G(ring).V; one = lambda env: np.arange(V) % 2
    a, b = p.drawn("a", ring), p.drawn("b", ring)
    p.chosen("c", ring, 3, one); p.chosen("d", ring, 0, one); p.listed("li", ring, 2, 3, one); p.listed("la", ring, 2, 3, one, late=True); p.listed("lb", ring, 2, 0, one, late=True)
    (row,), _ = p.mixed("row", ring, [[1, 1, 1]], (2, 3, 4), one)
    p.keep("z1", ring, 2, [(None, a, b, None)], public=public); p.keep("z2", ring, 2, [(None, a, b, p.U(ring))], panel=ctx.panel(ALL), public=public)
    p.keep("z3", ring, 3, [(None, "z1", a, None)], aim="turn"); p.keep("s", ring, 3, [(None, a, None, None)], aim="cut"); p.keep("q", ring, 3, [(None, a, None, None)], aim="copy", public=public)
    for i, x in enumerate(("a", "d", row, "z1", "lb")): p.out(p.keep(("times", i), ring, 3, [(None, x, b, None)]))
    p.open("o", ring, 3, [(None, b, "c", None)])
    if unowned: p.w["la"]["owner"] = None      # the program names no owner for a late input of party 3
    for x, j in (("c", 3), (p.out(p.chosen("g", ring, 0, one)), 0)): p.claim(ring, [(None, x, x, p.U(ring)), ([-1] * V, x, None, p.U(ring))], by=j)
    for x in [p.drawn("ua", ring), p.drawn("us", ring, single=True), p.chosen("uc", ring, 0, one), p.listed("ul", ring, 2, 0, one, late=True)] + p.mixed("um", ring, [[1, 1, 1]], (2, 3, 4))[0]: p.out(x)
    for x in ("a", "b", "c", "d", "li", "la", "lb", row, "z1", "z2", "z3", ("s", 0), ("s", 1), "q"): p.out(x)
    if unlisted: p.forms = set()      # the program does not list the form that it takes
    return p


@rule
def lifts(ctx, public=False, m=4, k=4, how=None):
    """A lift of a product of bits, and a lifted source modulo 4, each kept over R."""
    p = Prog(ctx.pf); a, b = p.drawn("a", "E"), p.drawn("b", "E"); U = p.U("R") if public else None
    p.lift("l", 2, m, [(None, a, b, None)], public, how == "whole"); p.lift("s", 2, 2, [], public)
    if how == "whole rho": p.w["rho", "l"]["dom"] = "whole"
    if how == "owned rho": p.owned(("rho", "s"), "R", 0)
    for x, (t, c) in (("x", p.lifted("l", 1 << 4 - m, U)), ("y", p.lifted("s", k, U))): p.keep(x, "R", 3, [t], c, panel=ALL if public else None)
    if how == "copy": copy_out(p, ("rho", "l"))
    if how == "bare": t, c = p.lifted("l", 1, U); p.open("o", "R", 3, [t], c, panel=ALL if public else None); p.forms |= {"d"} if public else set()
    for x in list("ablsxy") + [("rho", "s")] * public: p.out(x)
    return p


@rule
def secrets(ctx, ring="F", owners=(3,), each=1, n=1, single=False):
    p = Prog(ctx.pf); V = (1 if single else 2) * RINGS[ring].l
    for j in owners:
        for i in range(each): p.out(p.chosen((j, i), ring, j, lambda env, i=i: np.roll(fresh(V, RINGS[ring].mod, n)(env), i), n=n, single=single))
    return idle(p)


@rule
def draws(ctx, how=None):
    p = Prog(ctx.pf)
    for i in range(len(ctx.pf["xs"])): p.out(p.drawn(("u", i), "F"))
    if how == "bundles":
        for i in range(3): p.keep(("z", i), "E", 2, [(None, p.held("bits", ctx), None, None)], aim="one")
    if how == "spread":      # the bundle of place i is the first row of the mix on dealer i
        for i in range(3): p.keep(("z", i), "E", 2, [(None, p.held("bits", ctx), None, None)], aim="one", at=p.take("E", ("bundle", "one"), 8))
    return idle(p)


@rule
def copy_(ctx, how="values", key="single", rnd=2):
    """Keeps a copy of a lasting wire, or a product with it."""
    p = Prog(ctx.pf); k = p.held(key, ctx)
    if how == "values": p.keep("x", "F", rnd, [(None, k, None, p.U("F", 0))], panel=ALL, single=True)
    if how == "elements": p.keep("x", "F", rnd, [(None, k, None, None)])
    if how == "apart": p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, pos=[0, 1], into=p.wire("x", "F", "kept", 2, mask=p.drawn("m", "F", unsliced=True)))      # the mask has a name of its own
    if how == "twice": p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL); p.open("o", "F", 3, [(None, p.wire("u", "F", "drawn", at=p.w["x"]["at"]), None, None)])
    if how in ("own zero", "own twice"):      # the new wire names itself as its mask, on a zero cover or on the word of a drawn wire
        at = p.take("F", ("zero", False)) if how == "own zero" else p.w[p.drawn("u", "F")]["at"]
        p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, pos=[0, 1], into=p.wire("x", "F", "kept", 2, mask="x", at=at))
        if how == "own twice": p.open("o", "F", 3, [(None, "u", None, None)])
    if how == "carried": p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, public=True, mask=p.held("w", ctx))
    if how == "cover": p.keep("x", "F", 2, [(None, k, None, None)]); p.keep("y", "F", 2, [([0, 0], k, None, None)], at=p.places[-1]["at"])
    if how == "owned": p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, public=True, mask=p.owned("m", "F", 0))
    if how in ("into owned", "into drawn"):      # the reply comes as a slice, so the mask is read as a draft
        m = p.wire("m", "F", "draft", owner=0) if how == "into owned" else p.drawn("m", "F"); p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, pos=[0, 1], into=p.wire("x", "F", "kept", 2, mask=m))
        if how == "into drawn": copy_out(p, m)
        return p
    if how in ("zero mask", "equal mask"): p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, public=True, mask=p.wire("m", "F", "drawn", at=p.take("F", ("zero", False) if how == "zero mask" else ("src", "equal", False))))
    if how == "beside": p.keep("x", "F", 2, [(None, k, None, None)], public=True, mask=p.drawn("m", "F")); p.open("o", "F", 3, [(None, p.wire("u", "F", "drawn", at=p.places[-1]["at"]), None, None)])
    if how == "second": p.open("o", "F", 3, [(None, p.wire("x", "F", "kept", 2, mask=p.loose("t", "F", 2, [(None, k, None, p.U("F"))], ALL, 4)), None, None)]); return p
    if how == "not named": p.keep("x", "F", 2, [(None, k, None, None)], public=True); p.places[-1]["mask"] = None; copy_out(p, ("mask", "x")); return p
    if how == "on zero": p.keep("x", "F", 2, [(None, k, None, None)], at=p.take("F", ("zero", False)))
    if how == "on source": p.keep("x", "F", 2, [(None, p.chosen("y", "F", 0, lambda env: np.array([3, 5])), k, None)], at=p.take("F", ("src", "whole", False)))
    if how == "on mask": p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL); p.open("o", "F", 3, [([0, 0], p.drawn("u", "F"), None, None)], at=p.w["x"]["at"])
    if how == "last part": p.keep("x", "F", 2, [(None, k, None, None)]); p.open("o", "F", 3, [(None, p.wire("z", "F", "drawn", at=p.places[-1]["at"], part=1), None, None)])
    if how in ("aimed", "rho", "into rho"):
        p.lift("l", 2, 4, [(None, k, None, None)]); rho = ("rho", "l")
        if how == "aimed": p.open("o", "E", 3, [(None, p.wire("z", "E", "drawn", at=("E", ("aimed",), p.w[rho]["at"][2])), None, None)])
        else: p.keep("o", "R", 2, [([0] * 8, p.drawn("u", "R"), None, p.U("R"))], panel=ALL, **(dict(public=True, mask=rho) if how == "rho" else dict(into=p.wire("o", "R", "kept", 2, mask=rho), pos=list(range(8)))))
        return p
    if how in ("thin", "one piece"): p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, public=True, dom="equal", pos=[0, 0] if how == "thin" else [0])
    if how == "two factors": p.keep("x", "F", 2, [([1, 2], k, None, p.U("F", 0))], panel=ALL, public=True, single=True)
    if how == "column":
        p.keep("x", "F", 2, [(None, k, None, p.U("F"))], panel=ALL, public=True); c = p.wire("c", "F", "col", owner=0)
        p.open("o", "F", 3, [(None, p.wire("row", "F", "mixed", row=[(1, ("mask", "x")), (1, c)]), None, None)])
    if how == "bare row": p.claim("E", [(None, k, None, p.U("E", 0))], 1, more=True); p.drawn("u", "E"); return idle(p)      # a further row on a lasting wire, with no form that was sent
    if how in ("two entries", "no entry"):      # the row of a form that was sent, where the factor on the new wire adds a second value on this wire alone, or drops its term
        p.keep("x", "E", 2, [(None, k, None, p.U("E", 0))], panel=ALL, dom="equal"); p.claim("E", [(None, k, None, p.U("E", 4)), ([1, 1] if how == "two entries" else [], "x", None, p.U("E", 4))], more=True); return p
    if how == "kept rho": p.lift("s", 3, 4, []); at = p.take("R", ("bundle", "gate")); p.keep(p.wire(("rho", "s"), "R", "kept", 2, at=at, part=0), "R", 2, [(None, k, None, None)], at=at); return p
    if how == "slots": p.keep("x", "F", 2, [(None, p.drawn("u", "F", dom="equal"), k, p.U("F"))], panel=ALL, dom="equal", pos=[0, 0])
    if how == "read": p.keep("x", "F", 2, [(None, k, None, None)], public=True); copy_out(p, ("mask", "x")); return p
    if how in ("rounds", "rounds by slices"):
        y, pub = p.chosen("y", "F", 0, zero()), how == "rounds"; p.keep("z", "F", 2, [(None, p.drawn("u", "F"), None, p.U("F", 0))], panel=ALL, public=pub, pos=[0])
        p.keep("x", "F", 3, [(None, "z", y, p.U("F", 0)), (None, k, None, p.U("F", 0))], panel=ALL, public=pub, mask=("mask", "z") if pub else None, pos=[1], into="z"); return p
    if how in ("twin", "joint"):
        p.keep("z", "F", 2, [(None, p.out(p.drawn("u", "F")), None, p.U("F", 0))], panel=ALL, public=True, pos=[0])
        p.keep("x", "F", 2, [(None, k, None, p.U("F", 0))], panel=ALL, public=True, mask=("mask", "z"), pos=[1], into="z" if how == "joint" else None); p.out("z", {0: 0, 1: 1}); return p
    if how == "mu": p.keep("x", "F", 2, [(None, k, None, p.U("F", 0))], panel=ALL, public=True, mask=p.wire("m", "F", "drawn", single=True, at=("F", ("src", "whole", True), 1)))
    if how == "named": p.keep("x", "F", 2, [(None, k, None, p.U("F", 0))], panel=ALL, public=True, mask=p.wire(("mu", "F"), "F", "drawn", single=True)); return idle(p)
    if how == "coin":
        p.keep("x", "E", 2, [(None, k, None, p.U("E"))], panel=ALL, public=True, mask=p.wire(("coin", 0), "E", "drawn", dom="whole", single=True))
        p.tie([(3, [p.chosen("zb", "E", 3, zero(8))], [1], 1)], {}, np.zeros(8, np.int64)); return idle(p)
    if how == "cut": p.keep("x", "F", 2, [(None, k, None, None)], aim="cut", public=True); p.out(("x", 0)); p.out(("x", 1)); return p
    if how == "loose":
        y = p.chosen("y", "F", 0, zero()); m = p.loose("t", "F", 2, [(None, k, None, p.U("F", 0))], ALL, 4, pos=[0])
        p.keep("z", "F", 2, [(None, p.drawn("u", "F"), None, p.U("F", 0)), ([-1], "u", None, p.U("F", 0))], panel=ALL, public=True, mask=m, pos=[1]); p.open("x", "F", 3, [(None, "z", y, p.U("F", 1))], panel=ALL)
        return p
    if how in ("lanes", "whole"): p.out(p.loose("t", "E", 2, [(None, k, p.chosen("y", "E", 0, lambda env: np.ones(8, np.int64)), p.U("E", dom="whole")[:8])], ALL, 4, dom=how, pos=list(range(8)))); return idle(p)
    if how == "open": p.open("x", "F", 3, [(None, k, p.listed("t", "F", 2, 4, zero(), late=True), None)]); return p
    if how == "times": p.keep("x", "F", 2, [(None, p.drawn("u", "F"), k, None)])
    if how == "bare": p.keep("z", "F", 2, [(None, k, None, None)]); p.open("x", "F", 3, [(None, "z", p.listed("t", "F", 2, 4, zero(), late=True), None)]); return p
    if how == "layout":
        x = p.drawn("u", "F", dom="equal"); p.keep("x", "F", 2, [(None, x, k, p.U("F", 0))], panel=ALL, dom="equal"); p.claim("F", [(None, x, k, p.U("F", 1)), ([-1], "x", None, p.U("F", 1))], more=True)
    if how in ("rings", "one ring", "sum", "plain"):
        x = p.drawn("u", "R" if how == "rings" else "E", dom="equal") if how in ("rings", "one ring") else p.held("w", ctx) if how == "sum" else p.chosen("c", "E", 0, zero(), dom="plain"); p.keep("x", "E", 2, [(None, x, k, p.U("E", 0))], panel=ALL, dom="equal"); p.claim("E", [(None, x, k, p.U("E", 4)), (None, "x", None, p.U("E", 4))], more=True)
    p.out("x", {0: 0, 1: 1})
    return p


@rule
def make(ctx, kind="packed"):
    p = Prog(ctx.pf); ring = "E" if kind in ("owner", "bits") else "F"
    if kind == "shapes": p.out(p.add("w", [(1, p.chosen("c", "F", 0, zero(1), single=True)), (1, p.out(p.drawn("u", "F")))]), {0: 0}); return idle(p)
    if kind in ("lanes", "equal"):      # a sum that is kept in the domain of its first part
        c = p.chosen("c", "E", 0, zero(16 if kind == "lanes" else 2), dom="whole" if kind == "lanes" else "plain")
        p.out(p.add("w", [(1, p.drawn("u", "E", dom=kind)), (1, c)]), {v: v for v in range(p.size("w"))}); return idle(p)
    if kind == "own": p.out(p.owned("w", "F", 3), {0: 0, 1: 1}, 3); return idle(p)
    if kind == "same": p.out(p.drawn("w", "E", dom="same"), {v: v for v in range(8)}); return idle(p)
    p.out(p.drawn("w", ring, single=kind == "single"), {v: v for v in range(p.size("w"))}, 0 if kind == "owner" else None)
    if kind == "opened": p.open("o", "F", 3, [(None, "w", None, None)])
    return idle(p)


@rule
def show(ctx, at=None, how="narrow", panel=None):
    """Opens values of a carried wire."""
    p = Prog(ctx.pf); w = p.held("w", ctx, how not in ("wide", "slot", "all")); c = sel([ctx.pos(a) for a in ctx.body["addrs"]] if at is None else at)
    if how in ("slot", "all"): r = p.w[w]["ring"]; p.open("o", r, 2, [(None, w, None, p.U(r, 1) if how == "slot" else p.U(r))], panel=ALL); return idle(p)
    if how == "note": p.note("n", 2, 0, lambda env, c=c: c); c = ("view", "n", 0, 1)
    if how in ("times", "wide"): p.open("o", "F", 3, [(None, p.add("sum", [(1, w)]), p.listed("t", "F", 2, 4, lambda env: c, late=True), None)])
    else: p.open("o", "F", 3, [(c, w, None, None)]); p.open("bare", "F", 3, [(None, p.drawn("u", "F"), "u", None)])
    if how == "again": p.out(w, {0: 0, 1: 1})
    return p


@rule
def show_bits(ctx, lane=None):
    """Opens a carried wire of bits under form (a): all lanes by elements, or one value."""
    p = Prog(ctx.pf); w = p.held("w", ctx, True); p.drawn("e", "E")
    p.open("o", "E", 3, [(None, w, None, None if lane is None else p.U("E", lane))], panel=None if lane is None else ALL); p.open("bare", "F", 3, [(None, p.drawn("u", "F"), "u", None)])
    return p


@rule
def show_same(ctx, narrow):
    """Opens the coordinates 2 to 8 of slot 2 of a carried wire with equal whole slots, by values. It is sealed, or it takes form (a) beside a bare place."""
    p = Prog(ctx.pf); p.open("o", "E", 2 + narrow, [(None, p.held("w", ctx, narrow), None, p.U("E", dom="whole")[9:])], panel=ALL)
    if narrow: p.open("bare", "F", 3, [(None, p.drawn("u", "F"), "u", None)])
    return idle(p)


@rule
def crossed(ctx, mask=False):
    """Three loose places on one mask read coordinate 1 of each slot of a carried wire of bits times a whole wire of a cheater. A later batch opens the six values of the mask."""
    p = Prog(ctx.pf); U, m = p.U("E", dom="whole"), None
    if mask: p.open("o", "E", 2, [(None, p.held("m", ctx), None, U[[0, 8, 1, 9, 2, 10]])], panel=ALL); return idle(p)
    for i in range(3): m = p.loose(("t", i), "E", 2, [(None, p.held("w", ctx), p.chosen(("y", i), "E", 0, zero(16), dom="whole"), U[[0, 8]])], ALL, 4, mask=m, dom="whole", pos=[i, 8 + i])
    p.out(m, {v: v for v in (0, 8, 1, 9, 2, 10)})
    return idle(p)


@rule
def threefold(ctx):
    """Opens lane 1 of each slot of a carried wire of bits, and keeps its product with a wire of a cheater, times the public wire of lane 1."""
    p = Prog(ctx.pf); w, c = p.held("w", ctx), sel([0, 4], 8); p.keep("z", "E", 2, [(c, w, p.chosen("y", "E", 0, lambda env: sel([2, 6], 8)), None)]); p.open("o", "E", 2, [(c, w, None, None)])
    p.out("z", {v: v for v in range(8)})
    return p


@rule
def onto(ctx, key, at):
    """A kept place with a public reply and the constant 1 names a lasting or carried wire as its new wire, so its row lies on this wire."""
    p = Prog(ctx.pf); p.keep("x", "E", 2, [([0], p.drawn("u", "E"), None, p.U("E", 0))], const=1, panel=ALL, public=True, pos=[at], into=p.held(key, ctx))
    return idle(p)


@rule
def two_rows(ctx, how, at):
    """One kept wire takes two rows. One sets it to zero, and the other to one bit of a lasting wire."""
    p = Prog(ctx.pf); k = p.held("bits", ctx)
    if how == "mask":      # the wire names the bundle of one place and the mask of another
        B = p.take("E", ("bundle", "gate")); p.keep(p.wire("x", "E", "kept", 2, at=B, part=0, mask=p.drawn("m", "E", unsliced=True)), "E", 2, [([0] * 8, p.drawn("u", "E"), None, None)], at=B)
        p.keep("y", "E", 2, [(sel([at], 8), k, None, p.U("E"))], panel=ALL, pos=list(range(8)), into="x")
    elif how == "second":      # a place by values names the wire of another place as a second new wire
        p.keep("x", "E", 2, [([0] * 8, p.drawn("u", "E"), None, p.U("E"))], panel=ALL)
        p.keep("y", "E", 2, [(sel([at], 8), k, None, p.U("E"))], panel=ALL); p.places[-1]["new"] = ["y", "x"]
    else:      # the wire stands for both wires of a bundle
        p.keep("s", "E", 2, [(sel([at], 8), k, None, None)], aim="cut"); del p.w["s", 1]; p.places[-1]["new"] = [("s", 0)] * 2
    return p


@rule
def two_open(ctx):
    """Two open places on one zero cover. The first opens slot 1 of a wire, and the second opens zeros."""
    p = Prog(ctx.pf); u = p.out(p.drawn("u", "F")); p.open("x", "F", 3, [([1, 0], u, None, None)]); p.open("y", "F", 3, [([0, 0], u, None, None)], at=p.places[-1]["at"])
    return p


@rule
def piece(ctx, public):
    """A kept place by elements on a lasting wire, and a place by values on zeros under the wire of its bundle."""
    p = Prog(ctx.pf); p.keep("x", "F", 2, [(None, p.held("packed", ctx), None, None)], public=public)
    p.keep("y", "F", 2, [([0, 0], p.drawn("u", "F"), None, p.U("F"))], panel=ALL, public=public, mask=("mask", "x") if public else None, pos=[0, 1], into="x")
    p.out("x", {0: 0, 1: 1})
    return p


@rule
def on_cover(ctx):
    """An open place on slot 1 of a carried wire, which adds a wire on the word of its own zero cover."""
    p = Prog(ctx.pf); w = p.held("w", ctx); at = p.take("F", ("zero", False)); z = p.wire("z", "F", "drawn", at=at)
    p.open("x", "F", 3, [([1, 0], w, None, None), ([1, 1], z, None, None)], at=at)
    return idle(p)


@rule
def relay(ctx, how, narrow=False):
    """A program in which no term reads the carried wire. An output holds it, or party 3 reads its own values on it. It is sealed, or it takes form (a) beside a bare place."""
    p = Prog(ctx.pf); w = p.held("w", ctx, narrow); second = lambda env: np.zeros(1, np.int64) if env["w"] is None else env["w"][0, 1:]
    if how in ("out", "sum"): p.out(w if how == "out" else p.add("x", [(1, w)]), {0: 0, 1: 1})
    if how == "input": p.out(p.chosen("x", "F", 3, lambda env: env["w"], [w]), {0: 0, 1: 1})
    if how == "private": p.sum("o", 2, ALL, second, [w])
    if how == "note": p.note("o", 2, 3, second, [w])
    if narrow: p.open("bare", "F", 3, [(None, p.drawn("u", "F"), "u", None)])
    return idle(p)


HALVES = {1: (0, 1, 2, 3), 2: (0, 1, 4, 5)}


@rule
def half(ctx, c):
    """Opens slot 1 plus c times slot 2 of a carried wire, from four senders."""
    p = Prog(ctx.pf); U = p.U("F"); p.open("o", "F", 2, [(None, p.held("w", ctx), None, (U[:1] + c * U[1:]) % Q)], panel=HALVES[c])
    return p


@rule
def lasting_(ctx, how):
    """A kept place under an aim that leaves its domain, or a lift, on lasting bits."""
    p = Prog(ctx.pf); k = p.held("k", ctx)
    if how == "stray": p.out(p.keep("y", "E", 2, [(None, k, None, None)], aim="stray")); return p
    p.lift("l", 2, 4, [(None, k, None, None)])
    return p


@rule
def use(ctx):
    """Keeps the named value as a hidden output, beside a bare place on zeros."""
    p = Prog(ctx.pf); p.out(p.keep("x", "F", 2, [(sel([ctx.pos(ctx.body["addrs"][0])]), p.held("w", ctx, True), None, None)]))
    p.open("o", "F", 3, [(None, "x", p.listed("t", "F", 2, 4, zero(), late=True), None)])
    return p


@rule
def small(ctx, kind):
    """Two places on slot 1 of a drawn or carried wire, from three senders each."""
    p = Prog(ctx.pf); u = p.held("u", ctx) if ctx.body["wires"] else p.out(p.drawn("u", "F"))
    if kind == "called single": p.w[u]["single"] = True
    for i in (2, 3):
        if kind != "sum": p.open(("o", i), "F", 3, [(None, u, None, p.U("F", 0))], panel=(0, 1, i))
        else: p.sum(("o", i), 3, (0, 1, i), zero(1), wire=u)
    return p


@rule
def follow(ctx, by):
    """A value b of a cheater, and a value u that shows from four senders, or from one."""
    p = Prog(ctx.pf); four, late = (0, 1, 2, 3), by in ("late", "late sum", "list"); u = p.out(p.drawn("u", "F")); rnd = 2 + late
    p.out(p.listed("b", "F", 2, 0, zero(), late=True) if late else p.chosen("b", "F", 0, zero()))
    if by in ("open", "late"): p.open("o", "F", rnd, [(None, u, None, p.U("F"))], panel=four)
    if by in ("sum", "late sum"): p.sum("o", rnd, four, zero(1), wire=u)
    if by == "list": p.listed("o", "F", 3, 3, zero()); p.out(p.keep("v", "F", 4, [(None, p.wire("one", "F", "one", 0), None, None)], const=("view", "o", -1, 1)))
    if by in ("covered", "bare", "all"): p.keep("o", "F", 2, [(None, u, None, p.U("F"))], panel=four if by == "covered" else ALL, public=True); p.out(p.keep("v", "F", 3, [(("view", "o", 0, 1), u, None, None)]))
    if by == "kept": p.keep("o", "F", 2, [(None, u, None, p.U("F"))], panel=four, public=True); p.opt["later"] = ["o"]
    if by == "bare": p.open("x", "F", 3, [(None, u, u, None)])
    if by == "loose": p.out(p.loose("o", "F", 2, [(None, u, None, p.U("F"))], four, 4))
    return p


@rule
def slow(ctx, how):
    """A wire takes its slice in round 2, though it is a source or no place gives it. A value u opens from four senders in round 3."""
    p = Prog(ctx.pf); ring = dict(late="E", back="R").get(how, "F"); u = p.out(p.wire("u", ring, "kept" if how == "kept" else "drawn", 2 if how in ("drawn", "kept") else 1))
    if how == "mixed": p.out(p.wire("b", "F", "mixed", 2, row=[(1, p.wire("c", "F", "col", owner=0))]))
    if how in ("late", "back"): p.out(p.wire("b", ring, how, 2))
    p.open("o", ring, 3, [(None, u, None, p.U(ring))], panel=(0, 1, 2, 3))
    return p


@rule
def other_ring(ctx):
    """The new wire of a kept place on bits lies over the integers modulo 16."""
    p = Prog(ctx.pf); at = p.take("E", ("bundle", "gate")); p.keep(p.wire("x", "R", "kept", 2, at=at, part=0), "E", 2, [(None, p.held("bits", ctx), None, None)], at=at)
    return p


@rule
def noted(ctx, how, r1):
    """A tie whose side reads a note of round 4 as a factor, or a list of round 4 in a sum that the program counts to round 1. The number at value 2 is 1, and no side reads this value."""
    p = Prog(ctx.pf); p.opt["r1"] = r1; zb = p.out(p.chosen("zb", "E", 0, lambda env: sel([1], 8)))
    if how == "factor": p.note("n", 4, 0, zero()); side = (("view", "n", 0, 1), p.chosen("x", "F", 0, lambda env: np.array([1, 1])))
    else: side = (None, p.add("x", [(1, p.listed("n", "F", 4, 0, zero()))])); p.w["x"]["rnd"] = 1
    p.tie([(0, [zb], [1], 1)], {0: [side]}, np.zeros(8, np.int64))
    return idle(p)


@rule
def inputs(ctx, how):
    """A hidden value a of party 3 enters as a list."""
    p = Prog(ctx.pf); a = p.out(p.owned("a", "F", 3)); own = lambda env: env["a"]
    mask = dict(chosen=lambda: p.chosen("m", "F", 3, zero()), other=lambda: p.owned("m", "F", 3), thin=lambda: p.owned("m", "F", 3, dom="equal")).get(how, lambda: None)()
    if how == "late": mask = p.chosen("m", "F", 3, zero(), unsliced=True)
    if how in ("nu", "called link"): mask = p.owned(("nu", 3), "F", 3); p.tie([(3, [p.chosen("zb", "E", 3, zero(8))], [1], 1)], {}, np.zeros(8, np.int64))
    if how == "called link": p.listed("x", "F", 2, 3, own, [a], mask, link=True); return idle(p)      # the program calls the new wire a wire of the link
    if how == "rows": p.listed("x", "F", 2, 3, lambda env: env["a"] * [[1], [2]] % Q, [a], p.owned("m", "F", 3), n=2); return idle(p)      # two rows of values on a mask of one word
    p.out(p.listed("x", "F", 2, 3, own, [a], mask, dict(thin=[0, 0], twin=[0]).get(how), how == "late", **(dict(dom="equal") if how == "thin" else {})), {0: 0, 1: 1}); m = p.w["x"]["mask"]
    if how == "other": p.listed("y", "F", 2, 3, zero(), mask=m, pos=[0, 1], into="x")
    if how == "under": p.listed("y", "F", 2, 3, zero(), mask=p.owned("k", "F", 3), pos=[0, 1], into="x")      # the list leaves under the mask of the wire that takes it
    if how == "twin": p.listed("y", "F", 2, 3, lambda env: env["a"][:, 1:], [a], m, [1])
    if how == "input": p.open("o", "F", 3, [(None, p.chosen("y", "F", 3, lambda env: env[m], [m]), None, None)])
    if how == "column":      # the program calls the column a wire of the link
        cols = [p.wire("y", "F", "col", owner=3, fn=lambda env: env[m], reads=[m], link=True), p.wire("z", "F", "col", owner=0, fn=zero(), reads=())]
        p.open("o", "F", 3, [(None, p.wire("row", "F", "mixed", row=[(1, y) for y in cols]), None, None)])
    if how == "note": p.note("o", 3, 3, lambda env: env[m], [m])
    if how == "out": p.out(m, {2: 0, 3: 1})
    if how == "equal": p.out(p.listed("y", "F", 2, 0, zero(1), dom="equal"))
    if how == "free": p.out(p.listed("y", "F", 2, 0, zero(), mask=p.owned("k", "F", 0), pos=[0, 1], dom="equal"))
    return idle(p)


@rule
def quotients(ctx):
    """A list of party 3 names the wire of its quotients as its new wire and names no mask, so it leaves under a mask of the link."""
    p = Prog(ctx.pf); a = p.out(p.owned("a", "E", 3)); p.tie([(3, [p.chosen("zb", "E", 3, zero(8))], [1], 1)], {}, np.zeros(8, np.int64))
    p.place("list", "x", "E", 4, owner=3, fn=lambda env: env["a"], reads=[a], mask=None, new=[("k", 3)], pos=list(range(8)))
    return idle(p)


@rule
def guess(ctx, how="claim"):
    """A claim or a number of party 0 on a drawn or carried bit, or a claim on a bit that the program calls its own."""
    p = Prog(ctx.pf); a = p.out(p.held("a", ctx) if ctx.body["wires"] else p.listed("a", "E", 2, 3, fresh(8, 2)) if how == "called, listed" else p.drawn("a", "E", dom="equal" if how == "nobody" else "lanes"))
    if how[:6] == "called": p.w[a]["owner"] = 0
    if how == "nobody": p.claim("E", [(None, a, None, p.U("E", 0))], 1); return idle(p)      # the claim names no party, and the wire has no owner
    if how == "number": p.tie([(0, [p.keep("z", "E", 2, [(sel([0], 8), a, None, None)])], [1], 1)], {}, sel([0], 8)); return p
    if how in ("whole", "lanes"): p.out(p.keep("z", "E", 2, [(None, a, p.out(p.drawn("w", "E", dom=how)), None)])); return p
    if how == "factor": p.out(p.keep("z", "E", 2, [(sel([0, 4], 8), a, p.out(p.drawn("w", "E")), None)])); return p      # a product times the public wire of lane 1
    if how == "public": p.out(p.keep("z", "E", 2, [(sel([0, 4], 8), p.out(p.drawn("w", "E", dom="whole")), None, None)])); return p      # a whole wire times this public wire
    p.claim("E", [(None, a, None, p.U("E", 0)), (None, p.chosen("b", "E", 0, lambda env: np.ones(8, np.int64)), None, p.U("E", 0))], by=0)
    return idle(p)


@rule
def scale(ctx, how=None):
    """A value opens toward party 3, which lists its product with a hidden value."""
    p = Prog(ctx.pf); a = p.out(p.owned("a", "F", 3)); p.open("c", "F", 3, [(None, p.out(p.drawn("u", "F")), None, None)], to=3)
    p.out(p.listed("x", "F", 4, 3, lambda env: env["a"] * (env["priv", "c"] == 1 if how in ("note", "chain", "longer") else env["priv", "c"]) % Q, [a, ("priv", "c")]))
    if how in ("chain", "longer"): p.listed("y", "F", 5, 3, lambda env: env["x"], ["x"]); p.listed("z", "F", 6, 3, lambda env: env["y"], ["y"])
    if how in ("note", "chain", "longer"): x = dict(note="x", chain="y", longer="z")[how]; p.note("n", 7, 3, lambda env: env[x], [x])
    if how == "factor": p.out(p.keep("y", "F", 4, [(("view", "c", 0, 1), a, None, None)]))
    return p


@rule
def digit(ctx, late=True):
    """An input of party 3 takes the high digits of a public reply."""
    p = Prog(ctx.pf); p.open("o", "F", 3, [(None, p.out(p.drawn("u", "F")), None, None)])
    p.out(p.listed("x", "F", 4, 3, lambda env: env["view", "o"] // 1024, [("view", "o")], late=late))
    return p


@rule
def aside(ctx):
    """A place by values on the second slot of a single wire."""
    p = Prog(ctx.pf); p.open("o", "F", 3, [(None, p.out(p.drawn("u", "F", single=True)), None, p.U("F", 1))], panel=ALL)
    return p


@rule
def steep(ctx, both=False):
    """Keeps one bit of a lasting wire times a wire of a cheater, times the public wire that is 1 in slot 1 and 0 in slot 2. The form has degree 7 among 7 holders. With 1 in both slots it has degree 6."""
    p = Prog(ctx.pf); p.out(p.keep("z", "E", 2, [(sel(range(8 if both else 4), 8), p.held("k", ctx), p.chosen("y", "E", 0, lambda env: np.ones(8, np.int64)), None)], aim="copy"))
    return p


@rule
def back(ctx):
    """Two copies of drawn wires, kept in the last round."""
    p = Prog(ctx.pf)
    for i in "12": p.out(p.keep("r" + i, "F", 2, [(None, p.out(p.drawn("u" + i, "F")), None, None)]))
    return p


@rule
def both(ctx):
    """Two places by values in one round, on slot 1 of two wires."""
    p = Prog(ctx.pf)
    for x in "uv": p.open("o" + x, "F", 3, [(None, p.out(p.drawn(x, "F")), None, p.U("F", 0))], panel=ALL)
    return p


def larger(x):
    B = x + (x >> 10) + 12
    while B - (B >> 10) > x or B >> 23: B -= 1
    return B


@rule
def lines(ctx, dealers=(2, 3, 4), rnd=1, opt=()):
    """Rows of a mixed source in four lanes, and the bits of each column, with one tie for each value."""
    p = Prog(ctx.pf); p.opt.update(opt); rows, numbers = {}, []
    cols = [p.mixed(("xi", b), "F", [[1] * len(dealers)], dealers) for b in range(4)]
    for i, j in enumerate(dealers):
        xi = [c[1][i] for c in cols]; fn = lambda u, xi=xi: lambda env: np.array([larger(int(v)) >> u & 1 for v in np.stack([env[x][0] for x in xi], 1).ravel()])
        bits = [p.chosen(("bit", j, u), "E", j, fn(u), xi) if rnd == 1 else p.listed(("bit", j, u), "E", rnd, j, fn(u), xi, late=True) for u in range(23)]
        numbers.append((j, bits, GAMMA, 1)); [p.out(x) for x in bits]
        if "nu out" in opt: p.out(("nu", j), {(j, 0): 0, (j, 1): 1})
    p.tie(numbers, {b: [(None, p.out(cols[b][0][0]))] for b in range(4)})
    return p


def small_mix(xs, ys):
    """[I | V] over GF(8), as zeros and ones."""
    mul = lambda a, b: reduce(lambda s, i: s ^ (reduce(lambda x, _: x << 1 ^ (11 if x & 4 else 0), range(i), a) if b >> i & 1 else 0), range(3), 0)
    cell = lambda x: (lambda v: np.array([[mul(v, 1 << c) >> t & 1 for c in range(3)] for t in range(3)]))(next(y for y in range(8) if mul(x, y) == 1))
    return np.c_[I(3 * len(xs)), np.block([[cell(i ^ j) for j in ys] for i in xs])]


@rule
def dither(ctx, xs=(0, 1, 2), ys=(3, 4), cut=None):
    """Five signers own numbers modulo 16, and add their parts of row 1 to a sum."""
    p = Prog(ctx.pf); E_ = small_mix(xs, ys)[:cut]; out, cols = p.mixed("u", "R", E_, range(5), n=3); p.more.append((xs, ys)); [p.out(x) for x in out]
    p.sum("J", 2, tuple(range(5)), lambda env: sum(int(E_[0, 3 * env["j"] + t]) * env["u", env["j"], t][0, :1] for t in range(3)), cols)
    return p


@rule
def tag(ctx, keys=("k1", "k2"), how=None):
    """A tag on two values. The second key may stand under another name or as the other factor, or one term may read both slots."""
    p = Prog(ctx.pf); w = p.out(p.drawn("w", "F")); (a, b), U = [p.held(k, ctx) for k in keys], p.U("F")
    terms = [(None, a, w, U[:1] + U[1:])] if how == "joined" else [(None, a, w, U[:1]), (None, *dict(turned=(w, b), named=(p.add("again", [(1, b)]), w)).get(how, (b, w)), U[1:])]
    p.out(p.keep("tag", "F", 2, terms, panel=ALL, single=True))
    return p


@rule
def keygen(ctx):
    """A square that opens and gives no bit, a value rho that opens, a sum t after it, and the key in three shapes."""
    p = Prog(ctx.pf); a = p.drawn("a", "F"); p.out(p.chosen("s", "F", 3, fresh(2))); p.add("key", [(1, a), (1, "s")])
    p.open("sq", "F", 3, [(None, a, a, None)]); p.open("rho", "F", 4, [(None, p.drawn("r", "F"), None, None)]); p.open("t", "F", 5, [(("view", "rho", 0, 1), "key", None, None), (None, p.drawn("e", "F"), None, None)])
    p.keep("single", "F", 3, [(None, "key", None, None)], aim="cut"); p.keep("equal", "F", 3, [(None, "key", None, p.U("F", 0))], panel=ALL, public=True, dom="equal")
    for x in ("key", ("single", 0), "equal", "e"): p.out(x)
    return p
