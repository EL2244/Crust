"""The programs that the profiles of large_forms_inputs.py give. Some break one test of Table B, as the rule of a faulty profile would.
"""
from _forms_hub import *

ROOT = {x * x % P: x for x in range(P // 2, -1, -1)}
sel = lambda at, n=2: np.array([int(v in at) for v in range(n)])
def rule(fn): RULES[fn.__name__] = fn; return fn


@rule
def make(ctx, kind="drawn"):
    """A wire with an address for each slot and lane, also if it is whole. The kind "bare" gives no address."""
    p = Prog()
    if kind == "late": p.late("w", "F", 2, 3, lambda env: env["a"], [p.owned("a", "F", 3)])
    else: p.drawn("w", "E" if kind in ("whole", "owner") else "F", dom="lanes" if kind != "whole" else "whole")
    p.keep("idle", "F", 2, [(None, p.drawn("u", "F"), None)])
    p.out("w", {v: v for v in range(G(p.w["w"]["ring"]).V * (kind != "bare"))}, owner={"late": 3, "owner": 0}.get(kind))
    return p


@rule
def show(ctx, at=None, by="name", panel=None, again=False, cover=False):
    """Opens the named values of a carried wire."""
    p = Prog(); w = p.carried("w", ctx); r = p.w[w]["ring"]
    c = sel([ctx.pos(a) for a in ctx.body["addrs"]] if at is None else at, G(r).V)
    if by == "choice": p.choice("sel", 3, 2, lambda hub, c=c: c); c = ("view", "sel", 0, 1)
    p.open("o", r, 4, [(c, w, None)], panel=panel)
    if again: p.out(w, {0: 0, 1: 1})
    if cover: p.open("o2", r, 4, [([0, 0], w, None)], at=p.places[-1]["at"])
    return p


@rule
def times(ctx, what="narrow"):
    """Opens a wire times a late input t that selects the named values."""
    p = Prog(); c = sel([ctx.pos(a) for a in ctx.body["addrs"]])
    if what == "lasting": x = p.wire("key", "F", "lasting", rnd=0)
    else: x = p.carried("w", ctx, what != "wide")
    if what == "narrow": x = p.add("sum", "F", [(1, x)])
    if what in ("chosen", "listed", "late"):      # the owner copies the wire
        p.open("o1", "F", 3, [(c, x, None)])
        x = p.chosen("x", "F", 3, lambda env: env["w"][0], ["w"]) if what == "chosen" else getattr(p, what)("x", "F", 2, 3, lambda env: env["w"], ["w"])
    p.open("o", "F", 3, [(None, x, p.late("t", "F", 2, 4, lambda env: c))])
    return p


@rule
def kept_twice(ctx, panels):
    """Keeps the named values of a carried wire by values, once from each panel."""
    p = Prog(); w = p.carried("w", ctx); c = sel([ctx.pos(a) for a in ctx.body["addrs"]])
    for i, panel in enumerate(panels): p.keep("z%d" % i, "F", 2, [(c, w, None)], panel=panel)
    return p


@rule
def select(ctx, by):
    """Keeps a carried wire under new addresses and opens its first value, by a selector t that is chosen or returned. Only t hides the second value."""
    p = Prog(); w = p.carried("w", ctx, False); p.out(p.keep("x", "F", 2, [(None, w, None)]), {0: 0, 1: 1})
    if by == "chosen": p.open("o", "F", 2, [(None, w, p.chosen("t", "F", 3, lambda env: np.array([1, 0])))]); return p
    p.returned("t", "F", 3, lambda hub: np.array([1, 0])); p.claim("F", [(None, "t", None)], [-1, 0], by="e")
    if by == "returned": p.open("o", "F", 4, [(None, w, "t")])
    else: p.open("o", "F", 5, [(None, p.keep("m", "F", 4, [(None, w, "t")], last=True), None)])
    return p


@rule
def use(ctx):
    """Keeps each named value as a hidden output, beside a bare place on zeros."""
    p = Prog(); w = p.carried("w", ctx)
    for i, a in enumerate(ctx.body["addrs"]): p.out(p.keep(("x", i), "F", 2, [(sel([ctx.pos(a)]), w, None)]))
    p.open("o", "F", 3, [(None, ("x", 0), p.late("t", "F", 2, 4, lambda env: np.zeros(2, np.int64)))])
    return p


@rule
def follow(ctx, by):
    """A cheater's late input b in round 2, and a value u that shows in round 3."""
    p = Prog(); p.out(p.late("b", "F", 2, 0, lambda env: np.zeros(2, np.int64)))
    if by == "note": p.note("n", 3, 3, lambda env: env["u"], [p.owned("u", "F", 3)]); p.out("u")
    elif by == "late note": p.late("x", "F", 3, 3, lambda env: np.zeros(2, np.int64)); p.out(p.keep("u", "F", 4, [(None, p.wire("one", "F", "one"), None)], const=("view", ("late note", 3, 3), -1, 1)))
    elif by == "list": p.listed("x", "F", 3, 3, lambda env: np.zeros(2, np.int64)); p.out(p.keep("u", "F", 4, [(None, p.wire("one", "F", "one"), None)], const=("view", "x", -1, 1)))
    else: p.open("o", "F", 3, [(None, p.drawn("u", "F"), None)], panel=by); p.out("u")
    return p


@rule
def masks(ctx, how):
    p = Prog(); a = p.owned("a", "F", 3); p.late("x", "F", 2, 3, lambda env: env["a"], [a]); p.out(a)
    if how == "twice": p.late("y", "F", 2, 3, lambda env: np.zeros(2, np.int64), mask=("mask", "x"))
    else: p.open("o", "F", 3, [(None, p.late("y", "F", 2, 3, lambda env: env["mask", "x"], [("mask", "x")]), None)])
    return p


@rule
def thin(ctx):
    """Two values under a mask with equal slots."""
    p = Prog(); a = p.owned("a", "F", 3); p.late("x", "F", 2, 3, lambda env: env["a"], [a], mask=p.wire("m", "F", "draft", owner=3, dom="equal"))
    p.keep("idle", "F", 2, [(None, p.drawn("u", "F"), None)]); p.out(a)
    return p


@rule
def chosenmask(ctx):
    p = Prog(); a = p.owned("a", "F", 3); p.wire("x", "F", "listed", 2, owner=3, mask=p.chosen("m", "F", 3, lambda env: np.zeros(2, np.int64)))
    p.place("list", "x", "F", 2, owner=3, fn=lambda env: env["a"], reads=[a]); p.keep("idle", "F", 2, [(None, a, None)]); p.out(a)
    return p


@rule
def guess(ctx):
    """A claim of party 0 on a drawn or carried bit and a bit of its own."""
    p = Prog(); a = p.carried("a", ctx, False) if ctx.body["wires"] else p.drawn("a", "E")
    p.claim("E", [(sel([0], 8), a, None), (sel([0], 8), p.late("b", "E", 2, 0, lambda env: np.ones(8, np.int64)), None)], by=0); p.out(a)
    return p


@rule
def listmask(ctx, how):
    """The mask of a public list is read by a form, a chosen wire or an output."""
    p = Prog(); a = p.owned("a", "F", 3); p.listed("x", "F", 3 if how == "same" else 2, 3, lambda env: env["a"], [a]); p.out(a); m = ("mask", "x")
    if how == "out": p.out(m); p.keep("idle", "F", 2, [(None, a, None)])
    else: p.open("o", "F", 3, [(None, p.chosen("y", "F", 3, lambda env: env[m], [m]) if how == "chosen" else m, None)])
    return p


@rule
def wide(ctx):
    """Keeps a whole carried wire and gives it new addresses."""
    p = Prog(); w = p.carried("w", ctx, False); p.out(p.keep("x", p.w[w]["ring"], 2, [(None, w, None)]), {0: 0, 1: 1})
    return p


@rule
def keycopy(ctx):
    """A sealed program keeps a copy of a lasting wire."""
    p = Prog(); p.out(p.keep("x", "F", 2, [(None, p.wire("key", "F", "lasting", rnd=0), None)]), {0: 0, 1: 1})
    return p


@rule
def other(ctx, how):
    p = Prog()
    if how == "choice": p.choice("c", 2, 2, lambda hub: np.array([1, 0])); p.out(p.keep("x", "F", 3, [(("view", "c", 0, 1), p.chosen("y", "F", 3, lambda env: np.array([11, 22])), None)]))
    else: p.out(p.late("x", "F", 2, 3, lambda env: env["y"], [p.chosen("y", "F", 3, lambda env: np.array([11, 0]))])); p.keep("idle", "F", 2, [(None, "y", None)])
    return p


@rule
def scale(ctx):
    p = Prog(); a = p.owned("a", "F", 3); p.open("c", "F", 3, [(None, p.drawn("u", "F"), None)], to=[3, 3])
    p.late("x", "F", 4, 3, lambda env: env["a"] * env["priv", "c"] % Q, [a, ("priv", "c")]); p.out(a); p.out("x")
    return p


@rule
def digit(ctx):
    """A late input of party 3 takes a digit of a public reply."""
    p = Prog(); p.open("o", "F", 3, [(None, p.drawn("u", "F"), None)])
    p.out(p.late("x", "P", 4, 3, lambda env: env["view", "o"] // P % P, [("view", "o")])); p.out("u")
    return p


@rule
def carry(ctx):
    """Party 3 enters the carry of xi + D for a value D under (c), and claims that it is a bit. The claim holds on each D under the modulus."""
    p = Prog(); xi = p.owned("xi", "P", 3); p.open("D", "P", 3, [(None, p.drawn("x", "P"), None), ([-1, -1], xi, None)], to=[3, 3])
    p.late("k", "P", 4, 3, lambda env: (env["xi"][0] + env["priv", "D"]) // P, [xi, ("priv", "D")]); p.claim("P", [(None, "k", "k"), ([-1, -1], "k", None)], by=3); p.out(xi)
    return p


@rule
def lag(ctx, listed=False):
    """One value under (c), whose low digit in base P enters in round 4 and whose second digit enters in round 6. Its third digit enters nowhere."""
    p = Prog(); p.open("c", "F", 3, [(None, p.drawn("u", "F"), None)], to=[3, None])
    p.open("o1", "P", 5, [(None, (p.listed if listed else p.late)("x1", "P", 4, 3, lambda env: env["priv", "c"] % P, [("priv", "c")], dom="equal"), None)])
    p.open("o2", "P", 5, [(None, p.drawn("v", "P", dom="equal"), None)])
    p.out(p.late("x2", "P", 6, 3, lambda env: env["priv", "c"] // P % P, [("priv", "c")], dom="equal")); p.out("v")
    return p


@rule
def gate(ctx, claim="square", rnd=3):
    """Bits from squares, with returned roots and inverses, a choice and a last place."""
    p = Prog(); a = p.drawn("a", "P"); p.open("sq", "P", 3, [(None, a, a)] + [([0, 0], a, None)] * (claim == "factors"), to=[None, None]); c, d = ("view", "zero", 1, -1), ("view", "zero", -1, 1)
    p.choice("zero", 3, 2, lambda hub: (hub.shown["sq"] == 0) * 1)
    root = lambda hub: np.array([ROOT.get(int(x), 0) for x in hub.shown.get("sq", [1, 1])])
    p.returned("root", "P", rnd, root); p.returned("inv", "P", rnd, lambda hub: np.array([pow(int(x), P - 2, P) for x in root(hub)]))
    p.claim("P", [(c, "root", "root"), (d, a, a)] if claim == "square" else [(c, "root", None)] + [([0, 0], a, a)] * (claim == "factors") + [(d, a, None)], by="e"); p.claim("P", [(c, "root", "inv")], d, by="e")
    p.keep("m", "P", 4, [(None, a, "inv")], last=True); p.out("m", {0: 0, 1: 1}, given="zero"); p.out(a)
    return p


@rule
def back(ctx):
    p = Prog()
    for i in "12":
        p.open("c" + i, "F", 3, [(None, p.drawn("u" + i, "F"), None)], to=[None, None]); p.returned("r" + i, "F", 3, lambda hub, i=i: hub.shown["c" + i])
        p.claim("F", [(None, "r" + i, None), ([-1, -1], "u" + i, None)], by="e")
    return p


@rule
def plain(ctx, ring="F", panel=None):
    """Chosen, listed and late inputs of party 3, a late input of party 0, products and an open place."""
    p = Prog(); V = G(ring).V; one = lambda env: np.arange(V) % 2
    a, b = p.drawn("a", ring), p.drawn("b", ring, turn=(5, 6))
    p.chosen("c", ring, 3, one); p.listed("li", ring, 2, 3, one); p.late("la", ring, 2, 3, one); p.late("lb", ring, 2, 0, one)
    p.keep("z1", ring, 2, [(None, a, b)]); p.keep("z2", ring, 2, [(None, a, a)], panel=panel); p.keep("z3", ring, 3, [(None, "lb" if ring == "E" else "z1", a)])
    p.open("o", ring, 3, [(None, b, "c")]); p.claim(ring, [(None, "la", "la"), ([-1] * V, "la", None)], by=3)
    for x in ("a", "b", "c", "li", "la", "lb", "z1", "z2", "z3"): p.out(x)
    return p


@rule
def ties(ctx, dealer=0, rings="P", rnd=1, opt=()):
    """The dealer enters the bits of residues that it owns, in Deal or late."""
    p = Prog(); p.opt.update(opt)
    for r in rings:
        xi = [p.owned(("xi", r, b), r, dealer) for b in range(4)]
        fn = lambda i, r=r: lambda env: np.stack([env["xi", r, b][0] for b in range(4)], 1).ravel() >> i & 1
        bits = [p.chosen(("bit", r, i), "E", dealer, fn(i), xi) if rnd == 1 else p.late(("bit", r, i), "E", rnd, dealer, fn(i), xi) for i in range(SUMS[r][1])]
        p.tie(r, [(dealer, bits)], {b: [(None, xi[b])] for b in range(4)})
        for x in xi + bits + [("nu", dealer, r)] * ("nu out" in opt): p.out(x)
    return p


@rule
def rounding(ctx, side="x"):
    """D = x - xi opens toward party 3, which enters the bits of xi + D late. The tie reads x, or xi and D."""
    p = Prog(); x, xi = p.drawn("x", "P"), p.owned("xi", "P", 3)
    p.open("D", "P", 3, [(None, x, None), ([-1, -1], xi, None)], to=[3, 3])
    bits = [p.late(("bit", i), "E", 4, 3, lambda env, i=i: np.kron((env["xi"][0] + env["priv", "D"]) % P >> i & 1, [1, 0, 0, 0]), [xi, ("priv", "D")]) for i in range(10)]
    p.tie("P", [(3, bits)], {0: [(None, x)] if side == "x" else [(None, xi), (("view", "D", 0, 1), p.wire("one", "P", "one"))]})
    for y in bits + [x]: p.out(y)
    return p
