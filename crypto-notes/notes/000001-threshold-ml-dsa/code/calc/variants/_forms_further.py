"""Further programs for large_forms_inputs.py, with further tests of Tables B and C in proofs/seed-engine-large-forms.md and two options of proofs/seed-engine-large.md:
an input that fills some places of its mask only, and a profile that leaves the points of y out of the chain (row D17).
The network keeps the slices that it carries. The cheaters compute the points of honest holders on their own wires from these slices and their pair keys.
"""
import _forms_hub as FH
import _forms_parties as FA
from _forms_rules import *


def table(s, pr, ctx, base=FA.table_b):
    """The tests on public values and named values, read on all values of the view, and a piece of a mask for each value that is listed or sent by values."""
    base(s, pr, ctx)
    views = [c[1] for _, (c, _, _) in pr.terms() if isinstance(c, tuple)] + [x["const"][1] for x in pr.places + pr.claims + pr.ties if isinstance(x.get("const"), tuple)]
    views += [x[1] for y in pr.places + list(pr.w.values()) for x in y.get("reads", ()) if x[0] == "view"]
    public = [pl["name"] for pl in pr.places if pl["kind"] == "choice" or pl["kind"] == "open" and (pl["to"] == "all" or not s.on("c is private"))]
    met = lambda c, r: {v for part in c[2:] for v in np.flatnonzero((np.zeros(G(r).V, np.int64) + part) % RINGS[r].mod).tolist()}
    size = lambda w: w["n"] * {"equal": 1, "lanes": G(w["ring"]).V, "whole": K * RINGS[w["ring"]].w}[w["dom"]] // (K if w["single"] else 1)
    filled, pieces = {}, {}
    for w in [pr.w[pl["name"]] for pl in pr.places if pl["kind"] == "keep" and pl["panel"]] + [w for w in pr.w.values() if "mask" in w]:
        x = w.get("mask", w.get("at")); pieces[x] = size(pr.w[x] if "mask" in w else w)
        filled.setdefault(x, []).extend(np.flatnonzero(w["fill"]).tolist() if "fill" in w else range(size(w)))
    s.need(public_values_only=all(x in public for x in views),
           named_values=all(met(t[0], pr.w[y]["ring"]) <= ctx.named(y) for _, t in pr.terms() if isinstance(t[0], tuple) for y in pr.parts(t[1]) & pr.narrow),
           a_piece_for_each_value=all(len(set(at)) == len(at) <= pieces[x] for x, at in filled.items()))


class Further(Holder):
    def do(s, name, b, x):
        """An input lists 0 at the places that it does not fill."""
        w = b["pr"].w.get(name, {})
        return super().do(name, b, np.where(w["fill"], x, b["own"][w["mask"]][0]) if "fill" in w else x)

    def send(s, b, rnd):
        """A round that is sent again holds the same bytes. The program lasts as long as the batch and keeps them."""
        out = super().send(b, rnd)
        if s.keeps("one send"): out = vars(b["pr"]).setdefault("said", {}).setdefault(rnd, out); b["sent"] = out["pub"]
        return out

    def check(s, b, done, nxt):
        if nxt == "form": b["before the list"] = b["g"]
        if done == "form" and not s.store["profiles"][b["kid"]].get("points", True): b["g"] = H("chain", b["at"] - 1, b["before the list"], b["view"]["form"]["shown"])
        return super().check(b, done, nxt)

    def close(s, addrs, drop=()):
        """The caller closes an attempt, which frees its bound addresses, and drops others, as in (I1) on cores."""
        for a in addrs: s.mem["addr"][a]["state"] = "free" if s.mem["addr"][a]["state"] == "bound" else s.mem["addr"][a]["state"]
        for a in drop: s.mem["addr"][a]["state"] = "dropped"


FA.table_b, FH.Holder = table, Further


class World(FH.World):
    def __init__(s, net, points=True, **a):
        super().__init__(net, **a); s.handed = {}
        for p in s.p:
            p.store["profiles"][s.kid]["points"] = points
            p.reply, p.peek = s.carry(p.j, p.reply), (lambda v, rid, x, p=p: s.point(p, v, rid, x)) if p.corrupt else None

    def carry(s, j, reply):
        def run(**m):
            s.handed.update({(m["rid"], j, x): v for x, v in m["slices"].items()})
            return reply(**m)
        return run

    def point(s, p, v, rid, x):
        """The point of v on a wire of the cheater p: the stream of their pair key plus the last slice."""
        if v in s.bad: return s.p[v].mem["batches"].get(rid, {"pt": {}})["pt"].get(x)
        pr = p.mem["batches"][rid]["pr"]; label = pr.w[x]["mask"] if pr.w[x]["how"] == "late" else x
        _, r, kind, _, n = next(d for d in pr.deals if d[0] == label); R, who = RINGS[r], system(r, kind, p.j)[2]
        draft = R.rnd((n, int((who == v).sum())), p.key[v], "deal", rid, p.j, r, label).reshape(n, -1, R.w)[:, 0]
        return (draft + np.resize(s.handed.get((rid, v, x), 0), draft.shape)) % R.mod


@rule
def bits(ctx):
    """Bits in lanes, with an address for each slot and lane."""
    p = Prog(); p.out(p.drawn("w", "E"), {v: v for v in range(8)})
    return p


@rule
def halves(ctx):
    """Two late inputs on one mask, each in a slot of its own. The second holds a zero and opens."""
    p = Prog(); a = p.owned("a", "F", 3); p.late("x", "F", 2, 3, lambda env: env["a"], [a], fill=[1, 0]); p.out(a)
    p.open("o", "F", 3, [(None, p.late("y", "F", 2, 3, lambda env: np.zeros(2, np.int64), mask=("mask", "x"), fill=[0, 1]), None)])
    return p


@rule
def thin_half(ctx):
    """A late input fills one slot of a mask with equal slots, and the other slot opens."""
    p = Prog(); a = p.owned("a", "F", 3); p.late("x", "F", 2, 3, lambda env: env["a"], [a], mask=p.wire("m", "F", "draft", owner=3, dom="equal"), fill=[1, 0])
    p.open("o", "F", 3, [([0, 1], "x", None)]); p.out(a)
    return p


@rule
def twins(ctx):
    """Two kept places by values on one drawn mask."""
    p = Prog()
    for x in "ab": p.keep("z" + x, "F", 2, [(None, p.drawn(x, "F"), None)], panel=tuple(range(M))); p.out(x)
    p.w["zb"]["at"] = p.w["za"]["at"]
    return p


@rule
def switch(ctx):
    """Opens the first value of a carried wire times a choice."""
    p = Prog(); p.choice("on", 3, 2, lambda hub: np.array([1, 0])); p.open("o", "F", 4, [(("view", "on", 0, np.array([1, 0])), p.carried("w", ctx), None)])
    return p


@rule
def wide_plain(ctx):
    """The program wide beside a late input, so that it is not sealed."""
    p = wide(ctx); p.late("pad", p.w["w"]["ring"], 2, 4, lambda env: np.zeros(2, np.int64))
    return p


@rule
def zero_times(ctx):
    """A bare place on a kept zero and a hidden output."""
    p = Prog(); a = p.drawn("a", "F"); p.open("o", "F", 3, [(None, p.keep("z", "F", 2, [([0, 0], p.drawn("b", "F"), None)]), a)]); p.out(a)
    return p


@rule
def probe(ctx):
    """Party 0 claims a b = 0 for a drawn or carried bit a and a bit b of its own. Honest code enters b = 0."""
    p = Prog(); a = p.carried("a", ctx, False) if ctx.body["wires"] else p.drawn("a", "E")
    p.claim("E", [(sel([0], 8), a, p.late("b", "E", 2, 0, lambda env: np.zeros(8, np.int64)))], by=0); p.out(a)
    return p


@rule
def ask(ctx, factors):
    """A returned root of a square, and the claim root = a under a choice. Honest code chooses 0. With factors the claim holds the wires of the place, under other factors."""
    p = Prog(); a = p.drawn("a", "P"); p.open("sq", "P", 3, [(None, a, a)] + [([0, 0], a, None)] * factors, to=[None, None]); p.choice("ask", 3, 2, lambda hub: np.zeros(2, np.int64))
    p.returned("root", "P", 3, lambda hub: np.array([ROOT[int(x)] for x in hub.shown["sq"]]))
    p.claim("P", [(("view", "ask", 0, 1), "root", None)] + [([0, 0], a, a)] * factors + [(("view", "ask", 0, -1), a, None)], by="e"); p.out(a)
    return p


@rule
def rename(ctx, how):
    """Gives new addresses to a kept copy of a carried wire, to the wire itself or to its square."""
    p = Prog(); w = p.carried("w", ctx, False); p.late("pad", "F", 2, 4, lambda env: np.zeros(2, np.int64))
    p.out(w if how == "held" else p.keep("v", "F", 2, [(None, w, w if how == "carried square" else None)]), {0: 0, 1: 1})
    return p


@rule
def mask_out(ctx):
    """The mask of a public list is an output with addresses."""
    p = listmask(ctx, "out"); p.out(("mask", "x"), {0: 0, 1: 1})
    return p


@rule
def nu_out(ctx):
    """Two values nu of the link of an honest dealer are an output with addresses."""
    p = ties(ctx, dealer=3); p.out(("nu", 3, "P"), {0: 0, 1: 1})
    return p


@rule
def select_plain(ctx, by):
    """The program select under all tests of Table B. The place stands in round 3, or a last place keeps the product and gives its second value an address."""
    p = Prog(); w = p.carried("w", ctx, False); p.out(p.keep("x", "F", 2, [(None, w, None)]), {0: 0, 1: 1})
    if by == "chosen": p.open("o", "F", 3, [(None, w, p.chosen("t", "F", 3, lambda env: np.array([1, 0])))]); return p
    p.returned("t", "F", 3, lambda hub: np.array([1, 0])); p.claim("F", [(None, "t", None)], [-1, 0], by="e")
    p.out(p.keep("m", "F", 4, [(None, w, "t")], last=True), {2: 1})
    return p


@rule
def names(ctx, how):
    """One pass gives the address 0 to a value and the address 1 to the same value or to its square."""
    p = Prog(); w = p.drawn("w", "F", dom="equal" if how == "equal" else "whole")
    if how == "equal": p.out(w, {0: 0, 1: 1}); return p
    p.out(w, {0: 0}); p.out(p.add("v", "F", [(1, w)]) if how == "outputs" else p.keep("v", "F", 2, [(None, w, w)]), {1: 0})
    return p
