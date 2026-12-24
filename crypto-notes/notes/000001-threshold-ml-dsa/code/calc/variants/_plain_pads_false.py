"""Plays on Verify, claims, erasure and the coin (Tables B and D) for plain_pads_inputs.py."""
from _plain_pads_plays import *


def rels(P): return relations(P["C"], P["T2"], P["entry"], P["O"], P["st"]["c"], P["more"].get("skip", 0))
def masked(net, P): return tree(net, P["C"], P["seed"], mask_label(net, P["ek"], P["st"]), mask=True)
def kernel(X, p): return glue([solve(X[:, :-1], val(-X[:, -1:], p), p), val([[1]], p)], 0)
def shift(P, f=0): P["st"]["c"].update({k: [v + (i == f) for i, v in enumerate(c)] for k, c in P["st"]["c"].items()})


def fitted(net, P, name, w, U, mask, pts):
    """Columns of one tree at the points, changed so that mask and combination give U."""
    C, R = P["C"], rels(P)[0]
    p, m, _ = C.fields[0]
    words = {k: t.at(0, pts) for k, t in P["trees"].items()}
    gap = (U[0] @ C.head[0][:, pts]) - mask.at(0, pts) - combine(net, C, w, 0, words, R, pts)
    nil = {k: (terms, 0 * c.bare()) for k, (terms, c) in R.items()}
    unit = [combine(net, C, w, 0, {k: val(np.eye(len(v.x))[:, [r] * len(pts)] * (k == name), p) for k, v in words.items()}, nil, pts).x for r in range(m)]
    return words[name] + glue([solve(np.stack([u[:, i] for u in unit], 1), gap[:, [i]], p) for i in range(len(pts))], 1)


def cheat(how, coin=None):
    """A prover for false offsets toward all places outside the base."""
    def run(net, P):
        C = P["C"]
        if how == "offsets":
            w = challenge(net, P["st"], masked(net, P).root)
            P["st"]["c"].update({k: [c[0] + kernel(chi(C, w, 0, ("rel", k), C.fields[0][1]), C.fields[0][0]).x] for k, c in P["st"]["c"].items()})
            return prove(net, P)
        if how == "count":
            P["st"]["c"].clear()
            return prove(net, P)
        shift(P, how == "field")
        mask = masked(net, P)
        w = challenge(net, P["st"], mask.root)
        U = poly_U(net, C, w, P["trees"], rels(P), mask)
        if how == "degree":
            return prove(net, P, poly_U(net, C, w, P["trees"], rels(P), mask, list(range(C.n))))
        if how == "J":
            P["more"]["J"] = list(range(C.t))
            return prove(net, P, U, P["more"]["J"])
        if how == "mask":
            every = list(range(C.n))
            P["mask"] = Tree(C, mask.label, mask.salts, words=[U[0] @ C.head[0] - poly_U(net, C, w, P["trees"], rels(P), mask, every)[0] + mask.at(0, every)])
            return prove(net, P, U)
        if how in ("U", "coin"):
            J = pick_J(net, C, w, U, coin and coin())
            pts = J + [a for a in range(C.n) if a not in J][:C.kap - C.t]
            U = [poly_U(net, C, w, P["trees"], rels(P), mask, pts)[0] @ lagrange(np.array(pts) + 1, range(1, C.kap + 1), C.fields[0][0])]
        out = prove(net, P, U)
        J = pick_J(net, C, w, U, None)
        if how in ("columns", "empty"):
            name = ("plus", 0) if how == "columns" else ("pad", 1)
            out["open"][name]["cols"] = [fitted(net, P, name, w, U, mask, J)]
        if how == "field":
            out["mopen"] = mask.open(J)
        return out
    return run


def false_deal(net, how):
    """Place 1 of the old committee posts first, with false offsets or a false share."""
    g = G(net, bad=(1,), spec=TWO if how == "field" else SMALL)
    x, b, C = g.old[1], g.make("b", True), code(g.spec)
    x.lie = dict(prove=cheat(how))
    if how == "empty":
        b.lie, x.lie["tree"] = dict(empty={1}), {1: tree(net, C, bytes(32), "any")}
    ps = ([g.enrol(b)] if how == "empty" else []) + g.cands(4 - (how == "empty"))
    if how == "entry":
        t = tree(net, C, bytes(32), "own")
        x.lie = dict(share=t.pad(), owns=[t], entry=dict(roots=[dict(mu=[1], label="own", root=t.root, rows=[3])], off=C.zero()))
        x.lie["prove"] = lambda net, P: P["more"].update(entry=P["entry"]) or prove(net, P)
    return bool(g.move(ps)) and g.lost()


def built_ahead(net):
    """A corrupt pair builds the tree of its pad after the weights, and enrols only then."""
    g = G(net, bad=(1,))
    x, b, C, got = g.old[1], g.make("b", True), code(g.spec), {}
    ps = [g.enrol(b, final=False)] + g.cands(3)
    any_tree = tree(net, C, bytes(32), "any")

    def first(net, P):
        shift(P)
        mask = masked(net, P)
        w = challenge(net, P["st"], mask.root)
        got["U"] = poly_U(net, C, w, P["trees"], rels(P), mask)
        got["word"] = fitted(net, P, ("pad", 1), w, got["U"], mask, list(range(C.n)))
        return prove(net, P)
    x.lie = dict(desc=g.desc(1, ps), prove=first, tree={1: any_tree})
    x.deal(view=g.board + [b.post])
    x.disk["hold"]["note"] = None
    t = Tree(C, tree_label(net, b.post, 1, 1), any_tree.salts, any_tree.tables, [got["word"]])
    b.lie = dict(trees={(0, 1): t.root})
    g.enrol(b)
    x.lie = dict(tree={1: t}, prove=lambda net, P: shift(P) or prove(net, P, got["U"]))
    return bool(g.move(ps)) and g.lost()


def later(net, how):
    """A naming is dropped, and place 1 deals a false share under the next one."""
    g = G(net, bad=(1, 2) if how == "other" else (1,))
    x, C, ps, got = g.old[1], code(g.spec), g.cands(), {}
    share = x.disk["hold"]["share"]
    label = lambda j: plus_label(net, g.old[j].ek, g.src["name"], j, 1)
    if how == "invalid":
        got["v"] = plus(share)
        x.lie = dict(plus=got["v"])
    if how == "successor":
        def fit(net, P):
            w = challenge(net, P["st"], masked(net, P).root)
            got["v"] = [share[0] + kernel(chi(C, w, 0, ("rel", 0), 3), PRIME).x]
            P["trees"]["plus", 0] = tree(net, C, P["seed"], label(1), got["v"])
            P["st"]["plus"] = P["trees"]["plus", 0].root
            return prove(net, P)
        x.lie = dict(prove=fit)
    j = 2 if how == "other" else 1
    g.drop(ps, 1, [j])
    got.setdefault("v", g.old[j].disk["hold"]["share"])
    note = g.old[j].disk["hold"]["note"]
    x.lie = dict(share=got["v"], own=tree(net, C, g.old[j].disk["seed"], label(j), got["v"]), again=True, ptr=dict(h=note["h"], label=label(j), plus=note["plus"]))
    return bool(g.move(ps, 2)) and g.lost()


def higher(net):
    """A cheater points to a deal of its own under a higher number, on a naming that was dropped before."""
    g = G(net, bad=(1,))
    x, ps = g.old[1], g.cands(orders=(1, 2, 3))
    d = g.approve(g.desc(1, ps))
    g.drop(ps, 2, [1])
    x.lie = dict(desc=d, again=True)
    g.deals([1])
    x.lie = {}
    return not g.move(ps, 3) or not g.whole()


def stalled(net):
    """A naming is dropped, place 4 is silent, and the others deal again."""
    g = G(net)
    ps = g.cands()
    g.drop(ps, 1, [1, 2])
    return not g.move(ps, 2, by=[1, 2, 3])


def nu_rows(net):
    """After a key generation a cheater deals other rows of its first tree."""
    g = G(net, bad=(1,), start=False)
    g.generate()
    x = g.old[1]
    x.lie = dict(share=[v[1:4] for v in x.disk["hold"]["rows"]], prove=lambda net, P: P["more"].update(skip=1) or prove(net, P))
    return bool(g.move(g.cands())) and g.lost()


def all_open(net):
    g = G(net, bad=(1, 2))
    g.old[1].lie = g.old[2].lie = dict(open={1, 2, 3, 4})
    g.move(g.cands(bad=(1, 2)))
    return g.fixed() > 0


def complaint(net):
    """A cheater puts an honest place into its open set."""
    g = G(net, bad=(1,))
    g.old[1].lie = dict(open={4})
    return bool(g.move(g.cands())) and g.false()


def given(net):
    g = G(net)
    ps = g.cands()
    g.approve(g.desc(1, ps))
    g.deals()
    out = g.out()
    e = [dict(x, off=plus(x["off"])) for x in out["rec"]["entries"]]
    new = g.wake(ps[0], given=dict(out["rec"], entries=e))
    g.turn(ps, asleep=(1,))
    g.old[1] = new
    return g.false()


def late_read(net, who, times=1, start=True, count=False):
    """One read after an erasure, beside T - 1 corrupt places. The old place that is read has dealt once, or also on namings that were dropped. Its first record comes from a dealer or from a key generation."""
    g = G(net, bad=(3, 4) if who in ("old", "left", "coins") else (), start=start)
    start or g.generate()
    if who in ("left", "coins"):
        ps = g.cands(6, bad=(1, 2))
        g.drop(ps[:4], 1, [1])
        g.move([ps[4], ps[5], ps[3], ps[2] if who == "coins" else None], 2)
        g.wake(ps[2], src=g.past)
        ps[2].read()
        return g.falls()
    ps = g.cands(bad=(3, 4) if who == "new" else (), orders=range(1, times + 2))
    for o in range(1, times):
        g.drop(ps, o, [1])
    g.move(ps, times)
    if who == "new":
        g.move(g.cands(orders=(3,)), 3)
    g.gone[1].read()
    return gain(g, count)


def second_claim(net, times=4, count=False):
    """A new place deals on a naming that is dropped, claims again from its kept candidate, and deals again."""
    g = G(net)
    ps = g.cands(bad=(3, 4))
    g.move(ps)
    qs = g.cands(orders=range(3, 3 + times))
    for o in range(3, 3 + times):
        g.drop(qs, o, [1])
        g.wake(ps[0], src=g.past)
    return gain(g, count)


def early(net, how):
    """Old places erase on deals for a dropped naming, or on the output of a committee that the adversary made up."""
    g = G(net, bad=(4,))
    xs, ys = g.cands(orders=(1,)), g.cands(orders=(2,))
    if how == "dropped":
        d = g.desc(1, xs)
        g.drop(xs, 1, [1, 2])
        g.approve(g.desc(2, ys))
        g.old[4].lie = dict(desc=d)
        g.deals([4])
        [g.old[j].erase(view=g.board) for j in g.good]
    else:
        z = G(net, bad=(1, 2, 3, 4), key=[v.bare() * 0 for v in g.key])
        z.approve(z.desc(1, z.cands()))
        z.deals()
        [g.old[j].erase(view=z.board, src=z.src) for j in g.good]
    return not g.points() and not g.out()


def made_up(net):
    """A named candidate is shown the output of a committee that the adversary made up."""
    g = G(net)
    ps, z = g.cands(), G(net, bad=(1, 2, 3, 4), key=[v.bare() * 0 for v in g.key])
    z.approve(z.desc(1, z.cands()))
    z.deals()
    z.wake(ps[0])
    new = g.move(ps)
    return bool(new) and 1 not in new


def late_start(net):
    g = G(net, bad=(3, 4))
    d = g.desc(1, g.cands(), source=Hh("a false name"))
    return g.make("r", False).start(K=g.K, name=d["source"], items=[g.old[j].approve(desc=d, view=g.board) for j in (3, 4, 4)]) == d["source"]


def late_nu(net):
    g = G(net, bad=(3, 4), start=False)
    g.generate()
    g.move(g.cands())
    g.gone[1].read()
    return g.fixed() > 0


def empty_K(net):
    """An honest candidate enrols for a committee in which three places have no keys, and is named beside two corrupt ones. No old place is corrupt, so the key needs three open subshares."""
    g = G(net)
    x, ps = g.enrol(g.make("x", False), K=dict(g.K, keys=[None] * 3 + g.K["keys"][3:])), g.cands(bad=(1, 2))
    return leak(net, g, ps[:2] + [x if x.post else ps[2], ps[3]])


def coin_first(net):
    """A cheater waits for a coin of this resharing, and fits U to its columns."""
    g = G(net, bad=(1,), coin=True)
    ps = g.cands()
    g.approve(g.desc(1, ps))
    g.deals([2])
    value = next(it["value"] for it in g.board if it["kind"] == "coin")
    g.old[1].lie = dict(prove=cheat("coin", lambda: value))
    g.deals([1, 3])
    return bool(g.turn(ps)) and g.lost()


def late_U(net):
    """A cheater reads the coin of its first post, and sends in its second post another U, which fits the columns."""
    g = G(net, bad=(1,), coin=True)
    ps, x = g.cands(), g.old[1]
    g.approve(g.desc(1, ps))
    x.lie = dict(prove=cheat("plain"))
    it = g.post(x.deal(view=g.board))
    h, coin, P = Hh("head", it["head"]), net.rng.bytes(32), x.proof
    g.post(dict(kind="coin", post=h, value=coin))
    C, mask = P["C"], P["mask"]
    w, J = challenge(net, P["st"], mask.root), pick_J(net, C, None, None, coin)
    pts = J + [a for a in range(C.n) if a not in J][:C.kap - C.t]
    U = [poly_U(net, C, w, P["trees"], rels(P), mask, pts)[0] @ lagrange(np.array(pts) + 1, range(1, C.kap + 1), C.fields[0][0])]
    op = dict(open={k: t.open(J) for k, t in P["trees"].items()}, mopen=mask.open(J, False), U=U)
    g.post(dict(kind="second", head=it["head"], rest=op, more=Hh("rest", op), sig=net.sign(x.disk["sk"], "second", h, Hh("rest", op))))
    g.deals([2, 3, 4])
    return bool(g.turn(ps)) and g.lost()


def near(net, P, fits, cap):
    """Polynomials U through kappa columns of the false word, until one fits."""
    C, mask = P["C"], masked(net, P)
    w = challenge(net, P["st"], mask.root)
    word = poly_U(net, C, w, P["trees"], rels(P), mask, list(range(C.n)))[0].bare()
    for _ in range(cap):
        pts = sorted(int(a) for a in net.rng.choice(C.n, C.kap, replace=False))
        U = [word[:, pts] @ lagrange(np.array(pts) + 1, range(1, C.kap + 1), word.p)]
        if fits(w, U, set(pts)):
            break
    return U


def grind(net):
    """A cheater posts first posts before the approval, reads their coins, and posts the lucky one again. The code is a loose one, and only the lucky try is put on the board."""
    g = G(net, bad=(1,), coin=True, spec=LOOSE)
    ps, x, got = g.cands(), g.old[1], {}
    d = g.desc(1, ps)
    x.lie = dict(desc=d, prove=cheat("plain"))
    it = x.deal(view=g.board)

    def lucky(w, U, pts):
        rest = dict(it["rest"], U=U)
        got.update(rest=rest, head=dict(it["head"], rest=Hh("rest", rest)), coin=net.rng.bytes(32))
        return set(pick_J(net, x.proof["C"], None, None, got["coin"])) <= pts
    near(net, x.proof, lucky, 40000)
    h = Hh("head", got["head"])
    first = dict(kind="first", head=got["head"], rest=got["rest"], sig=net.sign(x.disk["sk"], "first", h, None))
    g.board += [first, dict(kind="coin", post=h, value=got["coin"])]
    g.approve(d)
    g.board += [first, dict(kind="coin", post=h, value=net.rng.bytes(32))]
    J = pick_J(net, x.proof["C"], None, None, got["coin"])
    op = dict(open={k: t.open(J) for k, t in x.proof["trees"].items()}, mopen=x.proof["mask"].open(J, False))
    g.board.append(dict(kind="second", head=got["head"], rest=op, more=Hh("rest", op), sig=net.sign(x.disk["sk"], "second", h, Hh("rest", op))))
    g.deals([2, 3, 4])
    return bool(g.turn(ps)) and g.lost()


def weak_code(net):
    """Outside the premise on the code: T corrupt old places, and candidates with the true name that are told t = 1."""
    g, weak = G(net, bad=(1, 2, 3)), (SMALL[0], 9, 1, 112, 11)
    for j in (1, 2, 3):
        H = g.old[j].disk["hold"]
        fit = lambda net, P: shift(P) or prove(net, P, near(net, P, lambda w, U, pts: set(pick_J(net, P["C"], w, U, None)) <= pts, 300))
        g.old[j].lie = dict(prove=fit, owns=[tree(net, code(SMALL), H["secrets"][0], H["src"]["rec"]["entries"][j - 1]["roots"][0]["label"])])
        H["src"] = dict(H["src"], code=weak)
    g.spec, g.src = weak, dict(g.src, code=weak)
    ps = g.cands()
    g.approve(g.desc(1, ps), [1, 2, 3])
    g.deals([1, 2, 3])
    return bool(g.turn(ps, erase=False)) and g.lost()


def two_shift(net, zero=False):
    """Outside the premise of Lemma 0: two cheaters at 3 of 4 shift the first record."""
    g = G(net, bad=(3, 4), start=False, zero=zero)
    shifted(g, {3: 2, 4: 6})
    return g.finish(g.roots) and bool(g.move(g.cands(), by=[3, 4, 1])) and g.lost()


def two_coins(net, times=3, count=False):
    """A dealer is shown another coin on each side of a fork."""
    g = G(net, bad=(3, 4), coin=True)
    g.move(g.cands(bad=(3, 4)))
    g.approve(g.desc(3, g.cands(orders=(3,))))
    it = g.deals([1], final=False)[0]
    for _ in range(times):
        net.show(g.old[1].answer(view=g.board + [it, dict(kind="coin", post=Hh("head", it["head"]), value=net.rng.bytes(32))]))
    return gain(g, count)
