"""A preparer of seed_dealt_wires.py: name, Deal, rounds, echoes, lists and the check. It reads its keys, its memory and messages."""
from functools import reduce

import numpy as np

from _dealt_wires_rings import blocks, count, deal, extract, rings
from _inputs_kit import H, Party, Refused, rising, step, xor

ZERO = bytes(32)
def total(xs): return reduce(xor, xs, ZERO)
def chain(r, g, pub): return H("chain", r, g, pub)
def sized(x, shape, mod=None): return isinstance(x, np.ndarray) and x.dtype.kind == "i" and x.shape == tuple(shape)
def ranged(x, shape, mod): return ((x >= 0) & (x < mod)).all()
def shaped(x, shape, mod): return sized(x, shape) and ranged(x, shape, mod)


class Preparer(Party):
    def __init__(s, net, j, pro, keys, store, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.pro, s.keys, s.store, s.items, s.tries = j, pro, keys, store, dict(store["items"]), {}
        s.E, s.R = rings(pro["d"])
        s.M, s.f, s.mine, s.run, s.passed, s.lie, s.spent = pro["M"], pro["f"], None, None, {}, {}, set()
        s.others, s.all = [l for l in range(s.M) if l != j], range(s.M)

    def form(s, rule):
        """A rule on how all parties form a value. Cheaters follow the form in use."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def must(s, name, test):
        """A test that no play drops."""
        if not s.corrupt and not test():
            raise Refused(name)

    def k(s, *G): return s.keys[frozenset(G)]
    def mac(s, a, b, *label): return H(s.k(a, b), "mac", a, b, label)
    def toward(s, *label): return {v: s.mac(s.j, v, *[x(v) if callable(x) else x for x in label]) for v in s.others}
    def summed(s, x, who, *label): return x == total(s.mac(l, s.j, *[y(l) if callable(y) else y for y in label]) for l in who if l != s.j)
    def panel(s, i, n): return [(i + k) % s.M for k in range(n)]

    def pad(s, who, shape, mod, *label):
        return sum((1 if s.j < l else -1) * s.R.rnd(shape, s.k(s.j, l), *label) for l in who if l != s.j) % mod

    @step()
    def salt(s):
        s.mine = s.fresh()
        return s.mine

    @step("kind", "count", "carried", "salts", "factors?")
    def request(s, kind, count, carried, salts, factors=None):
        s.need(own_salt=s.mine is not None and len(salts) == s.M and salts[s.j] == s.mine)
        if any(n not in s.items for n, _ in carried):
            raise Refused("not held")
        want = ["older"] + (["block"] if kind == "again" else [])
        s.must("kinds", lambda: [s.items[n]["kind"] for n, _ in carried] == want and all(sorted(a) == sorted(s.items[n]["wires"]) for n, a in carried))
        s.need(digit_in_an_address=lambda: all(list(a) == list(s.items[n]["wires"]) for n, a in carried))
        s.mine, s.req, s.told = None if s.keeps("end of the salt") else s.mine, (kind, count, carried), factors
        s.rid = s.g = H("name", kind, count, carried, salts)
        s.run, s.r = s.batch(), 1
        return next(s.run)

    @step("r", "pub", "priv")
    def reply(s, r, pub, priv):
        if s.run is None:
            raise Refused("closed")
        try:
            s.need(order=r == s.r)
            s.r += 1
            return s.run.send((pub, priv))
        except StopIteration:
            s.run = None
            return "pass"
        except Refused:
            s.run = None
            for n, _ in s.req[2]:
                s.items.pop(n, None)
            raise

    # Deal

    def layout(s, src, p):
        name, R, dom, n, owner = src
        D = deal(R, s.M, s.f, s.pro["g"], p, owner is None)
        return D, count(D, n, 1 if owner is not None else s.M - s.f), lambda B, m: R.rnd((m, 5), s.k(p, *B), "deal", s.rid, p, R.name, name)

    def deal(s):
        out, s.own, s.val, s.listed = {}, {}, {}, {v: {} for v in s.all}
        for src in s.src:
            name, R, dom, n, owner = src
            if owner in (None, s.j):
                D, m, w = s.layout(src, s.j)
                pt, val = D.whole(m, lambda B: w(B, m))
                L, off = D.listed(m, lambda B: w(B, m)), val @ R.off[dom] % R.mod
                out[name], s.own[name] = (L, off), pt
                if owner == s.j:
                    s.val[name], s.own[name] = ((val - off) % R.mod)[:n], (pt - off) % R.mod
                    for v in s.others:
                        s.listed[v][name] = ((D.cutter(v, L) + off) % R.mod)[:n]
        return out

    def takes(s, src, v):
        """Where v subtracts a coordinate of a list, and so takes a whole element as its slice. Elsewhere it takes a part off the domain."""
        name, R, dom, n, owner = src
        out = np.full(n, owner is None and dom != "all" and not s.form("groups of five"))
        for p in s.all if owner is None else [owner]:
            D, m, _ = s.layout(src, p)
            if v in D.U:
                out |= np.resize(np.repeat([D.U.index(v) not in J for J in D.polys], m), n)
        return out

    def points(s, slices):
        for src in s.src:
            name, R, dom, n, owner = src
            if name not in slices:
                continue
            s.must("form of slices", lambda: shaped(slices[name], (n, 5), R.mod) and (slices[name] @ R.off[dom] % R.mod == slices[name])[~s.takes(src, s.j)].all())
            def draft(p):
                D, m, w = s.layout(src, p)
                return s.own[name] if p == s.j else D.draft(s.j, m, lambda B: w(B, m))
            x = draft(owner)[:n] if owner is not None else extract(R, s.M, s.f, [draft(p) for p in s.all], n, dom != "all" and s.form("groups of five"))
            s.w[name] = (x - slices[name]) % R.mod
        s.w.update({name: s.own[name][:n] for name, _, _, n, owner in s.src if owner == s.j})

    def take(s, pub, sent, sums, lists):
        """The public part of a reply: length, range, own lists and the chain."""
        each = lambda test: all(test(pub["sums"][k], *v) for k, v in sums.items()) and all(test(pub["lists"][l][k], *v) for l, x in lists.items() for k, v in x.items() if v)
        s.must("length", lambda: pub["sums"].keys() == sums.keys() and {l: set(x) for l, x in pub["lists"].items() if x} == {l: set(x) for l, x in lists.items() if x} and each(sized))
        s.need(range_of_a_reply=lambda: each(ranged), own_lists=lambda: H(pub["lists"].get(s.j, {})) == H(sent))
        s.before, s.g = s.g, chain(s.r - 1, s.g, pub)

    def lists(s, tag, i, dg, pts, pub, priv, kinds):
        """The tests on a list of bare points. The sum of MACs is that of all other preparers, or with this rule dropped that of the lists shown. Gives the values at 0."""
        shown = pub.get("points", {})
        s.must("form of points", lambda: all(len(x) == len(pts) and all(shaped(a, b.shape, R.mod) for a, b, (R, _) in zip(x, pts, kinds)) for x in shown.values()))
        who = s.all if s.keeps("MACs of all preparers: " + tag) else shown
        s.need(**{"M lists: " + tag: sorted(shown) == list(s.all), "own point: " + tag: lambda: H(shown.get(s.j)) == H(pts),
                  "MACs: " + tag: lambda: s.summed(priv.get("mac"), who, "list", i, dg, shown.get)})
        fit = [R.deg({l: x[n] for l, x in shown.items()}, s.f, scale) for n, (R, scale) in enumerate(kinds)]
        s.need(**{"degree: " + tag: all(ok for ok, _ in fit)})
        return [v for _, v in fit]

    def batch(s):
        s.w, s.rows, s.tree, s.private, s.seed, s.out, U = {}, [], None, {}, None, {}, s.pro["set"]
        s.named, s.whole = {}, None
        s.plan()
        holders, maker = [l for l in s.all if l not in U], min(l for l in s.all if l not in U)
        hide = lambda x, v: xor(x, H(s.k(maker, v), "seed", s.rid, U, maker, v))
        msg, padded = {"deal": s.deal(), "macs": s.toward("join", s.rid)}, {}
        if s.j == maker and s.req[0] == "new":
            s.seed = s.fresh()
            padded = msg["seeds"] = {v: hide(s.lie.get(("seed", v), s.seed), v) for v in holders if v != maker}
        sent, want = s.first()
        pub, priv = yield {**msg, "lists": sent}
        s.need(Join=s.summed(priv.get("mac"), s.all, "join", s.rid))
        s.take(pub, sent, {}, want)
        s.g1 = s.g
        got = priv["slices"]
        s.must("count of slices", lambda: got.keys() == {x[0] for x in s.src if x[4] != s.j})
        s.points(got)
        if s.req[0] == "new" and s.j in holders and s.j != maker:
            padded = {s.j: priv["seed"]}
            s.seed = hide(priv["seed"], s.j)
        tasks, wait = s.program(pub["lists"]), {}

        def words(a, b):
            own = {x[0]: (s.listed[b] if a == s.j else got)[x[0]] for x in s.src if x[4] == a} if s.form("slices in the words") else {}
            both = s.seed if a in holders and b in holders and s.form("seeds in the words") else None
            return own, both, padded.get(b) if a == maker and s.form("seeds in the words") else None
        while tasks or s.r <= 4:
            now = [(t, t.send(wait.get(t))) for t in tasks]
            tasks, r = [t for t, p in now if p != "end"], s.r
            now = [(t, p) for t, p in now if p not in (None, "end")]
            if not tasks and r > 4:
                break
            msg, sums, want, sent = {"terms": {}, "loose": {}}, {}, {}, {}
            for i, (t, p) in enumerate(now):
                if p[0] == "list":
                    _, name, owner, value, shape = p
                    want.setdefault(owner, {})[name] = shape
                    if owner == s.j:
                        sent[name] = value
                    continue
                kind, name, size, term, shape, mod, to = p
                pan = size if isinstance(size, list) else s.panel(i + 1, size)
                if kind != "loose":
                    sums[name] = (shape, mod)
                if s.j in pan:
                    msg["loose" if kind == "loose" else "terms"][name] = (mod, to, (term(pan) + s.pad(pan, shape, mod, "pad", r, s.g, name)) % mod)
            if r == 2 and s.form("fresh notes"):
                sent["note"] = s.fresh() if s.keeps("notes that are not known before the slices") or s.corrupt else H("early", s.rid, s.j)
                for l in s.all:
                    want.setdefault(l, {})["note"] = None
            if r == 3:
                s.g2, msg["macs"] = s.g, s.toward("echo", 1, s.g, lambda v: words(s.j, v))
            if r == 4 and s.form("test of form"):
                s.y = msg["points"] = [s.blend(R, s.g2)[1] for R in (s.E, s.R)]
                msg["macs"] = s.toward("list", 1, s.g, s.y)
            pub, priv = yield {**msg, "lists": sent}
            s.take(pub, sent, sums, want)
            if r == 3:
                s.need(first_echo=s.summed(priv.get("mac"), s.all, "echo", 1, s.g2, lambda l: words(l, s.j)))
            if r == 4 and s.form("test of form"):
                s.lists("form", 1, s.before, s.y, pub, priv, [(s.E, s.E.sl), (s.R, s.R.sl)])
            if "slices" in priv:
                s.need(slices_once=False)
                s.points(priv["slices"])
            s.loose(priv.get("loose", {}))
            wait = {t: pub["lists"][p[2]][p[1]] if p[0] == "list" else pub["sums"].get(p[1]) for t, p in now}
            if r == 2:
                s.notes = pub["lists"]
        yield from s.check()

    def loose(s, got):
        if got.keys() & s.private.keys():
            raise Refused("a second private reply")
        s.must("form of a private reply", lambda: got.keys() <= s.due and all(shaped(x, (5, s.E.d), 2) for x in got.values()))
        s.private.update(got)

    # The test of form and the check

    def blend(s, R, dg):
        skip = [] if s.form("last masks in the test of form") else ["xy" + R.name]
        skip += [] if s.form("masks in the test of form") else ["mask"]
        x = np.concatenate([s.w[n] for n, Q, *_ in s.src if Q is R and n != "by" + R.name and n not in skip])
        om = R.weights(dg, len(x), "form")
        blind = R.two(s.w["by" + R.name])[0] * s.form("blind of the test of form")
        return om, (blind + np.einsum("nab,nat->bt", R.mul(np.eye(5, dtype=np.int64), x[:, None]), om)) % R.mod

    def vectors(s, R, dg):
        rows, size_of = [x for x in s.rows if x[0] is R], lambda rows: sum((x[2] + x[3])[0][0].size for x in rows) + 5
        for n, Q, dom, size, owner in s.src:
            rule = "domain rows: " + ("masks" if n == "mask" else "blinds" if dom == "ker" else "plain wires" if dom == "plain" else "drawn wires" if owner is None else "owned wires")
            if Q is R and dom != "all" and s.form(rule):
                s.out[n] = size_of(rows)
                rows.append((R, R.ann[dom], [], [(np.ones((size, len(R.ann[dom])), np.int64), s.w[n])], None))
        om, at, ent, lin, Z = R.weights(dg, size_of(rows), "rows"), 5, {}, 0, 0
        s.out[R.name] = len(om)
        for _, th, prods, lins, e in rows:
            n, k = (prods + lins)[0][0].shape
            o, at = om[at:at + n * k].reshape(n, k, 5, R.d), at + n * k
            o = o if s.form("a weight for each lane") else np.repeat(o[:, :1], k, 1)
            for a, x, key, y in prods:
                ent[key] = ((ent.get(key, (0,))[0] + R.sw(x, np.einsum("isxt,is,sp->ipxt", o, a, th) % R.mod)) % R.mod, R.right(y))
            lin = lin + sum(np.einsum("isxt,is,isp->pxt", o, a, R.mul(th, w[:, None])) for a, w in lins)
            Z = Z + (0 if e is None else np.einsum("isxt,is->xt", o, e))
        X, Y = [v[0] for v in ent.values()], [v[1] for v in ent.values()]
        if R is s.E:
            s.entry = dict(zip(ent, np.cumsum([0] + [len(x) for x in X])))
        if R is s.E and s.tree:
            tr, c, coef, th, ws = s.tree
            for i, (A, B, cc) in enumerate(tr if s.form("rows on whole wires") else []):
                X, Y, Z = X + [R.lm(R.eps, R.lm(om[i], A))[None]], Y + [R.lm(R.eps, B)[None]], Z + R.lm(om[i], cc)
            if s.form("last claim of the tree"):
                lin = lin + np.einsum("ixt,ip->pxt", R.lm(om[3], coef), np.array([R.mul(t, x) for t, x in zip(th, ws)]))
                Z = Z + R.lm(om[3], (c + R.up(R.one)) % 2)
            if s.form("rows of opened coins"):
                Z = Z + R.lm(om[4], s.whole)
        xy = R.three(s.w["xy" + R.name])
        X = np.concatenate(X + [(lin + 0 * xy[0])[None] % R.mod, xy[:1] * s.form("mask x0"), 0 * xy[:1]])
        Y = np.concatenate(Y + [R.right(R.one)[None], 0 * xy[:1], xy[1:] * s.form("mask y0")])
        fill = np.zeros((int(np.prod(blocks(len(X)))) - len(X), 5, 5, R.d), np.int64)
        return [np.r_[X, fill], np.r_[Y, fill], (Z + 0 * xy[0, 0]) % R.mod, blocks(len(X)), len(X)]

    def check(s):
        s.coin = s.g if s.form("weights from round r0") else s.g1
        st = {R: s.vectors(R, s.coin) for R in (s.R, s.E) if any(x[1] is R and x[2] != "all" for x in s.src)}
        s.start, s.zetas = {R: list(v) for R, v in st.items()}, {R: [] for R in st}
        for lv in range(max(len(v[3]) for v in st.values())):
            now, pan, terms = [R for R in st if lv < len(st[R][3])], s.panel(lv, 2 * s.f + 1), {}
            mu = {R: R.two(s.w["lm" + R.name])[sum(2 * b - 2 for b in st[R][3][:lv]):][:2 * st[R][3][lv] - 2] for R in now}
            for R in now if s.j in pan else []:
                b, L = st[R][3][lv], R.over(s.j, pan)
                G = np.array([R.big(x, y, 3, 0) for x, y in list(zip(R.spread(st[R][0], b), R.spread(st[R][1], b)))[1:]])
                t = R.T(R.sw(L, G)) - R.sl(L, mu[R])
                terms["level" + R.name] = (R.mod, None, (t + s.pad(pan, t.shape, R.mod, "pad", s.r, s.g, R.name)) % R.mod)
            pub, priv = yield {"terms": terms, "lists": {}}
            s.take(pub, {}, {"level" + R.name: (mu[R].shape, R.mod) for R in now}, {})
            s.loose(priv.get("loose", {}))
            for R in now:
                b, z = st[R][3][lv], R.rnd((5, R.d), s.g, "zeta", R.name)
                z = 0 * z if (lv, R.name) in getattr(s.net, "by_hand", ()) else z      # a play may set the coin to the node 0
                s.need(no_node=not R.node(z))
                w1, w2, g = R.basis(b, z), R.basis(2 * b - 1, z), (mu[R] + pub["sums"]["level" + R.name]) % R.mod
                g = np.r_[((st[R][2] - g[:b - 1].sum(0)) % R.mod)[None], g]
                st[R][:3] = R.fold(st[R][0], b, w1), R.fold(st[R][1], b, w1), R.lm(w2, g, 0)
                s.zetas[R].append((w1, w2))
        _, priv = yield {"macs": s.toward("echo", 2, s.g)}
        s.need(second_echo=s.summed(priv.get("mac"), s.all, "echo", 2, s.g))
        s.last = [x for R in st for x in (st[R][0][0], st[R][1][0], st[R][2])]
        pub, priv = yield {"points": s.last, "macs": s.toward("list", 2, s.g, s.last)}
        v = s.lists("last", 2, s.g, s.last, pub, priv, [(R, sc) for R in st for sc in (R.sw, R.sw, R.sl)])
        s.need(private_replies_held=s.private.keys() == s.due, product=all((R.T(R.big(v[3 * i], v[3 * i + 1], 3)) == v[3 * i + 2]).all() for i, R in enumerate(st)))
        s.passed[s.rid] = s.g
        s.keep()
