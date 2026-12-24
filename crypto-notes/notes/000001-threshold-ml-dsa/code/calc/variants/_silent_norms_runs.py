"""A relay for the batch of silent_norms_inputs.py, with places for lies, and plays of cheating moves against it."""
from _silent_norms_batch import *


class Halt(Exception):
    pass


class Run:
    """more[label](j, data) gives further fields of a message, on[label](data) runs when the label is reached, skip leaves steps out and stop ends the run there.
    The relay halts at a refusal, but goes on after one at a label in past."""

    def __init__(r, net, good, lie=None):
        r.ps = {j: Worker(net, j, j not in good) for j in sorted(ALL, key=lambda j: j not in good)}
        r.net, r.good, r.n, r.last = net, good, 0, None
        for p in r.ps.values():
            p.start(b"session")
            p.lk = bytes([p.name])
            p.ses["lk"] = {j: bytes([j]) for j in ALL}
        r.c = next((j for j in ALL if j not in good), None)
        if lie:
            r.ps[r.c].lie |= lie

    def each(r, label, f, who=ALL, data=None):
        if label == r.stop:
            raise Halt
        if label in r.skip:
            return None
        if label in r.on:
            r.on[label](data)
        out = {j: f(j, p, r.more[label](j, data) if label in r.more else {}) for j, p in r.ps.items() if j in who}
        if label not in r.past and any(out[j] is None for j in out):
            raise Halt
        return out

    def coin(r, use):
        if use in r.skip:
            return
        how = r.coins.get(use, lambda: toss(r.ps, r.name, use))
        if not how():
            raise Halt

    def ctx(r, j=None): return r.ps[r.good[0] if j is None else j].ctxs[r.name]
    def but(r, d, j): return {i: x for i, x in d.items() if i != j}
    def value(r, use): return r.ctx(r.c)["coins"][use]["value"]

    def echo(r, *label):
        """Corrupt parties send each honest party the hash that it expects, since the coordinator knows all values in its digest."""
        [p.send(p.ses, h, label, r.ctx(h)["digest"]) for j, p in r.ps.items() if j not in r.good for h in r.good]

    def close(r, label, ph):
        r.each(label, lambda j, p, m: p.close(name=r.name, ph=ph))
        r.echo("digest", r.name, ("x", ph))

    def first(r, use, f):
        """The cheater computes f on the coin of the first pass."""
        k = r.ctx(r.c)["coins"]
        k[use, "b"] = k[use, "a"]
        f()
        del k[use, "b"]

    def products(r, ph, rings):
        b = r.name
        for what, use in (("lanes", "w"), ("Q", "r")):
            if (what, ph, "early") in r.on:
                r.coin((use, ph))
                r.on[what, ph, "early"](None)
            roots = r.each((what, ph), lambda j, p, m: p.commit(name=b, ph=ph, what=what))
            r.each((what, ph, "roots"), lambda j, p, m: p.roots(name=b, ph=ph, what=what, roots=roots))
            if (what, ph, "early") not in r.on:
                r.coin((use, ph))
        bound = r.each(("bind", ph), lambda j, p, m: p.bind(name=b, ph=ph))
        r.each(("tie", ph), lambda j, p, m: p.tie(name=b, ph=ph, bound=r.but(bound, j), **m), data=bound)
        r.bound = bound
        for v in rings:
            r.product_test(ph, v)

    def product_test(r, ph, v):
        b = r.name
        f = r.seen["f", v] = r.each(("f", v), lambda j, p, m: p.f_open(name=b, ph=ph, v=v))
        w = r.each(("w", v), lambda j, p, m: p.w_open(name=b, v=v, **(dict(ph=ph, shares=r.but(f, j)) | m)), data=f)
        r.each(("W", v), lambda j, p, m: p.w_test(name=b, v=v, **(dict(shares=r.but(w, j)) | m)), data=w)

    def sums(r, ph, key):
        x = r.seen[key] = r.each(key, lambda j, p, m: p.share(name=r.name, ph=ph, key=key), NODES.get(key[0], ALL))
        r.each((key, "sum"), lambda j, p, m: p.hold(name=r.name, key=key, **(dict(sum=xor(list(x.values()))) | m)), data=x)

    def last_test(r, ph, early=False):
        b = r.name
        if not early:
            r.close(("close", ph), ph)
            r.coin(("x", ph))
        x = r.each(("v", ph), lambda j, p, m: p.v_bind(name=b, ph=ph))
        y = r.each(("parts", ph), lambda j, p, m: p.v_open(name=b, ph=ph, **(dict(bound=r.but(x, j)) | m)), data=x)
        r.each(("V", ph), lambda j, p, m: p.v_test(name=b, ph=ph, **(dict(shares=r.but(y, j)) | m)), data=y)

    def batch(r, source=None, more=None, on=None, coins=None, skip=(), stop=None, layout=None, joined=None, past=()):
        """One batch. Gives True if all honest parties pass. joined names a batch that stopped after its join and goes on."""
        r.more, r.on, r.coins, r.skip, r.stop, r.past, r.seen, r.n = more or {}, on or {}, coins or {}, skip, stop, past, {}, r.n + (not joined)
        kind = "stored" if source else "transfers"
        try:
            b = r.name = joined or r.each("join", lambda j, p, m: p.join(counts=dict.fromkeys(ALL, r.n), kind=kind, source=source, **(dict(layout=layout) if layout else {})))[r.good[0]]
            r.each("joined", lambda j, p, m: True)
            r.coin(("c", 0))
            r.each("setup", lambda j, p, m: p.setup(name=b, **m))
            if not source:
                x = r.each("norms", lambda j, p, m: p.norms_bind(name=b))
                if "early point" in r.on:
                    r.coin(("p", 0))
                    r.on["early point"](x)
                r.each("norm sums", lambda j, p, m: p.norms_hold(name=b, sums=xor(list(x.values()))))
                if "helper check" not in skip:
                    "early point" in r.on or r.coin(("p", 0))
                    x = r.each("norms open", lambda j, p, m: p.norms_open(name=b))
                    r.each("norms test", lambda j, p, m: p.norms_test(name=b, **(dict(shares=r.but(x, j)) | m)), data=x)
                r.products("a", ("top",))
                r.sums("e", ("h", "e", "low"))
                "early test" in skip or r.last_test("e")
            r.products("a" if source else "b", ("top", "low") if source else ("low",))
            commit = lambda: r.each("in roots", lambda j, p, m, x=r.each("inputs", lambda j, p, m: p.inputs(name=b)): p.roots(name=b, ph="z", what="in", roots=x | m))
            if "early weights" in r.on:
                commit(), r.close("close", "z"), r.coin(("x", "z")), r.on["early weights"](None)
            for key in [(v, i) for v in NODES for i in (0, 1)] + [("out",), ("h", "z", "low"), ("h", "z", "top")]:
                r.sums("z", key)
            if "early subsets" in r.on:
                r.coin(("s", "z")), r.on["early subsets"](None)
            if "early weights" not in r.on:
                commit()
            r.last_test("z", "early weights" in r.on)
            "early subsets" in r.on or r.coin(("s", "z"))
            x = r.seen["parity"] = r.each("parity", lambda j, p, m: p.parity(name=b))
            r.each("parity test", lambda j, p, m: p.parity_test(name=b, **(dict(shown=r.but(x, j)) | m)), data=x)
            r.echo("pass", b)
            r.each("pass", lambda j, p, m: p.passes(name=b))
            return True
        except Halt:
            return False

    def wrong(r, j=None):
        """The output in the view of an honest party differs from the top bit of the sum of all inputs."""
        total = sum((r.ctx(i)["inp"][..., None] >> np.arange(3) & 1) << np.arange(3)[:, None, None] for i in ALL).sum(0) >> 2 & 1
        packed = (total << np.arange(3)).sum(1)
        return bool((r.ctx(j)["view"]["out",] != EMB[packed[0::2] | packed[1::2] << 3]).any())


def spot(row=3, col=1, eps=1):
    x = np.zeros((N, T_), np.int64)
    x[row, col] = eps
    return x


def honest_batches(net):
    r, fine = Run(net, ALL), True
    for i in range(3):
        fine = fine and r.batch(r.name if i else None) and not r.wrong()
    return fine and not net.refused


column = lambda: spot(slice(None))
passed_wrong = lambda r, *a, **kw: r.batch(*a, **kw) and r.wrong()
UNPHI = {int(x): i for i, x in enumerate(PHI)}


def gap(r, ph, v):
    """What a false norm share on the lane (3, 1) adds to W."""
    p = r.ps[r.c]
    return p.maps(r.ctx(r.c), ph, v)[2]["R"](dict(pi=spot()))


def norm_share(net, how):
    """A false norm share, and a move that hides it from the product test."""
    far = how in ("outsider", "f sum", "f tags")
    v, ph = ("low", "b") if far or how in ("layout", "skip", "W late", "kept") else ("top", "a")
    r = Run(net, (2,) if far else (0,), {("pi", v): spot()})
    lie, kw, root = r.ps[r.c].lie, {}, lambda coin: power(x := int(randL(stream(coin))), N) == 1 and x != Y[3, 1]
    fix = lambda d, j: {i: x ^ gap(r, ph, v) * (i == r.c) for i, x in d.items() if i != j}
    fit = lambda: lie.update({("Q", v): mul(gap(r, ph, v), inv(r.ps[r.c].maps(r.ctx(r.c), ph, v)[0])) * (np.arange(N) == 0)})
    if how in ("Q", "kept"):
        kw = dict(on={("Q", ph, "early"): lambda _: fit()} if how == "Q" else {("Q", ph): lambda _: r.first("r", fit)})
    if how in ("late", "other", "again"):
        kw = dict(coins={("r", ph): lambda: grind(r.ps, r.c, r.name, ("r", ph), root, how)})
    if how == "named":
        kw = dict(coins={("r", ph): lambda: toss(r.ps, r.name, ("r", ph), coin=next(x for x in (i.to_bytes(32, "little") for i in range(10 ** 6)) if root(x)))})
    if how == "copied":
        def copied():
            use = ("r", ph)
            coms = {j: p.coin_commit(name=r.name, use=use) for j, p in r.ps.items()}
            coms[1] = coms[0]
            opens = {j: p.coin_show(name=r.name, use=use, coms=r.but(coms, j)) for j, p in r.ps.items()}
            opens[1] = opens[0]
            r.ctx(1)["coins"][use].update(piece=opens[0][0], salt=opens[0][1])
            return all([p.coin_toss(name=r.name, use=use, opens=r.but(opens, j)) for j, p in r.ps.items()])
        kw = dict(coins={("r", ph): copied})
    if how in ("bound", "outsider"):
        kw = dict(on={("bind", ph): lambda _: lie.update({("R", v, "bound"): gap(r, ph, v)})})
    if how == "bound sum":
        kw = dict(more={("tie", ph): lambda j, b: dict(sums={v: {k: xor([x[v][k] for x in b.values()]) ^ gap(r, ph, v) * (k == "R") for k in "AQR"}})})
    if how in ("W sum", "W tags", "W own"):
        kw = dict(more={("W", v): lambda j, w: dict(sum=r.ctx(j)["W0", v]) if how == "W sum" else dict(shares=fix(w, j)) if how == "W tags" else dict(own=w[j] ^ gap(r, ph, v))})
    if how in ("f sum", "f tags"):
        def move(j, f):
            alpha = at_points(xor([r.bound[i][v]["A"] ^ r.ctx(i)["m", v]["A"][0] for i in (0, 1)]))[1]
            wl = mul(r.ps[r.c].weight(r.ctx(r.c), ph, v)[1], LAM)
            e = kernel(COORD[np.append(wl[:3], gap(r, ph, v))])
            eps, pairs = np.zeros((T_, 5, 2), np.int64), EMB[np.indices((64, 64)).reshape(2, -1).T]
            for i in range(3):
                eps[1, i] = pairs[np.nonzero(norm(alpha[i] ^ pairs) == norm(alpha[i]) ^ mul(e[i], inv(e[3])))[0][0]]
            return dict(sum=xor(list(f.values())) ^ eps) if how == "f sum" else dict(shares={i: x ^ eps * (i == r.c) for i, x in f.items() if i != j})
        kw = dict(more={("w", v): lambda j, f: move(j, f) if j != r.c or how == "f sum" else dict(sum=xor(list(f.values())) ^ move(2, f)["shares"][r.c] ^ f[r.c])})
        if how == "f tags":
            r.ps[r.c].form = lambda rule: rule != "adds f"
    if how == "layout":
        kw = dict(layout=SHAPE | dict(checked=dict(top=SHAPE["checked"]["top"], low=(0, 2, 3, 4))))
    if how in ("skip", "W late"):      # the lanes serve first, and step 4 never runs on their ring, or runs before step 7
        def late(_):
            r.skip = ()
            r.product_test(ph, v)
        kw = dict(skip=(("f", v), ("w", v), ("W", v)), on={("close", "z"): late} if how == "W late" else {})
    return passed_wrong(r, **kw)


def cancel(net, how):
    """False norm shares that cancel under weights which the cheater knows."""
    r = Run(net, (0,))

    def move(_=None):
        r.ctx(1)["vec"]["low"]["pi"][:ROWS] ^= mul(kernel(COORD[r.ps[1].weight(r.ctx(1), "b", "low")])[None], EMB[1:ROWS + 1, None])
    return passed_wrong(r, on={("lanes", "b", "early"): move} if how == "early" else {("lanes", "b"): lambda _: r.first("w", move)})


def early_point(net):
    """Both members of the low node cheat. They commit to Q = 0, the outsider shows its piece for r, and they fit norm shares on unused lanes to r."""
    r = Run(net, (2,), {("pi", "low"): spot()})

    def move(_):
        b, zero = r.name, dict(low=np.zeros(3 * N, np.int64))
        for c in (r.ctx(0), r.ctx(1)):
            c["Q", "b"], c["roots"]["b", "Q"] = zero, net.commit((b, c["me"], "b", "Q"), zero)
            c["done"].add(("Q", "b"))
        r.ps[2].commit(name=b, ph="b", what="Q")
        roots = {j: r.ctx(j)["roots"]["b", "Q"] for j in ALL}
        if not all([p.roots(name=b, ph="b", what="Q", roots=roots) for p in r.ps.values()]) or not toss(r.ps, b, ("r", "b")):
            raise Halt
        pw = power(int(randL(stream(r.value(("r", "b"))))), np.arange(N + 1))
        ell, low = xor(mul(Y[-np.arange(N) % N], pw[None, :N]), 1), lambda k: xor([r.ctx(j)["vec"]["low"][k] for j in (0, 1)])
        alpha = xor(mul(low("a"), ell[:, None, None])) ^ mul(pw[N] ^ 1, xor(mul(low("q"), pw[None, :N, None]), 1))
        for z, x in enumerate(norm(alpha) ^ xor(mul(low("pi"), ell[:, None]))):
            e = next(k for k in kernel(COORD[np.append(ell[ROWS:], x)], True) if k[-1])
            r.ctx(0)["vec"]["low"]["pi"][ROWS:, z] ^= mul(e[:-1], inv(e[-1]))
    return passed_wrong(r, on={("lanes", "b"): move}, skip=(("Q", "b"), ("Q", "b", "roots"), ("r", "b")))


def early_weights(net):
    """Both members of the low node cheat. Steps 5 and 6 and the coin of step 7 run before the second pass, and they fit lanes of their ring to these weights."""
    r, err = Run(net, (2,)), np.outer(np.arange(ROWS) > 3, [EMB[7], 0])
    keys = [(v, i) for v in NODES for i in (0, 1)] + [("out",), ("h", "z", "low"), ("h", "z", "top")]
    later = keys + [(k, "sum") for k in keys] + ["inputs", "in roots", ("close", "z"), ("x", "z")]
    poly = lambda x: xor(mul(x[:, None], Y[-np.arange(N) % N].reshape(N, N, *[1] * (x.ndim - 1)))).swapaxes(0, 1)

    def move(_):
        b = r.name
        r.ctx(1)["inp"][0, :3] = 0
        r.ps[0].lie["low", 1] = err
        [r.sums("z", k) for k in keys]
        x = r.each("inputs", lambda j, p, m: p.inputs(name=b))
        r.each("in roots", lambda j, p, m: p.roots(name=b, ph="z", what="in", roots=x))
        r.close(("close", "z"), "z"), r.coin(("x", "z"))
        r.skip = later
        chi = lambda k: r.ps[0].chi(r.ctx(0), "z", k)
        e = next(k for k in kernel(COORD[np.append(chi(("low", 0))[:3, 0], xor(mul(chi(("low", 1)), err), None))], True) if k[-1])
        one, two = r.ctx(0), r.ctx(1)
        one["vec"]["low"]["a"][:3, 0, 0] ^= mul(e[:3], inv(e[3]))      # these lanes meet a zero in their products
        a = poly(one["vec"]["low"]["a"] ^ two["vec"]["low"]["a"])
        P = np.pad(conv(a, conj(a))[..., 0], ((0, 0), (0, 2 * N)))
        for c, p in ((one, P), (two, 0 * P)):
            c["low"]["P"], c["vec"]["low"]["pi"], c["vec"]["low"]["q"] = p, lanes(p), 0 * c["vec"]["low"]["q"]
    return passed_wrong(r, on={("lanes", "b"): move})


def other_pass(net):
    """Both members of the low node cheat, and the message for W of their ring names the first pass, whose weights and Phi(r) stand before they commit to Q."""
    r = Run(net, (2,), {("pi", "low"): spot()})
    low = lambda k: xor([r.ctx(j)["vec"]["low"][k] for j in (0, 1)])
    poly = lambda x: xor(mul(x[:, None], Y[-np.arange(N) % N].reshape(N, N, *[1] * (x.ndim - 1)))).swapaxes(0, 1)      # lanes to coefficients

    def no_quotients(_):
        for j in (0, 1):
            r.ctx(j)["vec"]["low"]["q"] = 0 * low("q")

    def fit(_):
        p, c, a = r.ps[0], r.ctx(0), poly(low("a"))
        old, new = (p.weight(c, ph, "low")[:, None] for ph in "ab")
        Q = xor(mul(old, conv(a, conj(a))[..., 0]))
        Q[:N] ^= xor(mul(new, poly(low("pi"))))
        Q = mul(Q, inv(p.maps(c, "a", "low")[0]))
        for j in (0, 1):
            r.ctx(j)["low"]["P"] = np.zeros((T_, 4 * N), np.int64)
        c["low"]["P"][0, N:3 * N] = mul(inv(new[0]), np.append(Q[:N] ^ Q[N:], Q[N:]))      # its commitment then holds Q
    return passed_wrong(r, on={("lanes", "b"): no_quotients, ("Q", "b"): fit}, more={("w", "low"): lambda j, _: dict(ph="a")})


class TwoRoots(Run):
    def products(r, ph, rings):
        """On stored helpers step 7 reads roots on a false norm share, and steps 2 to 4 run as another pass on the true one."""
        if len(rings) < 2:
            return super().products(ph, rings)
        pi = r.ctx(1)["vec"]["low"]["pi"]
        pi ^= spot()
        roots = r.each("first", lambda j, p, m: p.commit(name=r.name, ph=ph, what="lanes"))
        r.each("first roots", lambda j, p, m: p.roots(name=r.name, ph=ph, what="lanes", roots=roots))
        pi ^= spot()
        super().products("b", rings)
        pi ^= spot()


def two_roots(net):
    r = TwoRoots(net, (0,))
    return r.batch() and passed_wrong(r, r.name)


def helper(net, how):
    """A false column of norm shares, with false helpers that fit it."""
    r, five = Run(net, (0,)), np.outer(np.arange(25) // 5 == 1, [0, 0, 1])
    lie = r.ps[1].lie
    if how == "stalled":
        lie["h", "z", "top"] = five
        r.batch(stop=("close", "z"))
        lie.clear(), lie.update({("pi", "top"): column()})
        return passed_wrong(r, r.name)
    if how == "early":
        lie.update({("h", "e", "low"): five, ("pi", "low"): column()})
        return passed_wrong(r, skip=("early test",))
    lie.update({"norms": 1 * (np.arange(len(AT)) == 2), ("pi", "top"): column()})
    fix = lambda: r.ctx(1)["w2"][2] * (np.arange(3) == 2)

    def point(x):
        w = lagrange(AT, next(y for y in randL(stream(r.value(("p", 0))), 99) if BITS6[y] < 0))
        x[1][8] ^= mul(w[2], inv(w[8]))
    return passed_wrong(r, **{"skip": dict(skip=("helper check",)), "point": dict(on={"early point": point}), "sum": dict(more={"norms test": lambda j, x: dict(sum=xor(list(x.values())) ^ fix())}),
                              "tags": dict(more={"norms test": lambda j, x: dict(shares={i: y ^ fix() * (i == 1) for i, y in x.items() if i != j})}), "plain": {}}[how])


def shows(net, how):
    """Values of an honest party show in a batch that passes."""
    r = Run(net, (2,) if how == "lane" else (0,))
    bits = lambda x: np.array([UNPHI.get(int(v), -1) for v in x])
    if how in ("helper", "overlap"):
        r.batch()
        first, got = r.name, []
        names = [r.batch(first, stop="joined") or r.name for _ in "ab"] if how == "overlap" else [None, None]
        for name in names:
            if not r.batch(first, joined=name):
                return False
            got.append((r.seen["f", "low"][0] ^ at_points(r.bound[0]["low"]["A"]), at_points(r.bound[0]["low"]["A"] ^ r.ctx()["m", "low"]["A"][0])))
        return (got[0][0] ^ got[1][0] == got[0][1] ^ got[1][1]).all()
    if how == "pass":      # steps 2 and 3 run a second time in a batch on stored helpers
        got = {}

        def twice(_):
            for what, use in (("lanes", "w"), ("Q", "r")):
                roots = {j: p.commit(name=r.name, ph="b", what=what) for j, p in r.ps.items()}
                [p.roots(name=r.name, ph="b", what=what, roots=roots) for p in r.ps.values()]
                toss(r.ps, r.name, (use, "b"))
            got["b"] = r.ps[0].bind(name=r.name, ph="b")
        if not (r.batch() and r.batch(r.name, on={("bind", "a"): twice}) and got["b"]):
            return False
        true = [r.ps[0].maps(r.ctx(), ph, "top")[2]["A"](r.ctx()["vec"]["top"]) for ph in "ab"]
        return (got["b"]["top"]["A"] ^ r.bound[0]["top"]["A"] == true[0] ^ true[1]).all() and (true[0] != true[1]).any()
    if how == "lane":
        at = [(y, 0) for y in range(ROWS)] + free[:25 - ROWS]
        fine = r.batch(layout=SHAPE | dict(help=SHAPE["help"] | dict(e=dict(low=at))))
        return fine and (bits(r.seen["top", 0][2][:, 1] ^ (r.seen["h", "e", "low"][2][:, 1] ^ r.seen["f", "low"][2].reshape(25, 2)[:, 1])[:ROWS]) == r.ctx()["inp"][0]).all()
    if how == "parity":
        return r.batch() and (r.seen["parity"][0]["v"] == r.ps[1].subsets(r.ctx(1), 0)[:, :126] @ r.ctx()["bits"][:126] & 1).all()
    if how == "layer":
        seen = []

        def probe(_):
            p, true = r.ps[0], r.ctx(1)["view"]["low", 0]
            for e in [0, *EMB[1 << np.arange(6)]]:
                p.hold(name=r.name, key=("low", 0), sum=true ^ [0, e])
                seen.append(p.share(name=r.name, ph="z", key=("low", 1)))
            p.hold(name=r.name, key=("low", 0), sum=true)
        if not r.batch(on={("low", 1): probe}):
            return False
        marks = PHI[READ[mul(EMB[:, None], EMB[1 << np.arange(6)][None])]]
        x = [EMB[(marks == [s[y, 0] ^ seen[0][y, 0] for s in seen[1:]]).all(1)][0] for y in range(ROWS)]
        return (bits(r.seen["low", 0][0][:, 0] ^ x ^ r.ctx(1)["view"]["low", 0][:, 0]) == r.ctx()["inp"][0]).all()
    if not r.batch(more={"setup": lambda j, _: dict(public=np.zeros((T_, N, 2), np.int64))}):      # c_1 = 0 leaves five places, which a recurrence finds
        return False
    d, e = r.seen["low", 0][0].T
    lam = kernel(np.array([e[i:i + ROWS - T_] for i in range(T_ + 1)]))
    if lam is None:
        return False
    places = [u for u in range(N) if xor(mul(lam, Y[u, :T_ + 1])) == 0]
    rows = [BITS6[mul(EMB[1 << b], Y[:ROWS, u])] for u in places for b in range(6)] + [BITS6[PHI[1 << b]] * (np.arange(ROWS) == y) for y in range(ROWS) for b in range(3)] + [BITS6[d]]
    ks = [k[-1 - 3 * ROWS:] for k in kernel(np.array([(x[:, None] >> np.arange(6) & 1).ravel() for x in rows]), True)]
    true = np.append(r.ctx()["inp"][0][:, None] >> np.arange(3) & 1, 1)
    return 0 < len(ks) <= 7 and any(k[-1] for k in kernel(np.array(ks + [true]), True))      # at most 64 values of the 42 bits fit, the true one among them


def false_sum(net, how):
    """A false share in the last layer of the root, and a move that hides it from the last test."""
    r, key = Run(net, (0,)), ("top", 1)
    lie, err = r.ps[1].lie, np.zeros((ROWS, 2), np.int64)
    err[:4, 0] = EMB[7]
    lie[key] = err
    hole = lambda: xor(mul(r.ps[1].chi(r.ctx(1), "z", key), err), None)

    def early(_):
        err[:4, 0] = kernel(COORD[randL(stream(r.value(("x", "z")), key), ROWS, 2)[:4, 0]])
    shares = lambda x, j: {i: y ^ hole() * (i == 1) for i, y in x.items() if i != j}
    withhold = lambda _: net.links.pop((b"session", r.ps[1].lk, r.ps[0].lk, repr(plain((r.name, ("last", "z"))))))
    return passed_wrong(r, **{"plain": {}, "no tag": dict(on={("V", "z"): withhold}, past=[("V", "z")]), "no shares": dict(more={("V", "z"): lambda j, x: {} if j else dict(shares={})}, past=[("V", "z")]),
                              "early": dict(on={"early weights": early}), "bound": dict(on={("v", "z"): lambda _: lie.update({("v", "z"): hole()})}),
                              "tags": dict(more={("V", "z"): lambda j, x: dict(shares=shares(x, j))}), "sum": dict(more={("V", "z"): lambda j, x: dict(sum=xor(list(x.values())) ^ hole())}),
                              "parts": dict(more={("parts", "z"): lambda j, x: dict(bsum=xor([z for y in x.values() for z in y.values()]) ^ hole())})}[how])


def held_again(net):
    """After the coin of step 7 the coordinator sends the output again, with an error that the weights cancel."""
    r = Run(net, (0,))

    def again(_):
        true = r.ctx(1)["view"]["out",]
        err = np.append(kernel(COORD[r.ps[1].chi(r.ctx(1), "z", ("out",))[:4]]), 0 * true[4:])
        [p.hold(name=r.name, key=("out",), sum=true ^ err) for p in r.ps.values()]
    return passed_wrong(r, on={("v", "z"): again})


def split_sum(net, key):
    r = Run(net, (0, 2))
    r.batch(more={(key, "sum"): lambda j, x: dict(sum=xor(list(x.values())) ^ EMB[7] * (j == 0))})
    return any("pass" in r.ctx(j)["done"] and (r.wrong(j) or r.ctx(0)["digest"] != r.ctx(2)["digest"]) for j in r.good)


def two_inputs(net):
    """The cheater commits to two inputs that differ in a top bit, one toward each honest party, and both pass on different outputs."""
    r, flip = Run(net, (0, 2)), np.arange(ROWS // 2) == 0
    bits = lambda: r.ctx(1)["bits"] ^ (np.arange(126 + 2 * PAR) == 6 * ROWS)
    inp = lambda: r.ctx(1)["inp"] ^ np.outer([0, 0, 1], np.arange(ROWS) == 0)
    roots = lambda: {1: (net.commit((r.name, 1, "z", "in"), dict(inp=inp(), masks=bits()[126:])), net.commit((r.name, 1, "z", "matrix"), bits()))}
    part = lambda x: {0: x[0], 1: x[1] | {("z", "in"): x[1]["z", "in"] ^ mul(r.ps[1].chi(r.ctx(1), "z", ("out",))[0], EMB[1])}}

    def shown(x):
        count = r.ps[1].subsets(r.ctx(1), 1) @ bits()
        return {0: x[0], 1: dict(v=count & 1, root=net.commit((r.name, 1, "h"), count // 2))}
    second = lambda f: lambda j, x: f(x) if j == 2 else {}
    fine = r.batch(more={(("out",), "sum"): second(lambda x: dict(sum=xor(list(x.values())) ^ EMB[1] * flip)), "in roots": second(lambda _: roots()),
                         ("parts", "z"): second(lambda x: dict(bound=part(x))), "parity test": second(lambda x: dict(shown=shown(x)))})
    return fine and (r.ctx(0)["view"]["out",] != r.ctx(2)["view"]["out",]).any()


def copies(net, how):
    """The bits in the matrix differ from the bits in the adders."""
    r = Run(net, (0,), dict(copy=1 * (np.arange(126 + 2 * PAR) < 20)) | (dict(two=1) if how == "two" else {}))

    def early(_):
        k = kernel(r.ps[1].subsets(r.ctx(1), 1)[:PAR, :PAR + 1].T)
        r.ps[1].lie["copy"] = np.append(k, np.zeros(125 + PAR, np.int64))
    fine = r.batch(**{"wrap": dict(more={"parity test": lambda j, _: dict(h=8)}), "early": dict(on={"early subsets": early}),
                      "none shown": dict(more={"parity test": lambda j, _: {} if j else dict(shown={})}, past=["parity test"])}.get(how, {}))
    return fine and (r.ctx(1)["bits"] != r.ctx(1)["copy"]).any()


def other_noise(net):
    e = np.zeros((CE, T_, N, 2), np.int64)
    e[1, :, 4] = Z[:, 2]
    return Run(net, (0,), dict(noise=e)).batch()


def dropped(net):
    r = Run(net, (0,))
    return passed_wrong(r, on={("out",): lambda _: r.ps[0].drop(name=r.name)})
