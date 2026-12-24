"""Plays of ot_move_inputs.py on steps that key generation and moves share. A play gives True if the move of the cheaters worked."""
from _ot_move_lead import *

OLD = (1, 2, 3)


def scene(n, kind, lie=None, **more):
    """made: key generation at 2 of 2 with cheater 2. kept: a move of 2 of 3 on one list. gone: the honest dealer 1 leaves, and 4 and 5 come. In a move the cheater is 3."""
    if kind == "made":
        r = make(n, 2, 2, (2,), lie=lie, **more)
        r.c, r.e = 2, unit(5, PL)
    else:
        r = move(n, OLD, OLD if kind == "kept" else (4, 5, 3), 2, (1, 3), (3,), lie=lie, **more)
        r.c, r.e = 3, twin(n, r.old)
    return r


def shifted(n, kind, **lie):
    """The cheater deals its value plus e. In a move e lies in the kernel of the map to images."""
    r = scene(n, kind)
    r.ps[r.c].lie = dict(constant=r.e, **{k.replace("_", " "): v for k, v in lie.items()})
    r.at["echo"] = lambda: r.mirror("echo")
    return r


def start(n, how):
    """Moves in the request of a key generation."""
    if how in ("few", "twice", "outside"):
        by = dict(few=(3,), twice=(3, 3), outside=(4, 5))[how]
        r = make(n, 3, 2, ps=people(n, range(1, 6), (3, 4, 5)), dealers=by)
        r.at["echo"] = lambda: (r.mirror("echo"), r.out.update(s=sum(f[0][:PL] for c in set(by) for f in r.mem(c)["f"].values()) - r.mem(3)["shift"]))
    elif how in ("point", "degree"):
        r = make(n, 3, 2, (3,), ask=dict(points={1: 1, 2: 2, 3: 0}) if how == "point" else dict(degree=0))
        r.at["store"] = lambda: r.out.update(s=r.mem(3)["x"][:PL])
    else:
        r = make(n, 3, 2, (2,), ask=dict(width=0))
        r.at["store"] = lambda: r.out.update(s=r.mem(2)["f"][1][0][:PL] - r.mem(2)["shift"])
    return r.go().forged(r.out.get("s"))


def outputs(n, how):
    """False outputs of the adder, or a batch that shows its values."""
    r = make(n, 3, 2, (2,)).go("batch")
    b = n.batch[r.rid]
    if how in ("spoil", "early"):
        b["spoiled"] = True
        r.skip |= {("last", 1)} if how == "early" else set()
        return r.go(first="deal").forged(b["v"][b["kept"]] - 4)
    if how == "one":      # only the party that does not deal gets another g
        r.view["tag"] = lambda to, f: dict(g=(f["g"] + 7 * (to == 3)) % Q)
        return r.go(first="deal").false_key()
    g, kept = (b["g"] + 7, b["kept"]) if how == "g" else (b["g"], np.arange(PL))
    r.view.update(deal=lambda to, f: dict(g=g, kept=kept), tag=lambda to, f: dict(g=g[kept] % Q))
    r.go(first="deal")
    return r.false_key() if how == "g" else b["v"][kept].max() > 8 and any((x["t"] == image(expand_a(x["rho"]), (b["v"][kept] - 4) % Q)).all() for x in r.kept())


def constant(n, how, kind):
    """The dealt constant is not the one in the matrix."""
    r = shifted(n, kind, **({} if how in ("plain", "early", "omit", "root", "piece") else dict(hold_answer=True)))
    c, gap = r.c, lambda: weights(r.coin())[0] @ r.e % Q
    answer = lambda total, masks=None: n.answer(r.rid, 1, 1, dict(total=total, masks=masks))
    if how == "early":
        r.skip.add(("last", 1))
    if how == "mask":
        r.at["point"] = lambda: answer(r.mem(c)["F"][1][0], n.commit(r.rid, 1, dict(mask=gap())))
    if how == "columns":
        r.at["columns"] = lambda: answer(r.mem(c)["F"][1][0])
    if how in ("root", "piece"):      # the root comes once the weights are known, with a mask that takes up e
        def late():
            m = r.mem(c)["m"][1]
            r.out["root"] = {1: n.commit(r.rid, 1, dict(m, mu=(m["mu"] + gap()) % Q))}
            if how == "piece":
                r.out["first"][1] = r.ps[1].first(rid=r.rid, coms=r.fields("first", 1)["coms"], roots=r.out["root"])
        r.at["first"] = late
        r.view.update(first=lambda to, f: dict(coms=f["coms"]), last=lambda to, f: dict(roots=r.out["root"]))
        r.skip |= {("first", 1)} if how == "piece" else set()
    if how in ("degree", "split"):      # an F with the value of the matrix at 0: of degree N through all points, or for the dealer that leaves only
        def bend():
            out = r.out["show"][c] = r.ps[c].show(rid=r.rid, **r.fields("show", c))
            F, bump = out["F"][1], [1]
            for x in r.mem(c)["point"].values() if how == "degree" else ():
                bump = [(a - b * inv(x)) % Q for a, b in zip(bump + [0], [0] + bump)]
            r.out["bent"] = (np.concatenate([F, np.zeros((max(0, len(bump) - len(F)), 7), np.int64)]) - np.array(bump + [0] * (len(F) - len(bump)))[:, None] * gap()) % Q
            answer(r.out["bent"][0])
            n.chan.update({(r.rid, c, h, ("F", 1)): H("F", r.rid, r.coin(), r.out["bent"]) for h in r.new if how == "degree"})
        r.at["show"] = bend
        r.view["point"] = lambda to, f: dict(F={**f["F"], 1: r.out["bent"]}) if how == "degree" or to == 1 else f
    return r.go().false_key()


def late(n, how):
    """Points or vectors that are chosen once the weights are known."""
    r = scene(n, "made", {"hold points": (1,)} if how == "points" else {"hold calls": (1,)} if how == "keys" else None)
    if how == "named":
        coin = b"named ahead"
        r.ps[2].lie = {("point", 1): kernel(weights(coin)[0], size=CUT[1])}
        r.view["show"] = lambda to, f: dict(f, coin=coin)
        return r.go().false_key()

    def fit():
        m, d = r.mem(2), kernel(weights(r.coin())[0])
        if how == "points":
            r.ps[2].send(m, 1, ("points", 1), (value(m["f"][1], 1) + d[:CUT[1]]) % Q)
            r.ps[1].tag(rid=r.rid)
        else:
            m["x"] = (m["x"] + d) % Q
            r.ps[2].enter(m, 1, 0)
    r.at["first"] = fit
    return r.go().false_key()


def grind(n, how):
    """The cheaters aim at a coin whose first two bytes are zero, or at one string that they fix ahead."""
    r, use = make(n, 3, 3, (2, 3)) if how == "copy" else make(n, 3, 2, (3,) if how != "own" else ()), int(how != "late")
    step, then = ("first", "second")[use], ("show", "image")[use]
    if how == "named":
        r.view["image"] = lambda to, f: dict(f, rho=bytes(32))
        return any(x["rho"] == bytes(32) for x in r.go().kept())
    search = lambda rest: next(p for p in (i.to_bytes(32, "little") for i in range(10 ** 6)) if tossed(r.rid, use, rest + [p])[:2] == b"\0\0")
    if how == "own":      # all parties are honest, and the coordinator hands each one another copy of its own piece, which gives the sum that it wants
        total = search([])
        r.view["image"] = lambda to, f: dict(opened={**f["opened"], to: (reduce(xor, [x[0] for x in f["opened"].values()], total), b"")})
    elif how == "copy":      # party 2 copies the commitments and openings of party 1, so that the pieces cancel
        def before():
            r.ps[2].commit(rid=r.rid), r.ps[3].commit(rid=r.rid)
            m = r.mem(3)
            m["piece"][1] = (search([bytes(32)]), m["piece"][1][1])
            r.out["commit"].update({2: r.out["commit"][1], 3: r.ps[3].sealed(m)})
        copy = lambda u, at: lambda: r.out[at][1] and r.mem(2)["piece"].__setitem__(u, r.out[at][1])
        r.at.update(commit=before, first=copy(0, "first"), second=copy(1, "second"), echo=lambda: r.mirror("echo"))
    else:
        def after():
            m = r.mem(3)
            m["piece"][use] = (search([r.out[step][1][0], r.out[step][2][0]]), m["piece"][use][1])
            r.out["new"] = {3: r.ps[3].sealed(m)}
        r.at[step] = after
        if how == "late":
            r.view["first"] = lambda to, f: dict(f, coms={i: c for i, c in f["coms"].items() if i != 3})
        if how != "other":
            r.view[then] = lambda to, f: dict(f, coms=r.out["new"])
        if how == "late":
            r.at["echo"] = lambda: r.out.update(coins=[r.ps[i].runs[r.rid]["coin"] for i in r.good])      # for the judge
            return bool(r.go().kept()) and all(c[:2] == b"\0\0" for c in r.out["coins"])
    return any(x["rho"][:2] == b"\0\0" for x in r.go().kept())


def dealt(n, how):
    if how == "point":
        return scene(n, "made", {("point", 1): unit(5, CUT[1])}).go().false_key()
    if how == "held":      # the cheater sends its true points after the call for step 4 and before the first piece, and the relay calls this step again
        r = scene(n, "made", {"hold points": (1,)})
        r.at["tag"] = lambda: (r.ps[2].send(r.mem(2), 1, ("points", 1), value(r.mem(2)["f"][1], 1)), r.ps[1].tag(rid=r.rid))
        return r.go().false_key()
    d = unit(5)[0]
    r = scene(n, "made", {("column", 1): d} if how == "own" else None)
    r.at["echo"] = lambda: r.mirror("echo")
    if how == "own":      # the cheater tags another vector, and the honest dealer gets a copy of its own F that is bent by c(X - 1)
        r.at["show"] = lambda: r.mem(2).update(x=(r.mem(2)["x"] + d) % Q)
        r.view["point"] = lambda to, f: dict(F={**f["F"], 0: (f["F"][0] + np.array([[-1], [1]]) * phi(weights(r.coin()), d)) % Q})
    else:      # the cheater sends points and shows no F, and its own share leaves out what it dealt
        r.at["tag"] = lambda: r.mem(2)["pts"].pop(1)
        r.view["point"] = lambda to, f: dict(F={0: f["F"][0]})
    return r.go().false_key()


def column(n):
    """The cheater tags and shows another vector than its share."""
    r = scene(n, "made", {("column", 1): unit(5)[0]})
    r.at["show"] = lambda: r.mem(2).update(x=(r.mem(2)["x"] + unit(5)[0]) % Q)
    return r.go().false_key()


def digit(n, how):
    """A digit of a key of MACs that is stored."""
    tree = 24 if how == "last" else 0
    r = scene(n, "made", {("column", 1): unit(5 if how == "try" else CUT[1], trees=[tree])})
    if how != "try":      # no test of this run reads the error, and the first hash of step 7 in a later move lets the cheater search for the digit
        if not r.go().kept():
            return False
        b = Run(n, r.ps, r.new, 2, r.dealers, r.ps[2].records[0]).go("ask")
        m, sent = b.mem(2), n.chan[b.rid, 1, 2, ("first", 1)]
        tau = inner(r.ps[2].chi7(m, 1), m["rec"]["macs"][1]) + m["P"][1]
        return [g for g in range(1, 256) if sent == r.ps[2].label(m, 1, 2, 1, (tau - np.eye(9, dtype=np.int64)[tree // 3] * 1000 * g) % Q)] == [r.kept()[0]["digits"][tree]]
    r.go("point")
    base, chi = n.chan[r.rid, 2, 1, ("tags", 1)], weights(r.coin())
    for g in range(256):      # one guess for each try
        tags = base["share"].copy()
        tags[0] = (tags[0] - g * phi(chi, unit(5)[0])) % Q
        n.chan[r.rid, 2, 1, ("tags", g + 2)] = dict(base, share=tags)
        if r.ps[1].check(rid=r.rid, turn=g + 2, **r.fields("check", 1)):
            r.skip.add(("check", 1))
            r.mem(2)["M"][1][0] = (r.mem(2)["M"][1][0] - g * unit(5)[0]) % Q
            return bool(r.go(first="check").kept()) and g > 0 and r.kept()[0]["digits"][0] == g
    return False


def halves(n):
    """At 9 of 9 eight cheaters halve each digit by tests on sets at the start of their trees."""
    r, d = make(n, 9, 9, range(2, 10)).go("trees"), [0] * 27
    for j in range(8):
        hits = r.ps[1].probe(rid=r.rid, frm=j + 2, sets=[{x for x in range(256) if x >> j & 1}] * 27)
        if not hits or len(hits) < 27:
            return False
        d = [x + (h << j) for x, h in zip(d, hits)]
    return bool(r.go(first="batch").kept()) and list(r.kept()[0]["digits"]) == d


def goes_on(n):
    """The cheater deals a false point, the test of F fails, and the relay calls the later steps."""
    r = scene(n, "made", {("point", 1): unit(5, CUT[1])}).go("point")
    r.skip.add(("check", 2)), r.mem(2)["done"].add("check")
    r.at["echo"] = lambda: r.mirror("echo")
    return r.go(first="check").false_key()


def crossed(n):
    """At 4 of 5 both honest parties run the tests and the echo of step 5 twice, in crossed order, on two lists of F that differ by cX(X - 1)(X - 5) at two cheaters."""
    r = make(n, 5, 4, (2, 3, 4)).go("show")
    F, bend = r.fields("point", 1)["F"], np.array([0, 5, Q - 6, 1])[:, None]
    G = {**F, 1: (F[1] + bend) % Q, 2: (F[2] - bend) % Q}
    r.view["point"] = lambda to, f: dict(F=G if to == 5 else F)
    r.go("echo", first="point")
    for h, x in ((1, G), (5, F)):
        r.ps[h].point(rid=r.rid, F=x), r.ps[h].check(rid=r.rid, **r.fields("check", h)), r.ps[h].echo(rid=r.rid, **r.fields("echo", h))
    for i in (2, 3, 4):
        n.chan[r.rid, i, 1, "echo"], n.chan[r.rid, i, 5, "echo"] = n.chan[r.rid, 5, i, "echo"], n.chan[r.rid, 1, i, "echo"]
    return r.go(first="second").two_names()


def kept_key(n, kind):
    """One key of MACs for many runs. Each run tests one bit of the digits in turn at the start of the trees and ends at a miss, so it gives a bit or more. The last run is stored."""
    more, d = {}, [0] * 27
    for j in range(8):
        t = 0
        while t < 27:
            r = scene(n, kind, **more).go("trees")
            more = dict(ps=r.ps, **(dict(key=r.old) if r.old else {}))
            hits = r.ps[1].probe(rid=r.rid, frm=r.c, sets=[set(range(256))] * t + [{x for x in range(256) if x >> j & 1}] * (27 - t))
            for u in range(t, len(hits)):
                d[u] += hits[u] << j
            t = len(hits)
    r = scene(n, kind, **more).go()
    return bool(r.kept()) and list(r.kept()[0]["digits"]) == d


def picked(n):
    """The honest dealer starts once. Party 2 starts often, the cheater tests a digit of its key under each name, and the dealer joins where the test has passed."""
    ps, arg = people(n, OLD, (3,)), dict(parties=OLD, T=2, profile="stock", dealers=(1, 3))
    once = ps[1].start(**arg)
    for _ in range(2000):
        values = {1: once, 2: ps[2].start(**arg), 3: ps[3].start(**arg)}
        rid = ps[2].join(values=values)
        ps[3].join(values=values)
        if ps[2].trees(rid=rid, guess=0):
            ps[1].join(values=values)
            r = Run(n, ps, OLD, 2, (1, 3), rid=rid)
            r.skip.add(("trees", 2))
            return len(r.go().kept()) == 2 and ps[2].records[0]["digits"][0] == 0
    return False


def shown(n, how):
    """Sums on a key or a pad that is stored."""
    r = make(n, 3, 2, (3,) if how == "mask" else (2,))
    r.at["check"] = lambda: r.out.update(chi=weights(r.coin()), shift=r.mem(r.bad[0])["shift"])
    if not r.go().kept():
        return False
    chi = r.out["chi"]
    return sums(chi[0], sum(f[0] for f in r.merged("show", "F").values()) - chi[0] @ r.out["shift"], r.key()) if how == "mask" else sums(chi[1], r.out["point"][1], r.kept()[0]["x"][313])


def lll(b):
    """The integral LLL algorithm on independent rows."""
    n, dot = len(b), lambda x, y: sum(u * v for u, v in zip(x, y))
    d, lam, k, top = [1] + [0] * n, [[0] * n for _ in range(n)], 0, -1

    def cut(k, l):
        t = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
        if t:
            b[k] = [u - t * v for u, v in zip(b[k], b[l])]
            lam[k][l] -= t * d[l + 1]
            for i in range(l):
                lam[k][i] -= t * lam[l][i]
    while k < n:
        if k > top:
            top = k
            for j in range(k + 1):
                u = reduce(lambda u, i: (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i], range(j), dot(b[k], b[j]))
                lam[k][j], d[k + 1] = u, u
        if k:
            cut(k, k - 1)
            m = lam[k][k - 1]
            if 4 * d[k + 1] * d[k - 1] < 3 * d[k] ** 2 - 4 * m * m:
                b[k], b[k - 1] = b[k - 1], b[k]
                lam[k][:k - 1], lam[k - 1][:k - 1] = lam[k - 1][:k - 1], lam[k][:k - 1]
                new = (d[k - 1] * d[k + 1] + m * m) // d[k]
                for i in range(k + 1, top + 1):
                    t = lam[i][k]
                    lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                    lam[i][k - 1] = (new * t + m * lam[i][k]) // d[k + 1]
                d[k], k = new, max(k - 1, 1)
                continue
            for l in range(k - 2, -1, -1):
                cut(k, l)
        k += 1
    return np.array(b)


def short(w, y):
    """A short vector on 24 places, four in each polynomial, whose sums under nine lists of weights are y."""
    at, out = [256 * (i % K) + i for i in range(24)], np.zeros(K * 256, np.int64)
    m = reduced(np.append(w[:, at], y[:, None], 1))[0]
    basis = lll([[Q * (i == j) for j in range(24)] for i in range(9)] + [[int(-x) for x in m[:, j]] + [int(i == j) for i in range(9, 24)] for j in range(9, 24)])
    goal = np.append(m[:, -1], [0] * 15)
    out[at] = goal - np.rint(goal @ np.linalg.inv(basis)).astype(np.int64) @ basis
    return out


def rogue(n, how):
    """An image that moves t to a key of the cheater. On weights that are known ahead, it takes a key whose image has the sums of the true t, with 24 places of s2 out of range."""
    r, s = (make(n, 3, 2, (2,)) if how == "three" else scene(n, "made", {"hold sums": True} if how == "omit" else None)), n.rng.integers(-4, 5, PL)
    named = n.rng.integers(0, Q, (9, K * 256))

    def fit():
        w = named if how == "named" else rng_of("weights", r.rid, r.mem(2)["rho"], 0).integers(0, Q, (9, K * 256))
        s[1280:] += short(w, w @ ((2 * r.out["image"][1] - r.out["image"][2] - image(r.mem(2)["A"], s % Q)) % Q).ravel() % Q)
        r.out["fit"] = True

    def view(to, f):
        im = r.out["image"]
        if how in ("named", "early") and "fit" not in r.out:
            fit()
        t = image(r.mem(2)["A"], s % Q)
        if how == "own":
            return dict(images={**f["images"], 1: (t + im[2]) * inv(2) % Q})      # t = 2 t(1) - t(2)
        return dict(images={**f["images"], 2: (2 * im[1] - t) % Q}, **(dict(named=named) if how == "named" else {}))
    r.view["weigh"] = view
    return r.go().forged(s)


def matrices(n):
    """Two images of one share, under two matrices, give the share."""
    r, rho = make(n, 3, 2, (3,)).go("second"), b"\1" * 32
    first = r.ps[1].image(rid=r.rid, rho=rho, **r.fields("image", 1))
    r.at["store"] = lambda: r.out.update(A=r.mem(3)["A"], x=r.mem(3)["x"][:PL])
    r.go(first="image")
    return first is not None and r.out["image"].get(1) is not None and bool(r.kept()) and r.forged(at_zero([1, 3], [solved(r.out["A"], r.out["image"][1], expand_a(rho), first), r.out["x"]]))


def forms(n, how):
    """Two names for one key: the relay adds q to each residue of an image, or adds an entry."""
    r = make(n, 3, 2, (3,))
    r.view["weigh"] = lambda to, f: f if to != 2 else dict(images={**f["images"], **({3: f["images"][3] + Q} if how == "q" else {4: f["images"][3]})})
    r.at["final"] = lambda: r.mirror("end")
    return r.go().two_names()


def other_record(n, how):
    """A false record under the public key of the run, from a dealer that the caller of party 2 has named."""
    r = make(n, 3, 2, (3,))
    r.go("final")
    pk = pk_encode(r.mem(3)["rho"], power2round(r.mem(3)["new t"])[0])
    if how == "after":
        r.go(first="store")
    r.ps[2].take(record=dict(pk=pk))
    if how == "before":
        r.go(first="store")
    return twice(r.ps[2], pk)
