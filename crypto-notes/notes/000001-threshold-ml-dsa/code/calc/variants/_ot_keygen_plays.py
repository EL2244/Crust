"""The relay, the judge and the plays of ot_keygen_toy.py. A play gives True if the move of the cheaters worked. ot_move_inputs.py takes three helpers from here."""
import _key_test_parties as key_test
from _ot_keygen_parties import *

STEPS = ("trees", "batch", "deal", "commit", "tag", "first", "show", "check", "second", "image", "store")


class Run:
    """A coordinator that relays public messages. at[step] runs after the honest parties have taken a step and before the cheaters take it, view[step](to, fields) changes what one party gets, and skip holds (step, party) pairs."""

    def __init__(r, n, N, T, corrupt=(), dealers=None, ps=None, ask=None, lie=None, rid=None):
        r.n, r.T, r.names = n, T, tuple(range(1, N + 1))
        r.ps = ps or {i: Member(n, i, i in corrupt) for i in r.names}
        r.good, r.bad = [i for i in r.names if not r.ps[i].corrupt], [i for i in r.names if r.ps[i].corrupt]
        for i in r.bad:
            r.ps[i].lie = dict(lie or {})
        r.dealers, r.at, r.view, r.skip, r.out = dealers or r.names[:T], {}, {}, set(), {}
        values = {} if rid else {i: p.start(parties=r.names, T=T, profile="band", dealers=r.dealers) for i, p in r.ps.items()}
        r.rid = rid or [p.join(values=values, **(ask or {})) for p in r.ps.values()][r.good[0] - 1]

    def fields(r, step, to):
        rest = lambda name: {i: x for i, x in r.out[name].items() if i != to and x is not None}
        if step == "check":
            return dict(F={j: f for x in r.out["show"].values() for j, f in (x or {}).items()})
        return {"first": lambda: dict(coms=rest("commit")), "show": lambda: dict(opened=rest("first")), "image": lambda: dict(opened=rest("second")), "store": lambda: dict(images=rest("image"))}.get(step, dict)()

    def go(r, last="store", first="trees"):
        for step in STEPS[STEPS.index(first):STEPS.index(last) + 1] if r.rid else ():
            r.out[step] = {}
            for i in r.good + ["rush"] + r.bad:      # cheaters move last, and at[step] runs just before they do
                if i == "rush":
                    try:
                        r.at.get(step, lambda: 0)()
                    except (KeyError, TypeError):      # a value that the move needs has not shown
                        return r
                elif (step, i) not in r.skip and (step not in ("batch", "deal") or i in r.dealers) and i not in r.out[step]:
                    f = r.fields(step, i)
                    r.out[step][i] = getattr(r.ps[i], step)(rid=r.rid, **r.view.get(step, lambda to, f: f)(i, f))
        return r

    def mem(r, i): return r.ps[i].runs[r.rid]      # the memory of a cheater
    def chi(r): return weights(tossed(r.rid, 0, [r.out["first"][i][0] if i in r.good else r.mem(i)["piece"][0][0] for i in r.names])) if all(r.out["first"].get(i) for i in r.good) else None

    # The judge reads honest records and the batch. Moves read the opened outputs of a batch, and batch "spoil" reads the values that the ideal batch shows once nobody can pass.
    def kept(r): return [x for i in r.good for x in r.ps[i].records if x.get("origin") == r.rid]
    def key(r): return (r.n.batch[r.rid]["v"] - 4) % Q
    def false_key(r): return any((x["t"] != image(expand_a(x["rho"]), r.key())).any() for x in r.kept())
    def forged(r, s): return any((image(expand_a(x["rho"]), s % Q) == x["t"]).all() and verifies(x["pk"], sign(r.n.rng, x["rho"], x["t"], s % Q, b"m"), b"m") for x in r.kept()[:1] + r.kept()[-1:])
    def two_names(r): return len({x["pk"] for x in r.kept()}) == 1 and len({x["kid"] for x in r.kept()}) > 1
    def sums(r, pairs): return bool(r.kept()) and any((w @ r.key() % Q == y % Q).all() for w, y in pairs)


def kernel(w, places=range(8), size=CUT[2] + 7, start=0):
    """A vector on eight places that the seven lists of weights send to zero."""
    m = [[int(x) for x in row[list(places)]] for row in w]
    for c in range(7):
        p = next(i for i in range(c, 7) if m[i][c])
        m[c], m[p] = m[p], m[c]
        m[c] = [x * inv(m[c][c]) % Q for x in m[c]]
        for i in range(7):
            if i != c:
                m[i] = [(x - m[i][c] * y) % Q for x, y in zip(m[i], m[c])]
    out = np.zeros(size, np.int64)
    out[[start + p for p in places]] = [-m[i][7] % Q for i in range(7)] + [1]
    return out


def unit(at, size=CUT[2] + 7, trees=None):
    out = np.zeros((27, size), np.int64)
    out[slice(None) if trees is None else trees, at] = 1000
    return out if trees is not None or size > CUT[1] else out[0]


def honest(N, T, dealers, signers, below=9):
    def play(n):
        n.below = below
        r = Run(n, N, T, dealers=dealers).go()
        rec = {i: r.ps[i].records[0] for i in r.names}
        s = centre(at_zero(signers, [rec[i]["share"] for i in signers]))
        counts = np.bincount(s + 4, minlength=9)
        macs = all((rec[i]["macs"][h] == (rec[h]["keys"][i] + mul(rec[i]["x"], rec[h]["delta"][None, :])) % Q).all() for i in rec for h in rec if i != h)
        return len({x["kid"] for x in rec.values()}) == 1 and len(counts) == 9 and ((counts - PL / 9) ** 2 / (PL / 9)).sum() < 35 and macs and not r.false_key() \
            and all(verifies(rec[1]["pk"], sign(n.rng, rec[1]["rho"], rec[1]["t"], s % Q, m), m) for m in (b"a", b"b", b"c"))
    return play


def points_of(r, to): return sum(r.mem(to)["pts"].values()) % Q


def start(n, how):
    """Moves in the request: the dealers, the points, the degree or the width of the masks."""
    if how in ("few", "twice"):
        r = Run(n, 3, 2, (3,), dealers=(3,) if how == "few" else (3, 3))
        r.at["store"] = lambda: r.out.update(s=sum(f[0][:PL] for f in r.mem(3)["f"].values()))
    elif how == "point":
        r = Run(n, 3, 2, (3,), ask=dict(points={1: 1, 2: 2, 3: 0}))
        r.at["store"] = lambda: r.out.update(s=points_of(r, 3)[:PL])
        r.go()
        return bool(r.kept()) and (r.out["s"] == r.key()).all()
    elif how == "degree":
        r = Run(n, 3, 2, (3,), ask=dict(degree=0))
        r.at["store"] = lambda: r.out.update(s=points_of(r, 3)[:PL])
    else:
        r = Run(n, 3, 2, (2,), ask=dict(width=0))
        r.at["store"] = lambda: r.out.update(s=11 + r.mem(2)["vals"][1]["S"] - r.mem(2)["g"])
    return r.go().forged(r.out.get("s", np.zeros(PL, np.int64)))


def batch(n, how):
    r = Run(n, 3, 2, (2,), lie={"flip": dict(flip=8), "off": dict(off=5), "constant": dict(constant=5)}.get(how))
    if how == "spoil":      # the batch shows its values, and nobody passes
        r.go("batch")
        b = n.batch[r.rid]
        b["spoiled"] = True
        return r.go(first="deal").forged(b["v"] - 4)
    if how == "g":
        r.view["deal"] = lambda to, f: dict(g=n.batch[r.rid]["g"] + 7)
    return r.go().false_key()


def shown(n, how):
    """Sums on the key or on a pad."""
    r = Run(n, 3, 2, (3,) if how != "pad" else (2,))
    other = b"another coin"
    if how == "again":
        def second_answer():      # both dealers show once more on another coin, and then on the true one, so that the run goes on
            F, got = {j: f for i in (1, 2) for j, f in r.out["show"][i].items()}, {i: {**r.fields("show", i)["opened"], 3: r.mem(3)["piece"][0]} for i in (1, 2)}
            more = {i: r.ps[i].show(rid=r.rid, opened=got[i], coin=other) for i in (1, 2)}
            if more[1] and more[2]:
                r.out["pairs"] = [((r.chi()[0] - weights(other)[0]) % Q, F[0][0] + F[1][0] - more[1][0][0] - more[2][1][0])]
                [r.ps[i].show(rid=r.rid, opened=got[i]) for i in (1, 2)]
        r.at["show"] = second_answer
        return r.go().sums(r.out.get("pairs", []))
    r.at["check"] = lambda: r.out.update(chi=r.chi(), theta=n.chan[r.rid, 1, 2, ("tags", 1)]["theta"])
    r.go()
    if how == "mask":
        return r.sums([(r.out["chi"][0], sum(f[0] for x in r.out["show"].values() for f in x.values()))])
    return bool(r.kept()) and (r.out["chi"][1] @ r.kept()[0]["x"][313] % Q == r.out["theta"]).all()


def late(n, how):
    """Points or vectors that are chosen once the weights are known."""
    r = Run(n, 2, 2, (2,), lie={"hold points": (1,)} if how == "points" else {"hold calls": (1,)} if how == "keys" else None)
    if how == "named":
        coin = b"named ahead"
        r.ps[2].lie = {("point", 1): kernel(weights(coin)[0], size=CUT[1])}
        r.view["show"] = lambda to, f: dict(f, coin=coin)
        return r.go().false_key()
    def move():
        if r.chi() is None:
            return
        m, d = r.mem(2), kernel(r.chi()[0])
        if how == "points":
            r.ps[2].send(m, 1, ("points", 1), (value(m["f"][1], 1) + d[:CUT[1]]) % Q)
            r.ps[1].tag(rid=r.rid)
        else:
            m["x"] = (m["x"] + d) % Q
            r.ps[2].enter(m, 1, 0)
    r.at["first"] = move
    return r.go().false_key()


def grind(n, how):
    """The cheaters aim at a rho whose first two bytes are zero, or at one string that they fix ahead."""
    r = Run(n, 3, 3, (2, 3)) if how == "copy" else Run(n, 3, 2, (3,) if how != "own" else ())
    if how == "named":
        r.view["image"] = lambda to, f: dict(f, rho=bytes(32))
        return any(x["rho"] == bytes(32) for x in r.go().kept())
    if how == "own":      # all parties are honest, and the coordinator hands each one another copy of its own piece
        r.view["image"] = lambda to, f: dict(opened={**f["opened"], to: (reduce(xor, [x[0] for x in f["opened"].values()]), b"")})
        return any(x["rho"] == tossed(r.rid, 1, [bytes(32)])[:32] for x in r.go().kept())
    search = lambda rest: next(p for p in (i.to_bytes(32, "little") for i in range(10 ** 6)) if tossed(r.rid, 1, rest + [p])[:2] == b"\0\0")
    if how == "copy":      # party 2 copies both commitments and openings of party 1, so that the pieces cancel
        def before():
            r.ps[2].commit(rid=r.rid), r.ps[3].commit(rid=r.rid)
            m = r.mem(3)
            m["piece"][1] = (search([bytes(32)]), m["piece"][1][1])
            r.out["commit"].update({2: r.out["commit"][1], 3: tuple(r.ps[3].seal(m, u, 3, *m["piece"][u]) for u in (0, 1))})
        def copy(u, step):
            def f():
                if r.out[step][1]:
                    r.mem(2)["piece"][u] = r.out[step][1]
            return f
        r.at.update(commit=before, first=copy(0, "first"), second=copy(1, "second"))
        r.at["check"] = lambda: [r.ps[i].send(r.mem(i), 1, "echo", n.chan.get((r.rid, 1, i, "echo"))) for i in (2, 3)]
    else:
        def after():
            if r.out["second"].get(1) and r.out["second"].get(2):
                m = r.mem(3)
                m["piece"][1] = (search([r.out["second"][1][0], r.out["second"][2][0]]), m["piece"][1][1])
                r.out["new"] = {3: tuple(r.ps[3].seal(m, u, 3, *m["piece"][u]) for u in (0, 1))}
        r.at["second"] = after
        if how != "other":
            r.view["image"] = lambda to, f: dict(f, coms=r.out.get("new", {}))
    return any(x["rho"][:2] == b"\0\0" for x in r.go().kept())


def late_chi(n):
    """A commitment that comes after the honest pieces: the cheater picks among coins, and aims at two zero bytes. The judge reads the coin under the weights of the honest parties."""
    r = Run(n, 3, 2, (3,))
    r.view["first"] = lambda to, f: dict(coms={i: c for i, c in f["coms"].items() if i != 3})
    def after():
        if r.out["first"].get(1) and r.out["first"].get(2):
            m = r.mem(3)
            rest = [r.out["first"][i][0] for i in (1, 2)]
            m["piece"][0] = (next(p for p in (i.to_bytes(32, "little") for i in range(10 ** 6)) if tossed(r.rid, 0, rest + [p])[:2] == b"\0\0"), m["piece"][0][1])
            r.out["commit"][3] = tuple(r.ps[3].seal(m, u, 3, *m["piece"][u]) for u in (0, 1))
    def judge():
        runs = [r.ps[i].runs[r.rid] for i in r.good]
        coins = [tossed(r.rid, 0, [x[0] for x in m["opened"].values()]) for m in runs]
        r.out["won"] = all(c[:2] == b"\0\0" and (m["chi"][0] == weights(c)[0]).all() for c, m in zip(coins, runs))
    r.at.update(first=after, check=judge)
    r.view["show"] = lambda to, f: dict(f, coms={3: r.out["commit"][3]} if to != 3 else {})
    return bool(r.go().kept()) and r.out.get("won", False)


def dealt(n, how):
    """False points, polynomials or values."""
    d = unit(5, CUT[1])
    if how == "point":
        return Run(n, 2, 2, (2,), lie={("point", 1): d}).go().false_key()
    if how == "degree":      # points off the polynomial, under an F of degree T that fits them and the constant
        r = Run(n, 3, 2, (2,), lie={("point", 1): d, ("point", 3): 9 * d})
        def bend():
            m = r.mem(2)
            m["x"][:CUT[1]] = (m["x"][:CUT[1]] + 4 * d) % Q
            r.ps[2].enter(m, 1, 0), r.ps[2].enter(m, 3, 0)
            m["f"][1] = m["f"][1] + [d]
        r.ps[2].lie["hold calls"] = (1, 3)
        r.view["first"] = lambda to, f: (to == 1 and bend(), f)[1]
        return r.go().false_key()
    if how == "held":      # the cheater sends its true points after the call for step 4 and before the first piece, and the relay calls this step again
        r = Run(n, 2, 2, (2,), lie={"hold points": (1,)})
        r.at["tag"] = lambda: (r.ps[2].send(r.mem(2), 1, ("points", 1), value(r.mem(2)["f"][1], 1)), r.ps[1].tag(rid=r.rid))
        return r.go().false_key()
    d = unit(5)[0]      # the cheater tags another vector, and the honest dealer gets a copy of its own F that is bent by c(X - 1)
    r = Run(n, 2, 2, (2,), lie={("column", 1): d})
    r.at["show"] = lambda: r.mem(2).update(x=(r.mem(2)["x"] + d) % Q)
    r.view["check"] = lambda to, f: dict(F={**f["F"], 0: (f["F"][0] + np.array([[-1], [1]]) * phi(r.chi(), d)) % Q})
    return r.go().false_key()


def column(n, how):
    """A cheater enters another vector than its share into all trees or some."""
    trees = {"half": list(range(0, 27, 2)), "third": [0, 1]}.get(how)
    r = Run(n, 3, 2, (2,), lie={("column", h): unit(5, trees=trees) for h in (1, 3)})
    def own():      # it shows what it entered
        m = r.mem(2)
        m["x"] = (m["x"] + unit(5)[0]) % Q
    if how in ("all", "value"):
        r.at["show"] = own
    return r.go().false_key() if trees is None else bool(r.go().kept())


def digit(n, how):
    """A digit of a lasting key that is stored."""
    r = Run(n, 2, 2, (2,), lie={("column", 1): unit(CUT[1] if how == "pad" else 5, trees=[0])})
    if how == "pad":      # no test of this run reads the error, and each later session of the key test (Table K, at full size, under all its rules) takes one guess of the digit
        if not r.go().kept():
            return False
        w = key_test.World(int(n.rng.integers(1 << 30)))
        verifier, prover = w.deal(2, (1,), key_test.FULL)
        for p, x, other in ((verifier, r.kept()[0], 2), (prover, r.ps[2].records[0], 1)):      # each party loads its own record
            p.rec = dict(share=x["share"], pad=x["x"][313], Delta=x["delta"], M={other - 1: x["macs"][other].copy()}, K={other - 1: x["keys"][other]})
        for g in range(256):
            w.session()
            if key_test.run(prover, verifier):
                return g > 0 and r.kept()[0]["digits"][0] == g
            prover.rec["M"][0][313, 0] = (prover.rec["M"][0][313, 0] - 1000) % Q
        return False
    r.go("show")
    base, chi = n.chan[r.rid, 2, 1, ("tags", 1)], r.chi()
    for g in range(256):      # one guess for each try of step 7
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
    r, d = Run(n, 9, 9, range(2, 10)).go("trees"), [0] * 27
    for j in range(8):
        hits = r.ps[1].probe(rid=r.rid, frm=j + 2, sets=[{x for x in range(256) if x >> j & 1}] * 27)
        if not hits or len(hits) < 27:
            return False
        d = [x + (h << j) for x, h in zip(d, hits)]
    return bool(r.go(first="batch").kept()) and list(r.kept()[0]["digits"]) == d


def crossed(n):
    """At 4 of 5 both honest parties run step 7 twice, in crossed order, on two lists of F that differ by cX(X - 1)(X - 5) at two cheaters."""
    r = Run(n, 5, 4, (2, 3, 4)).go("show")
    F, bend = r.fields("check", 1)["F"], np.array([0, 5, Q - 6, 1])[:, None]
    G = {**F, 1: (F[1] + bend) % Q, 2: (F[2] - bend) % Q}
    for h, x in ((1, F), (1, G), (5, G), (5, F)):
        r.ps[h].check(rid=r.rid, F=x)
    for i in (2, 3, 4):
        r.ps[i].check(rid=r.rid, F=F)
        n.chan[r.rid, i, 1, "echo"], n.chan[r.rid, i, 5, "echo"] = n.chan[r.rid, 5, i, "echo"], n.chan[r.rid, 1, i, "echo"]
    return r.go(first="second").two_names()


def kept_key(n):
    """One key for many runs. Each run tests one bit of the digits in turn at the start of the trees and ends at a miss, so it gives a bit or more. The last run is stored."""
    ps, d = None, [0] * 27
    for j in range(8):
        t = 0
        while t < 27:
            r = Run(n, 2, 2, (2,), ps=ps).go("trees")
            ps = r.ps
            hits = ps[1].probe(rid=r.rid, frm=2, sets=[set(range(256))] * t + [{x for x in range(256) if x >> j & 1}] * (27 - t))
            for u in range(t, len(hits)):
                d[u] += hits[u] << j
            t = len(hits)
    r = Run(n, 2, 2, (2,), ps=ps).go()
    return bool(r.kept()) and list(r.kept()[0]["digits"]) == d


def split(n, how):
    """At 3 of 4 two cheaters show party 4 another F, which agrees with the true one at both honest points."""
    r = Run(n, 4, 3, (2, 3), dealers=(1, 2, 3))
    d, bump = unit(5)[0], lambda x: (x - 1) * (x - 4) % Q
    for i in (2, 3):
        r.ps[i].lie = {("column", 4): d * bump(i) % Q}
    def tags():
        for i in (2, 3):
            r.out["show"][i] = r.ps[i].show(rid=r.rid, **r.fields("show", i))
        r.out["e"] = phi(r.chi(), d)
    r.at["show"] = tags
    r.view["check"] = lambda to, f: dict(F={j: (x + np.array([4, Q - 5, 1])[:, None] * r.out["e"] % Q * (j == 1 and to == 4)) % Q for j, x in f["F"].items()})
    def echo():
        for i in (2, 3):
            for h in (1, 4):
                n.chan[r.rid, i, h, "echo"] = n.chan.get((r.rid, h, i, "echo"))
        if how == "omit":
            n.chan.pop((r.rid, 1, 4, "echo"), None), n.chan.pop((r.rid, 4, 1, "echo"), None)
    r.at["check"] = echo
    r.view["store"] = lambda to, f: dict(images={i: (x + (image(r.mem(2)["A"], d * bump(i) % Q) if to == 4 and i in (2, 3) else 0)) % Q for i, x in f["images"].items()})
    return r.go().false_key()


def rogue(n, how):
    """An image that moves t to a key of the cheaters."""
    r, s = Run(n, 3, 2, (2,) if how != "own" else (3,)), n.rng.integers(-4, 5, PL)
    def other(to, f):
        im, bad = {i: x for i, x in r.out["image"].items() if x is not None}, r.bad[0]
        t = image(r.mem(bad)["A"], s % Q)
        if how == "own":
            return dict(images={**f["images"], to: (t + im[2]) * inv(2) % Q}) if to == 1 else f      # t = 2 t(1) - t(2)
        return dict(images={**f["images"], 2: (2 * im[1] - t) % Q}) if to != 2 else f
    def view(to, f):
        try:
            return other(to, f)
        except KeyError:
            return f
    r.view["store"] = view
    if how == "omit":
        r.at["image"] = lambda: r.mem(2).update(rest=[])
    return r.go().forged(s)


def matrices(n):
    """Two images of one share, under two matrices, give the share."""
    r, rho = Run(n, 3, 2, (3,)), b"\1" * 32
    r.go("second")
    first = r.ps[1].image(rid=r.rid, rho=rho, **r.fields("image", 1))
    r.at["store"] = lambda: r.out.update(A=r.mem(3)["A"], x=r.mem(3)["x"][:PL])
    r.go(first="image")
    if first is None or r.out["image"].get(1) is None or not r.kept():
        return False
    return r.forged(at_zero([1, 3], [solved(r.out["A"], r.out["image"][1], expand_a(rho), first), r.out["x"]]))


def copied(n, how="restart"):
    """The state from before step 5 comes back, after a restart or in a copy of the process. It takes another commitment of the cheater, and shows its image under a second matrix."""
    r = Run(n, 2, 2, (2,)).go("tag")
    m, first, twin = wire(r.mem(2)), r.ps[1], r.ps[1].copy()
    r.at["store"] = lambda: r.out.update(A=r.mem(2)["A"], x=r.mem(2)["x"][:PL])
    r.go(first="first")
    one = r.out["image"][1]
    if how == "restart":
        first.restart()
    else:
        r.ps[1] = twin
    m["piece"][1] = (n.rng.bytes(32), b"salt")
    r.ps[2].runs[r.rid] = m
    r.out["commit"][2] = tuple(r.ps[2].seal(m, u, 2, *m["piece"][u]) for u in (0, 1))
    for label in [c for c in n.chan if c[1] == 2 and c[3] == "echo"]:      # the cheater's own messages, which it sends afresh
        del n.chan[label]
    r.go("image", "first")
    r.ps[1] = first
    return r.out["image"].get(1) is not None and r.forged(at_zero([1, 2], [solved(r.out["A"], one, r.mem(2)["A"], r.out["image"][1]), r.out["x"]]))


def forms(n, how):
    """Two names for one key: the relay adds q to each residue of an image, or adds an entry."""
    r = Run(n, 3, 2, (3,))
    r.view["store"] = lambda to, f: f if to != 2 else dict(images={**f["images"], **({3: f["images"][3] + Q} if how == "q" else {4: f["images"][3]})})
    return r.go().two_names()


def solved(A, one, B, other):
    """The share under two images."""
    D, y, s1 = (A - B) % Q, ntt((one - other) % Q), np.zeros((L, 256), np.int64)
    for k in range(256):
        w = np.zeros((7, 8), np.int64)      # five equations in a system of seven, so that kernel() solves it
        w[:5, :5], w[:5, 7], w[5, 5], w[6, 6] = D[:5, :, k], -y[:5, k] % Q, 1, 1
        s1[:, k] = kernel(w, size=8)[:5]
    s1 = intt(s1)
    return np.concatenate([s1.ravel(), ((one - apply(A, s1)) % Q).ravel()])


def other_record(n, how):
    """A false record under the public key of the run, from a dealer that the caller of party 2 has named."""
    r = Run(n, 3, 2, (3,))
    if how in ("after", "ended"):
        if how == "ended":      # the relay changes one image toward party 2
            r.view["store"] = lambda to, f: f if to != 2 else dict(images={**f["images"], 1: (f["images"][1] + 1) % Q})
        pk = r.go().ps[3].records[0]["pk"]
        over = r.rid in r.ps[2].runs and r.ps[2].runs[r.rid]["dead"]
        r.ps[2].take(record=dict(pk=pk))
        held = [x["pk"] for x in r.ps[2].records]
        return held == [pk, pk] if how == "after" else over and held == [pk] and [x["pk"] for x in r.kept()] == [pk]
    r.go("second")
    r.out["image"] = {1: r.ps[1].image(rid=r.rid, **r.fields("image", 1)), 3: r.ps[3].image(rid=r.rid, **r.fields("image", 3))}
    pk = pk_encode(r.mem(3)["rho"], power2round(at_zero([1, 3], [r.out["image"][1], r.out["image"][3]]))[0])
    r.ps[2].take(record=dict(pk=pk))
    r.out["image"][2] = r.ps[2].image(rid=r.rid, **r.fields("image", 2))
    out = [r.ps[i].store(rid=r.rid, **r.fields("store", i)) for i in (1, 2)]
    if how == "before":
        return [x["pk"] for x in r.ps[2].records] == [pk, pk]
    return out[1] is None and n.refused[-1] == (2, "store", "one record") and [x["pk"] for x in r.kept()] == [pk]


def withheld(n, to):
    """The cheater sends the hash of step 9 to the parties in to alone, and only these store a record."""
    r = Run(n, 3, 2, (3,))
    r.at["image"] = lambda: r.mem(3).update(rest=list(to))
    r.go()
    return [i for i in r.good if r.ps[i].records] == list(to)


def opened_twice(n, copy=True):
    """A copy of the honest dealer draws the same values, and opens the batch beside the cheater's v with the low bit flipped. If copy is not set, the second process draws apart.
    At each place the two values g give v at one kept slot less v xor 1 at another. These chains end at slots that one batch keeps and the other does not, where v is 8 or 9. The public t gives the few places that stay open."""
    r = Run(n, 2, 2, (2,))
    twins = {i: r.ps[i].copy() for i in (1, 2)}
    twins[2].lie = dict(slots=1)
    if not copy:
        twins[1].runs[r.rid]["seed"] = n.rng.bytes(32)
    r.go()
    for p in twins.values():
        p.batch(rid=r.rid)
    a, b, x = n.batch[r.rid], n.batch[r.rid + b"copy"], r.ps[2].records[0]
    ka, kb, v = np.nonzero(a["bit"])[0][:PL], np.nonzero(b["bit"])[0][:PL], np.arange(16)
    can = ((v < 9) == a["bit"][:, None]) & ((v ^ 1 < 9) == b["bit"][:, None])      # the values that v can have on each slot
    mate = (v ^ 1) + (b["g"] - a["g"])[:, None]      # v at ka, for each value of v at kb; the cheater enters one S in both
    fits, rows = (mate >= 0) & (mate < 16) & ((ka != kb)[:, None] | (mate == v)), np.arange(PL)[:, None]
    mate, before = mate.clip(0, 15), -1
    while can.sum() != before:
        before, both, other = can.sum(), fits & can[kb] & can[ka[:, None], mate], np.zeros((PL, 16), bool)
        np.logical_or.at(other, (rows, mate), both)
        can[kb] &= both
        can[ka] &= other
    count = can[ka].sum(1)
    loose = np.nonzero(count > 1)[0]
    if not count.all() or len(loose) > 600:
        return False
    s, A = np.where(count == 1, can[ka].argmax(1) - 4, 0) % Q, expand_a(x["rho"])
    rest = key_test.solve(image(A, (np.arange(PL) == loose[:, None]).astype(np.int64)).reshape(len(loose), K * 256).T, (x["t"] - image(A, s)).ravel(), Q)
    if rest is None:
        return False
    s[loose] = rest
    return r.forged(s)


def picked(n):
    """The honest dealer starts once. Party 2 starts often, the cheater tests a digit of its key under each name, and the dealer joins where the test has passed."""
    ps, arg = {i: Member(n, i, i == 3) for i in (1, 2, 3)}, dict(parties=(1, 2, 3), T=2, profile="band", dealers=(1, 3))
    once = ps[1].start(**arg)
    for _ in range(2000):
        values = {1: once, 2: ps[2].start(**arg), 3: ps[3].start(**arg)}
        rid = ps[2].join(values=values)
        ps[3].join(values=values)
        if ps[2].trees(rid=rid, guess=0):
            ps[1].join(values=values)
            r = Run(n, 3, 2, dealers=(1, 3), ps=ps, rid=rid)
            r.skip.add(("trees", 2))
            return len(r.go().kept()) == 2 and ps[2].records[0]["digits"][0] == 0
    return False


def early(n):
    """The second pieces leave before the echoes are tested. The moves are a false point that is dealt in step 3, and the plain split. Neither is chosen on an early piece."""
    return Run(n, 3, 2, (2,), lie={("point", 3): unit(5, CUT[1])}).go().false_key() or split(n, "plain")


def renamed(n):
    r = Run(n, 3, 2, (3,))
    r.view["image"] = lambda to, f: dict(f, rho=bytes([to]) * 32)
    return r.go().false_key()
