"""Plays on store, set-up and pool. A play gives True if the move of the coordinator and the cheaters worked."""
from _handed_runs import *

TWO, FIVE, THREE = ((1, 3), (2, 4)), ((1, 3, 5), (2, 4)), ((1, 4), (2, 5), (3,))
MIXED = {1: (1, 2, 3, 4, 5, 8), 2: (1, 2, 3, 4, 5, 8), 3: (1, 2, 3, 5, 6, 8), 5: (1, 2, 3, 4, 5, 8), 8: (1, 2, 3, 4, 5, 8)}      # beside cheaters 4 and 6 these weights cancel each hidden piece


def four(n, true=False, C=(1,), **more): return n.start(4, C, true=true, level=more.pop("listed", 0.3)).born(3, 1, TWO, **more)
def five(n, **more): return n.start(5, (1, 2)).born(5, 2, THREE, **more)
def weak(n, **more): return n.born(4, 1, ((1, 2, 3), (4, 5)), **more)      # a second key of the five holders, which the two cheaters break
def free(n, j, xs): return [x for x in xs if n.p[j].items.get(x, {}).get("mark") == "free"]
def on(step, change, who=None): return lambda s, j, m: m | change(j, m) if s == step and (who is None or j in who) else m
def refused(r): return any(b == 0 for *_, b in r.opened)
def forged(n, kid, msg, r): return (kid, b"", msg) not in n.approved and n.R.verify(n.key[kid], b"", msg, r.sig)


class Stock:
    def __init__(s, n, kid, K, A=(1, 2), M=None, pool=None, kits=None, shadow=(), **more):
        s.n, s.kid, s.count = n, kid, 0
        s.P = pool or kid and Pool(n, kid, A, K, M, shadow=shadow, **more).run()
        s.free, (s.kits, s.coins) = s.P and s.P.free or [], s.P and n.batch(kid, kits or 3 * K, 2 * K, M, shadow=shadow) or ([], [])

    def sign(s, S, xs, kits=None, coin=None, run=1, **more):
        s.count += 1
        r = Sign(s.n, s.kid, S, b"m%d" % s.count, [(x, kits[t] if kits else s.kits.pop()) for t, x in enumerate(xs)], coin or s.coins.pop(), **more)
        return r.run(run) if run else r


def gives_key(n, kid, a, b): return any((c != d).any() and (n.R.solve(z - y, c - d) == n.key[kid]["s"]).all() for _, z, c, _ in a.opened for _, y, d, _ in b.opened)


def twice(st, S, S2, move=lambda x: None, other=None, shown=True):
    """Lists each attempt for S, makes the move, and lists it for S2. True if two releases give the key. Unless the pass is shown, the first list stays open, and its attempt is not spent."""
    for x in st.free:
        a = st.sign(S, [x], run=shown)
        shown or a.start() and a.go(1) and a.go(0)
        if a.opened and move(x) is None and gives_key(st.n, st.kid, a, (other or st).sign(S2, [x])):
            return True


def bare(n, r):
    """On true replies and one digest, the sum toward a corrupt keeper is not its key. It then reads hidden values under no mask."""
    return any(((v - n.p[g].value(n.p[g].items[r.first]["su"], n.R.P, 4, "keeper", r.first, g)) % n.R.P).any() for g, v in r.keep.items() if g in n.C and r.one)


def share_shows(n, kid, su, A, i, more={}):
    """Step 2 of the honest active party i, read with the seeds that the adversary knows."""
    p = n.p[i]
    b = p.draw_bytes(run=0, kid=kid)
    out = b and p.form_name(run=0, A=A, K=1, salts=[b] * n.N, **more)
    return bool(out) and ((out["early"]["hat"] + sum(n.R.crt("share", k, su, U, out["pid"], i) for U, k in n.su[su]["known"].items() if i not in U) - p.part(kid, A)["share"]) % n.R.pp == 0).all()


def meet(n, true=False): return twice(Stock(n, n.start(5, (1,), true=true).born(3, 1, FIVE), 8 + 12 * true), (1, 2, 3), (1, 4, 5))


def majority(n):
    st = Stock(n, n.start(5, (1, 2)).born(4, 2, THREE), 3, (1, 2, 3))
    return bool(st.free) and bare(n, st.sign((1, 2, 3, 4), st.free[:1]))


def teams(n, how):
    kid = n.start(4, (1,)).born(3, 1, ((1, 2), (1, 3, 4))) if how == "overlap" else n.start(5, (1, 2)).born(5, 2, FIVE)
    return bool(kid) and len(n.key[kid]["known"]) == 2


def row(n):
    st = Stock(n, n.start(4, (1,), level=0.8).born(3, 1, TWO, level=0.0), 8)
    return any(refused(st.sign((1, 2, 3), [x])) for x in st.free)


def setup(n, how, true=False):
    """pairs: a run under the description of the key, on the seeds of pairs of a weak key. twin: on those of a second key of the same description. weak: a run under the weak description."""
    if how in ("pairs", "twin", "weak", "request"):
        kid = five(n, su=how == "request")
        other = n.born(5, 2, THREE) if how == "twin" else weak(n)
        su = n.p[3].beside[other] if how == "request" else n.setup(kid, name=n.setup(other, pairs=other)) if how == "weak" else n.setup(kid, pairs=other)
        return bool(su) and share_shows(n, kid, su, (1, 2, 3), 3, dict(su=su) if how == "request" else {})
    kid = four(n, true, su=False)
    su = n.setup(kid, f=0) if how == "f" else n.setup(kid, strangers=(3, 4), to=(2,))
    return bool(su) and share_shows(n, kid, su, (1, 2), 2)


def quiet(n, st, S=(1, 2, 3)):
    """Signs on all attempts. True if a refused response or a bare sum shows."""
    return any(refused(r) or bare(n, r) for r in (st.sign(S, [x]) for x in st.free))


def uncertified(n): return quiet(n, Stock(n, four(n, cert=False), 4))


def replaced(n):
    st = Stock(n, four(n), 4)
    return bool(n.setup(st.kid)) and quiet(n, st)


def restarted(n, true=False):
    st = Stock(n, four(n, true), 8 + 12 * true)
    return twice(st, (1, 3, 4), (1, 3, 4), lambda x: [n.p[j].restart() for j in (3, 4)] and None, shown=False)


def counted(n, restart, **share):
    kid = four(n, **share)
    a = Pool(n, kid, (1, 2), 3).run()
    restart and [p.restart() for p in n.p.values()]
    return bool(a and Pool(n, kid, (1, 2), 3).run())


def replayed(n, fresh, true=False):
    """After a release, parties 3 and 4 get the recorded messages of the pool again: after a restart on fresh bytes, or on the old bytes once the pool has ended."""
    st = Stock(n, four(n, true), 8 + 12 * true)

    def again(x):
        n.runs += 1
        for j in (3, 4):
            fresh and n.p[j].restart() and n.p[j].draw_bytes(run=n.runs, kid=st.kid)
            [getattr(n.p[j], y)(**st.P.sent[y][j] | (dict(run=n.runs) if fresh and y == "form_name" else {})) for y in Pool.STEPS if j in st.P.sent[y]]
        if fresh:
            st.kits, st.coins = n.batch(st.kid, 2 * st.P.K, 2 * st.P.K)
    return twice(st, (1, 3, 4), (1, 3, 4), again)


def sets(n, how):
    """Option (A) among five, with T = 3. A pool names no set, an empty one or all five, or a batch does."""
    kid = n.start(5, (1,)).born(3, 1, A=True)
    every, X, Y = (1, 2, 3, 4, 5), (1, 2, 4), (1, 3, 5)
    if how == "kits":
        a, b, kits = Stock(n, kid, 2, (1, 2), X), Stock(n, kid, 2, (1, 3), Y), n.batch(kid, 1, 0, every)
        return bool(kits) and all(r.D and not bare(n, r) and r.keep for r in (a.sign(X, a.free[:1], kits[0]), b.sign(Y, b.free[:1], kits[0])))
    P = Pool(n, kid, (1, 2), 8, every if how == "all" else None, lie=on("form_name", lambda j, m: dict(M=()) if how == "empty" else {})).run()
    return bool(P) and twice(Stock(n, kid, 8, M=X, pool=P), X, Y, other=Stock(n, kid, 8, M=Y, pool=P))


def odd_set(n, named):
    """A set with the cheater twice, or with a number that no holder has. Among two parties the replies of step 3, the polynomials for y and the sum for the verdict on the products are fitted to the honest party, and a ready pool counts.
    Among three the pool runs to its end, and lists follow on kits of a true set."""
    kid, M = n.start(5, (1,)).born(len(named), 1, A=True), tuple(sorted(set(named) & set(n.p)))
    name = on("form_name", lambda j, m: dict(M=named, salts=[m["salts"][M.index(l)] if l in M else b"x" for l in named]))
    if len(M) == 2:      # the terms of steps 3 and 4 show the honest points to the one peer
        P, R = Pool(n, kid, (1, 2), 1, M), n.R
        st = lambda: n.p[2].pools[P.pid[2]]
        fit = dict(latents=lambda j, m: dict(e={(g, i): (st()["kap"][i][:, None] * st()["lam"][g] - st()["rho"][g, i] if i else R.mul(st()["lam"][g], st()["r"][g]) - st()["one"][g]) % R.P for g, i in m["e"]}),
                   verdict=lambda j, m: dict(polys={g: [v, 0 * v] for g, v in st()["y"].items()}),
                   ready=lambda j, m: dict(sums=[m["sums"][0], n.p[1].pad(st()["su"], M, R.P, 4, "verdict", st()["pd"], R.P, 2)]) if j == 2 else {})
        P.lie = lambda s, j, m: name(s, j, m) | (fit[s](j, m) if s in fit else {})
        return bool(P.run("ready"))
    P = Pool(n, kid, (1, 2), 3, M, lie=name).run()
    st = P and Stock(n, kid, 3, M=M + (4,), pool=P)
    return bool(P) and any(r.opened or bare(n, r) for S in (named, M, M + (4,)) for r in (st.sign(S, [x]) for x in st.free[:2]))


def mixed_pool(n):
    """Honest preparers hold one name under two sets. True if the mask of a product cancels."""
    kid, R = n.start(8, (4, 6)).born(6, 2, A=True), n.R
    b = {j: n.p[j].draw_bytes(run=0, kid=kid) for j in MIXED}
    salts = [{M.index(j): b[j] for j, M in MIXED.items()}.get(t, b"x") for t in range(6)]
    out = {j: n.p[j].form_name(run=0, A=(1, 2, 3), K=1, salts=salts, M=M) for j, M in MIXED.items()}
    got = {j: n.p[j].products(pid=o["pid"], early={i: out[i]["early"] for i in (1, 2, 3)}) for j, o in out.items()}
    left, su, want = 0, n.p[1].beside[kid], 0
    for j, M in MIXED.items():
        st, c = n.p[j].pools[out[j]["pid"]], (set(M) & n.C).pop()
        known = sum(weight(U, 0, j, R.P) * draw(R.P, 4 * R.h, "lasting", k, su, U, st["pid"], "rho", 1, 2) for U, k in n.su[su]["known"].items() if j not in U).reshape(R.h, 4)
        left = left + got[j]["terms"][1, 2] + n.p[c].pad(su, (c, j), R.P, 4 * R.h, "product", st["lst"], 1, 2).reshape(R.h, 4) + lag(j, M, R.P) * known
        want = want + lag(j, M, R.P) * st["kap"][2][:, None] * st["lam"][1]
    return not ((left - want) % R.P).any()


def part_of_key(n):
    """An active set with two members of one team and none of the other."""
    st = Stock(n, four(n), 4, (2, 4))
    rest = sum(x for U, x in n.key[st.kid]["pieces"] if 1 in U).ravel()[:n.R.n1]
    return any((z - sum(n.truth[(*x, i)][0][:n.R.n1] for i in (2, 4)) == n.R.times(c, rest)).all() for x in st.free for _, z, c, _ in st.sign((1, 2, 3), [x]).opened)


def large(n): return quiet(n, Stock(n, four(n, K=2), 3))


def frames(n, how, quiet=quiet):
    kid = n.start(5, (1, 5) if how == "set" else (1,)).born(3, 1, FIVE, M=(1, 2, 3, 4), G=True) if how != "set" else n.start(7, (1, 7)).born(5, 2, A=True, G=True)
    if how == "set":
        fr = Pool(n, kid, (2, 3, 4), 1, (1, 2, 3, 4, 5), shadow=(7,)).run()
        return quiet(n, Stock(n, kid, 3, (2, 3, 4), (1, 2, 3, 4, 7), frame=fr), (1, 2, 3, 4, 7))      # the keepers of the frame, with cheater 1 among them
    fr = Pool(n, kid, (1, 2), 1).run()
    if how == "A":
        return quiet(n, Stock(n, kid, 3, (1, 4), frame=fr))
    if how == "split":
        other = Pool(n, kid, (1, 2), 1).run()
        return quiet(n, Stock(n, kid, 2, frame=fr, lie=on("form_name", lambda j, m: dict(frame=other.pd), (3,))))
    if how == "two":
        a, b = Stock(n, kid, 3, frame=fr), Stock(n, kid, 3)
        return any(refused(r) or bare(n, r) for r in (a.sign((1, 2, 3), [x, y], run=2) for x, y in zip(a.free, b.free)))
    second = n.born(3, 1, FIVE, M=(1, 2, 3, 4), G=True, su=False)
    n.setup(second, name=n.p[1].beside[kid])
    st = Stock(n, second, 4, frame=fr)
    return any((z - sum(n.truth[(*x, i)][0][:n.R.n1] for i in (1, 2)) == n.R.times(c, n.key[kid]["s"])).all() for x in st.free for _, z, c, _ in st.sign((1, 2, 3), [x]).opened)


def false_values(st, S=(1, 2, 3), keys=None, **more):
    """Reports a false D on each attempt. True if a refused response opens."""
    for x in st.free:
        r = st.sign(S, [x], run=0)
        r.keys = keys and (lambda *y: keys(r, *y))
        if r.start() and r.go(1) and r.go(0, [(r.reply[0] - r.n.drift) % r.R.P], **more) and refused(r):
            return True


def products_twice(n):
    """Step 3 on a list with a shifted entry of the cheater, and then on the true list. The two sums give the lasting blind of the honest keeper."""
    P = Pool(n, four(n, listed=0.8), (1, 2), 10)
    P.lie = on("products", lambda j, m: dict(early=m["early"] | {1: dict(m["early"][1], v=m["early"][1]["v"] | dict(k=m["early"][1]["v"]["k"] + 1))}))
    if not P.run("products"):
        return False
    first, P.lie = P.total("products", "terms", n.R.P)[2, 1][0], on(None, None)
    if not P.run(first="products"):
        return False
    lam = first - P.total("products", "terms", n.R.P)[2, 1][0]
    return false_values(Stock(n, P.kid, 10, pool=P), keys=lambda r, use, i, g, v: (v - n.R.mul(draw(n.R.P, 4, "weight", r.d, i), lam) * n.drift) % n.R.P if (use, g) == ("keeper", 2) else v)


def entered(n, step, change, lie=None):
    """The cheater changes its entries. True if the pool turns ready."""
    kid = four(n)
    n.p[1].lie[step] = change
    P = Pool(n, kid, (1, 2), 2)
    P.lie = lie(P) if lie else P.lie
    return bool(P.run("ready"))


def wrapped(y): return lambda x: x | {y: x[y] + obj([P0] + [0] * (len(x[y]) - 1))}
def doubled(x): return x | dict(a=2 * x["a"])
def own_term(P): return on("ready", lambda j, m: dict(sums=[-x % p for x, p in zip(P.got["verdict"][j]["terms"].get(j, m["sums"]), (P0, P.R.P))]))


def wide_shells(n):
    """A description with shells of four times the bound. The cheater doubles its latent and proves the wide bound."""
    wide = [4 * x for x in n.start(4, (1,)).R.Q]
    kid = n.born(3, 1, TWO, Q=wide)
    n.p[1].lie["late"] = lambda x: x | dict(a=2 * x["a"], s=obj(three(4 * (wide[int(x["e"] @ np.arange(1, 16))] - 4 * int(x["a"] @ x["a"])) + 1)))
    return bool(kid and Pool(n, kid, (1, 2), 1).run("ready"))


def shifted(n, step):
    """The coordinator shifts an entry of the honest active party in all lists."""
    move = dict(products=lambda j, m: dict(early=m["early"] | {2: dict(m["early"][2], v=m["early"][2]["v"] | dict(u=m["early"][2]["v"]["u"] + 1))}),
                verdict=lambda j, m: dict(late=m["late"] | {2: m["late"][2] | dict(a=m["late"][2]["a"] + 1)}))
    return bool(Pool(n, four(n), (1, 2), 2, lie=on(step, move[step])).run("ready"))


def unpadded(n):
    """Bare terms of step 3 give the top coefficient of the product of lambda and kappa."""
    P = Pool(n, four(n), (1, 2), 1).run("products")
    p, st = n.R.P, {j: n.p[j].pools[P.pid[j]] for j in P.M}
    pad = lambda j: n.p[1].pad(st[1]["su"], (1, j), p, 4 * n.R.h, "product", st[1]["lst"], 1, 2).reshape(-1, 4) * ("padded products" not in n.drop)
    top = through({j: (P.got["products"][j]["terms"][1, 2] + pad(j)) * pow(lag(j, P.M, p), -1, p) for j in (2, 3, 4)}, 3, p)[2]
    return not ((top - (st[3]["kap"][2] - st[2]["kap"][2])[:, None] * (st[3]["lam"][1] - st[2]["lam"][1])) % p).any()


def latents_twice(n):
    P = Pool(n, four(n), (1, 2), 2).run("latents")
    again = n.p[2].latents(**P.sent["latents"][2])
    return bool(again) and (again["late"]["a"] - P.got["latents"][2]["late"]["a"] == np.diff(n.truth[P.pid[2], 2, "a"], axis=0)[0]).all()


def split_replies(n):
    """Unequal replies in step 3. Two bare points of step 4 give a linear form of the honest kappa."""
    P, p = Pool(n, four(n), (1, 2), 1, lie=on("latents", lambda j, m: dict(e=m["e"] | {(1, 0): (m["e"][1, 0] + j) % n.R.P}))).run("latents"), n.R.P
    st = {j: n.p[j].pools[P.pid[j]] for j in P.M}
    got = {j: (P.got["latents"][j]["terms"][1, 0] + n.p[1].pad(st[1]["su"], (1, j), p, 4, "coefficient", st[j]["d4"], 1, 0) * ("padded y" not in n.drop)) * pow(basis(P.M, j, p, 2)[0], -1, p) % p for j in (3, 4)}
    return all((got[j] == st[j]["y"][1]).all() for j in got)


def tossed(n, number, how):
    """The coordinator searches among false polynomials for a high shell of the cheater (first toss) or a string of its choice (second toss)."""
    P, before, step = Pool(n, four(n), (1, 2), 1), *(("products", "latents"), ("verdict", "ready"))[number - 1]
    P.run(before)
    st, true = n.p[1].pools[P.pid[1]], P.toss(before)
    label, zero = st[("lst", "pd")[number - 1]], list(np.poly1d([2, 3, 4], True).c[::-1].astype(int))
    good = lambda tr: (int(st["x"]["u"][0]) + int.from_bytes(Hs("shift", tr, 0, 1, size=4), "big")) % 2**32 < START[10] if number == 1 else Hs("twist", tr, 0, 1)[0] == 0
    if how == "named":
        P.lie = on(step, lambda j, m: dict(shift={1: [(2**32 - int(st["x"]["u"][0])) % 2**32], 2: [0]}) if number == 1 else dict(tr=b"known before the latents"))
    else:
        polys = ([(x + t * int(z)) % P0 for x, z in zip(true + [0, 0], zero)] if how == "degree" else [true[0] + t * P0, true[1]] if how == "form" else [t, 0] for t in range(1, 9000))
        poly = next(y for y in polys if good(Hs("turn", number, label, y)))
        P.lie = on(step, lambda j, m: dict(poly=poly))
    done = P.run("ready", step)
    return bool(done) and (st["shell"][0] >= 10 if number == 1 else good(n.p[3].pools[P.pid[3]]["tr2"]) or n.p[3].pools[P.pid[3]]["tr2"] == b"known before the latents")


def verdicts(n):
    """The cheater draws new latents after each second toss, until the string suits it."""
    P = Pool(n, four(n), (1, 2), 1).run("latents")
    for _ in range(300):
        if not P.verdict():
            return False
        if Hs("twist", Hs("turn", 2, n.p[1].pools[P.pid[1]]["pd"], P.toss("verdict")), 0, 1)[0] < 8:
            return bool(P.ready())
        P.got["latents"][1] = n.p[1].latents(**P.sent["latents"][1])


def false_y(n, how):
    """An error in a product, with a false polynomial for y that moves its value at 0."""
    zero = [int(x) for x in np.poly1d([2, 3, 4], True).c[::-1]]
    change = lambda v: [(x + z) % n.R.P for x, z in zip(v + [0 * v[0]] * 2, zero)] if how == "degree" else [(v[0] + 1) % n.R.P] + v[1:]
    a, b = on("latents", lambda j, m: dict(e=m["e"] | {(2, 0): (m["e"][2, 0] + 1) % n.R.P})), on("verdict", lambda j, m: dict(polys=m["polys"] | {2: change(m["polys"][2])}))
    return bool(Pool(n, four(n), (1, 2), 1, lie=lambda s, j, m: a(s, j, b(s, j, m))).run("ready"))


def other_form(n, how):
    """Residues and flags in another form. The residues change digests only. The first flag of the cheater becomes 7, which counts as set."""
    move = dict(e=on("latents", lambda j, m: dict(e={y: v - n.R.P for y, v in m["e"].items()})), y=on("verdict", lambda j, m: dict(polys={g: [x - n.R.P for x in v] for g, v in m["polys"].items()})),
                cells=lambda s, j, m: m | dict(sums=m["sums"] - 2**n.R.cell, flags=m["flags"] | {1: [7] + m["flags"][1][1:]}) if s in ("open", "take") else m)
    kid = four(n)
    return quiet(n, Stock(n, kid, 3, lie=move[how]))


def false_product(n):
    err = np.zeros((8, 4), dtype=object)
    err[0, 0] = 1
    return quiet(n, Stock(n, four(n), 2, lie=on("latents", lambda j, m: dict(e=m["e"] | {(1, 2): (m["e"][1, 2] + err) % n.R.P}))))
