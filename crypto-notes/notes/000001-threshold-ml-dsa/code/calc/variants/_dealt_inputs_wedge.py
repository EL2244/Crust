"""Table B of proofs/wedge-dealing.md: a batch in which parties share chosen values, two deals each, with plays."""
from _dealt_inputs_keys import Dealer, forms, name_of
from _dealt_inputs_lead import Scene
from _dealt_inputs_plays import dealt_by
from _dealt_inputs_rounds import Signer
from _dealt_inputs_values import P, Wedge, at, fits, weight
from _inputs_kit import step


def wedge(parties, p, e, g):
    """Past the bound on g the dealing has no sharing of degree e. It then runs at the degree M - g, where nothing is listed."""
    rec = tuple(j for j in parties if j != p)
    return Wedge(rec, rec[:max(len(rec) - e - 1, g - 2)], g - 1)


def lift(x, diffs): return sum(d * weight(x, -k, tuple(range(0, -len(diffs), -1))) for k, d in enumerate(diffs))


class Sharer(Signer):
    @step("setup")
    def w_nonce(s, setup):
        s.need(w_admitted=("share", setup) in s.admitted)
        return s.draw("share", setup)

    @step("setup", "parties", "e", "kappa", "nonces")
    def w_name(s, setup, parties, e, kappa, nonces):
        got, pr = s.setups.get(setup) or s.runs[setup], s.terms
        me, g, M = (got.get("holders") or got["members"]).index(s.pk), pr["g"], len(parties)
        pair = got["pair"] if "g" in got else got["keys"]
        keys = got["keys"] if "g" in got else {tuple(sorted((me, l))): k for l, k in pair.items()}
        s.need(w_holders=all(0 <= p < len(pr["holders"]) for p in parties), w_distinct=len(set(parties)) == M, w_enough=M >= 2 * pr["f"] + 1, w_degree=e >= pr["f"] + kappa - 1, w_bound=g <= M - e)
        s.spend(nonces, parties.index(me), ("share", setup), "w nonce", "w nonce spent")
        parties = tuple(sorted(set(parties)))
        name = name_of("share", setup, parties, (e, kappa) if forms(s.net, "w task in name") else 0, nonces)
        run = {G: s.net.F(k, "run", G, name if forms(s.net, "w name in run key") else 0) for G, k in keys.items()}
        b = s.share = dict(name=name, me=me, pair=pair, run=run, parties=parties, e=e, g=g, took=None, seen=False)
        w, root, out = wedge(parties, me, e, g), s.fresh(), []
        b["chosen"] = [[s.net.value(root, t, k) for k in range(kappa)] for t in range(2)]
        b["own"] = []
        for t in range(2):
            val = s.w_stream(b, me, t)
            drawn = lambda x: w.own(x, w.polys[0], val)
            diffs = [c - drawn(-k) for k, c in enumerate(b["chosen"][t])]
            out.append((w.listed(val), diffs))
            b["own"].append(drawn(me + 1) + lift(me + 1, [d.n for d in diffs]))
        said = lambda v: [(w.cut(v, w.polys[0], [x.n for x in D]), [x.n for x in d]) for D, d in out]
        return s.net.out(dict(lists=out, name={v: s.w_mac(b, me, v, "name") for v in parties if v != me}, vouch={v: s.w_mac(b, me, v, "read", said(v)) for v in parties if v != me}))

    def w_stream(s, b, p, t):
        w, use = wedge(b["parties"], p, b["e"], b["g"]), lambda rule, x: x if forms(s.net, "w %s in stream" % rule) else 0
        label = "w", use("U", w.U), use("g", b["g"]), use("dealer", p), use("receivers", w.rec), use("index", t)
        return lambda B: s.net.value(b["run"][tuple(sorted(B + (p,)))], *label)

    def w_mac(s, b, j, v, *what): return s.net.F(b["pair"][j + v - b["me"]], "w mac", b["name"], j, v, what)

    @step("macs")
    def w_compare(s, macs):
        b = s.share
        s.need(w_compare=all(macs.get(j) == s.w_mac(b, j, b["me"], "name") for j in b["parties"] if j != b["me"]))
        b["seen"] = True
        return True

    @step("read", "macs")
    def w_take(s, read, macs):
        b = s.share
        s.need(w_compare=b["seen"], w_once=b["took"] is None, w_vouch=all(macs.get(p) == s.w_mac(b, p, b["me"], "read", read.get(p)) for p in b["parties"] if p != b["me"]))
        b["took"] = {}
        for p, deals in read.items():
            w = wedge(b["parties"], p, b["e"], b["g"])
            b["took"][p] = [w.draft(b["me"], w.polys[0], s.w_stream(b, p, t)) - cut + lift(b["me"] + 1, d) for t, (cut, d) in enumerate(deals)]
        return True


class Sharing(Scene):
    def __init__(s, n, N=4, f=1, g=2, C=(3,), extra=0):
        super().__init__(n, N, f, g, C, extra=extra)
        for p in s.all:
            p.__class__, p.terms, p.share = Sharer, s.pr, None
            p.lists.append(tuple(x.pk for x in s.all))
        s.name = s.run(s.all) if extra else s.supply()
        s.admit("share", s.name)
        s.chosen = []

    def go(s, parties=None, e=None, kappa=1, nonces=None, mend=lambda v, read: read, ask=lambda j, q: q, setup=None):
        parties, setup = parties or list(range(len(s.P))), setup or s.name
        who, e = sorted(set(parties)), s.pr["f"] + kappa - 1 if e is None else e
        if not nonces:
            drawn = {j: s.all[j].w_nonce(setup=setup) for j in who}
            nonces = [drawn[j] for j in parties]
        s.nonces = nonces
        got = {j: m for j in who if (m := s.all[j].w_name(**ask(j, dict(setup=setup, parties=parties, e=e, kappa=kappa, nonces=nonces))))}
        s.chosen += [x for j in got if j in s.good for deal in s.all[j].share["chosen"] for x in deal]
        cut = lambda p, v, D: (w := wedge(tuple(who), p, e, s.pr["g"])).cut(v, w.polys[0], D) if D else 0
        s.read = {v: {p: [(cut(p, v, D), d) for D, d in m["lists"]] for p, m in got.items() if p != v} for v in got}
        s.vouch = {v: {p: m["vouch"][v] for p, m in got.items() if p != v} for v in got}
        done = [v for v in got if s.all[v].w_compare(macs={p: m["name"][v] for p, m in got.items() if p != v}) and s.all[v].w_take(read=mend(v, s.read[v]), macs=s.vouch[v])]
        return done

    def points(s, p, t): return {j: (s.P[j].share["own"][t] if j == p else s.P[j].share["took"][p][t]).n for j in s.good}
    def shows(s): return s.net.reads(*s.chosen) > 0


def once(k=None, **ask):
    def play(n):
        s = Sharing(n, **(k or {}))
        s.go(**ask)
        return s.shows()
    return play


def twice(how):
    def play(n):
        s = Sharing(n)
        s.go()
        for p in s.P if how == "new" else ():
            p.w_nonce(setup=s.name)
        s.go(nonces=s.nonces if how else None)
        return s.shows()
    return play


def moved(again):
    """A chosen value of honest dealer 0 moves by a polynomial that fits."""
    def play(n):
        s = Sharing(n, N=5, f=2, C=(2, 3))
        mend = lambda v, read: {**read, 0: [((c - weight(v + 1, 0, (0, 1, 5))) % P, d) for c, d in read[0]]} if v == 1 else read
        done = s.go(mend=(lambda v, read: read) if again else mend)
        if again:
            s.P[1].w_take(read=mend(1, s.read[1]), macs=s.vouch[1])
        return set(s.good) <= set(done) and at(0, s.points(0, 0)) % P != s.P[0].share["chosen"][0][0].n
    return play


def other_task(n):
    """Honest dealer 4 is told another degree. No honest party subtracts a coordinate under either degree, so all counts match. The move works if the five points and the chosen value fit neither degree."""
    s = Sharing(n, N=5, f=2, C=(0, 1))
    done = s.go(ask=lambda j, q: dict(q, e=3) if j == 4 else q)
    pts = lambda: {j: (s.P[j].share["own"][0] if j == 4 else s.P[j].share["took"][4][0]).n for j in range(5)}
    return len(done) == 5 and not fits({-1: s.P[4].share["chosen"][0][0].n, **pts()}, 3)


def stray(n):
    s = Sharing(n, g=3)
    s.go(setup=dealt_by(s, Dealer(n, "other", True)))
    return s.shows()


def honest(N, f, g, C, kappa):
    def play(n):
        s = Sharing(n, N, f, g, C)
        ok = len(s.go(kappa=kappa)) == N
        for p in s.good:
            pts = {j: (s.P[j].share["own"][1] if j == p else s.P[j].share["took"][p][1]).n for j in range(N)}
            ok = ok and fits(pts, f + kappa - 1) and all(at(-k, dict(list(pts.items())[:f + kappa])) % P == c.n for k, c in enumerate(s.P[p].share["chosen"][1]))
        return ok and not s.shows()
    return play


SIZES = [once(dict(N=3, C=(2,))), once(), once(dict(N=5, f=2, C=(3, 4))), once(dict(g=3))]
ROWS = [("w admitted", "W, an admitted set-up: chosen values", [stray]),
        ("w holders", "W, holders only: chosen values", [once(dict(extra=2), parties=[0, 4, 5])]),
        ("w distinct", "W, no party twice: chosen values", [once(parties=[0, 3, 3])]),
        ("w degree", "W, the degree: chosen values, or a sum of two in one sharing", [once(e=0), once(dict(N=5, C=(4,)), e=1, kappa=2)]),
        ("w bound", "W, g at most M - e: chosen values", [once(dict(N=5, g=4, C=(4,)), parties=[0, 1, 2, 4])]),
        ("w nonce", "W, the own nonce: a difference of chosen values", [twice("new")]),
        ("w nonce spent", "W, it is forgotten: the same", [twice("old")]),
        ("w name in run key", "W, the name in the run key: the same", [twice("")]),
        ("w dealer in stream, w receivers in stream", "W, the dealer in a stream, with the receivers: the same", [once(dict(N=3, C=(2,)))]),
        ("w index in stream", "W, the index of the deal: the same", [once()]),
        ("w vouch", "W, the dealer's MAC: a chosen value is moved", [moved(False)]),
        ("w once, w vouch", "W, the same at a second take", [moved(True)]),
        ("w task in name", "W, the task in the name: the points do not hold a chosen value", [other_task])]
IDLE = [("w enough", "2f + 1 parties where nothing is tested", [once(dict(N=5, f=2, C=(3, 4)), parties=[0, 1, 3, 4])]),
        ("w compare", "the comparison of names", [once(ask=lambda j, q: dict(q, kappa=2, e=2) if j == 0 else q), other_task]), ("w once", "one take", [moved(True)]),
        ("w U in stream", "U in a stream", SIZES), ("w g in stream", "g in a stream", SIZES), ("w dealer in stream", "the dealer in a stream", SIZES), ("w receivers in stream", "the receivers in a stream", SIZES)]
HONEST = [honest(3, 1, 2, (1,), 1), honest(4, 1, 3, (0,), 1), honest(5, 2, 2, (1, 4), 1), honest(5, 1, 2, (2,), 2), honest(6, 1, 3, (5,), 2), honest(6, 2, 4, (0, 1), 1)]
