"""The dealer, and a coordinator that carries all messages of the toy on variants of Whiteout. Plays give it false fields."""
from _whiteout_variants import EMPTY, Base, Door, Host, Operator, Proc, Sizes
from _whiteout_variants_keys import Maker, Taker, White, name
from _whiteout_variants_values import ROWS, weights
from _inputs_kit import H, Refused


def head(row="even", sizes=((5, "merge"),), form="plain", T=3, N=5, f=2, merge=None, split=None, origin="dealer", ledger=None, void=True, unit=None):
    rules = {r for _, r in sizes}
    if form == "white":
        return dict(T=T, N=N, f=f, row=row, form=form, origin=origin)
    ledger = ledger or ("weights" if len(sizes) > 1 else "sums")
    return dict(T=T, N=N, f=f, row=row, form=form, origin=origin, void=void, ledger=ledger, unit=unit or (2**60 if ledger == "weights" else 2**32), sizes=tuple(sizes), Kmax=8, shares=dict(merge=merge or ("merge" in rules) / len(rules), split=split or ("split" in rules) / len(rules)))


class Group(Base, Sizes):
    """One key, with its holders and the record of the coordinator."""

    def __init__(g, w, h, C=(1, 2), hosts=None):
        super().__init__(w, "coordinator")
        g.w, g.h, g.C, g.hosts, g.p, g.board, g.tried, g.signed = w, h, C, hosts or {i: Host() for i in range(1, h["N"] + 1)}, {}, set(), 0, 0

    def dealt(g):
        w, h, ar = g.w, g.h, g.w.ar
        try:
            Base(w, "dealer").valid(h)
        except Refused as e:
            return w.refused.append(("dealer", "deal", e.args[0]))
        s, rho = ar.draw(w.rng.bytes(32), "s", ar.spread(g.rows())[1]), w.rng.bytes(32)
        co = [ar.flat(w.rng.bytes(32), "co", g.ring("p")) for _ in range(h["T"] - 1)]
        g.rec = dict(head=h, rho=rho, t=w.see(ar.image(rho, *s)))
        g.rec["pk"], g.kid, g.pieces, g.s1 = ar.key(rho, g.rec["t"]), name(g.rec), [s], s[0]
        book = dict(merge=EMPTY(w), split=EMPTY(w))
        for i, host in g.hosts.items():
            share = ar.add(g.ring("p"), (1, s[0]), *[(i ** (n + 1), x) for n, x in enumerate(co)])
            K = {j: w.shared(g.kid, min(i, j), max(i, j), shown=i in g.C) for j in g.hosts}
            i in g.C and w.see(share)
            Door(w, host).take(kid=g.kid, fixed=dict(rec=g.rec, i=i, share=share, K=K), state=(H("link", g.kid, book), book))
            g.boot(i)
        return g

    def boot(g, i):
        if g.kid in g.hosts[i].disk:
            g.p[i] = (White if g.h["form"] == "white" else Proc)(g.w, g.hosts[i], g.kid, i in g.C)
            g.p[i].board = g.board
            g.p[i].approved.add(b"m")
        return g.p.get(i)

    def restore(g, i, n=0): return Operator(g.w, g.hosts[i], g.kid, g.board).restore(n=n) and g.boot(i)
    def over(g, row=None): return g.w.under(g.pieces, g.w.ar.spread(g.rows(row))[2])
    def bare(g): return g.over() and g.w.least < 1e-6

    # batches of helped Whiteout
    def request(g, M, S, K=1, more=(), only=None, **twist):
        g.hello = hello = {i: g.w.see(g.p[i].hello(by="lead")) for i in M if i in g.p}
        if len(hello) < len(M) or None in hello.values():
            return None
        q = dict(kid=g.kid, M=list(M), S=list(S), K=K, n=[hello[i]["n"] for i in M])
        if twist.get("rule", dict(g.h["sizes"]).get(twist.get("m", len(M)), "merge")) == "merge":
            books = [hello[i]["ledger"] for i in only or M if i not in g.C]
            q["ledger"] = (tuple(map(max, zip(*[U for U, _ in books]))), frozenset(more).union(*[O for _, O in books]))
        return q | twist

    def batch(g, q, only=None):
        got = q and {i: g.w.see(g.p[i].deal(by="lead", **q)) for i in q["M"] if not only or i in only}
        if not got or None in got.values():
            return None
        b = dict(q=q, rid=H("request", q), got=got, S=q["S"], m=q.get("m", len(q["M"])))
        ready = [g.p[i].admit(rid=b["rid"], tags={j: r["tags"][i] for j, r in got.items() if j not in q["S"]}) for i in q["S"]]
        return b if all(ready) else None

    def session(g, b, k):
        ar, see, S, rid = g.w.ar, g.w.see, b["S"], b["rid"]
        at = {i: r["places"][k] for i, r in b["got"].items()}
        F, total = [at[i]["cm"] for i in S], ar.add(g.ring("w", b["m"]), *[(1, x["v"]) for x in at.values()])
        ops = [see(g.p[i].reveal(rid=rid, k=k, F=F, total=total, msg=b"m")) for i in S]
        if None in ops:
            return None
        own = [g.p[i].held[rid]["tokens"][k]["y"] for i in S if i in g.C]
        z = [see(g.p[i].answer(rid=rid, k=k, ops=ops)) for i in S]
        w = g.opened(rid, k, S, b["m"], F, total, ops)
        ch = g.challenge(ar.mu(g.rec["pk"], b"m"), w)
        if not ch or any(x is None for i, x in zip(S, z) if i not in g.C):
            return None
        z = ar.add(g.ring("p"), *[(1, x) for x in z if x is not None], *[(1, x["d"]) for x in at.values() if "d" in x])
        g.tried, g.last = g.tried + 1, (ch, z, own)
        g.signed += ar.assemble(g.rec, g.rec["pk"], b"m", w, ch, z, g.ring("p"), g.s1)
        return True

    def zeros(g, b): return {i: g.p[i].report(b["rid"], [0] * g.w.ar.roots) for i in b["S"] if i in g.C}

    def close(g, b, reports=None, m=None):
        reports = reports or {i: g.w.see(g.p[i].close(by="lead", rid=b["rid"])) for i in b["S"]}
        triple = (b["rid"], tuple(b["S"]), b["q"]["K"], m or b["m"])
        return [p.settle(triple=triple, R={l: dict(rep=r["rep"], tag=r["tags"][j]) for l, r in reports.items() if r}) for j, p in g.p.items()]

    def drain(g, *sets, K=1, most=150, end=None, only=None, each=None, **twist):
        """Batches on pairs (makers, signers) in turn, until none has room. end replaces the honest close."""
        live, n = list(sets), 0
        while live and n < most:
            for M, S in list(live):
                b = g.batch(g.request(M, S, K, only=only and S, **twist), only and S)
                if not b:
                    live.remove((M, S))
                    continue
                n += sum(bool(g.session(b, k)) for k in range(K))
                (end or g.close)(b)
                each and each(M)
        return n

    # sessions of Whiteout
    def white(g, S, kappa=None, most=1):
        ar, see, n = g.w.ar, g.w.see, 0
        while n < most and all(i in g.p for i in S):
            q = dict(kappa=kappa or len(S), salt=g.w.rng.bytes(16), msg=b"m")
            q["list"] = [(i, see(g.p[i].commit(kappa=q["kappa"]))) for i in S]
            data = [see(g.p[i].reveal(q=q)) for i in S]
            if any(d is None for d in data):
                break
            z, w = [see(g.p[i].respond(at=H(q), data=data)) for i in S], ar.dec(ar.add(g.ring("w", q["kappa"]), *[(1, d) for d in data]), g.rows(), q["kappa"])
            ch, n = g.challenge(ar.mu(g.rec["pk"], b"m"), w), n + 1
            if ch and all(x is not None for x in z):
                g.tried += 1
                g.signed += ar.assemble(g.rec, g.rec["pk"], b"m", w, ch, ar.add(g.ring("z"), *[(1, x) for x in z]), g.ring("z"), g.s1)
        return n


class List:
    """A list of N places, where those of C are corrupt. ids may come from another list."""

    def __init__(l, w, heads, C=(1, 2), T=None, ids=None, hosts=None, cap=9):
        N = heads[0]["N"]
        l.w, l.heads, l.C, l.cap, l.ids = w, heads, C, cap, {i: (ids or {}).get(i) or w.pair("sig") for i in range(1, N + 1)}
        w.bad.update(l.ids[i][1] for i in C)
        l.lst, l.hosts, l.m = dict(T=T or heads[0]["T"], N=N, keys=[l.ids[i][1] for i in l.ids]), hosts or {i: Host() for i in l.ids}, {}
        [l.boot(i) for i in l.ids]

    def boot(l, i): l.m[i] = Maker(l.w, l.hosts[i], i, l.lst, l.ids[i][0], l.heads, l.cap, i in l.C)

    def make(l, n=0, under=None, D=None, skip=(), aim=None, plant=None, origin=None, **twist):
        """One run on head n of the callers. under is the head in the terms, skip holds places that get no Finish, aim is a value of t that the makers of D reach by their sum,
        and plant is a place to which a corrupt dealer hands a disk on the record before Finish, or on one whose head names origin."""
        w, ar, see = l.w, l.w.ar, l.w.see
        D, h = D or list(l.m), l.heads[n if under is None else under]
        for x in l.m.values():
            x.pick = n
        got = {i: see(l.m[i].offer(**dict(lid=l.m[1].lid, rho=H("rho", w.domain), head=l.heads[n]) | twist)) for i in D}
        if None in got.values():
            return None
        Q, R, F, lid = ar.ring("q", None), l.m[1].ring(h), [got[i]["cm"] for i in D], l.m[1].lid
        total = ar.add(Q, *[(1, x["body"]) for x in got.values()])
        if aim is not None:
            total = ar.add(Q, (1, aim), *[(1, ar.flat(l.m[i].offers[c]["op"], (l.m[i].white, "share", lid, i), Q)) for i, c in zip(D, F)])
        q = dict(D=D, F=F, salt=w.rng.bytes(32), total=total, head=h)
        out = {i: see(l.m[i].open(**q)) for i in l.m}
        if any(out[i] is None for i in D):
            return None
        ops, g = [out[i]["op"] for i in D], Group(w, h, l.C, l.hosts)
        zero = ar.add(R, (0, ar.flat(b"", "", R)))
        g.e = {i: ar.add(R, (1, zero), *[(1, x["e"][i]) for x in got.values() if i in x["e"]]) for i in l.m}
        t = ar.add(Q, (1, total), *[(-1, ar.flat(o, (l.m[1].white, "share", lid, j), Q)) for j, o in zip(D, ops)])
        rho = twist.get("rho", H("rho", w.domain))
        g.rec, g.ops, g.all = dict(head=h, rho=rho, t=t, pk=ar.key(rho, t)), ops, [w.pieces[c] for c in F]
        if plant:
            book = dict(used=0, reserved=0, made=0) if h["form"] == "white" else dict(merge=EMPTY(w), split=EMPTY(w))
            Door(w, l.hosts[plant]).take(kid=name(g.rec), fixed=dict(rec=dict(g.rec, head=dict(h, origin=origin or h["origin"])), i=plant, share=zero, K={j: w.shared("false", j, shown=True) for j in l.m}), state=(H("link", name(g.rec), book), book))
        g.sigs = [(i, sig) for i in l.m if i not in skip and out[i] for sig in [see(l.m[i].finish(ops=ops, tags={j: out[j]["tags"][i] for j in D if j != i}, e=g.e[i]))] if sig]
        g.kid, g.pieces, g.s1 = name(g.rec), [a for bad, a in g.all if not bad], ar.add(R, *[(1, a[0]) for _, a in g.all])
        [g.boot(i) for i in l.m]
        return g

    def show(l, g, taker, **twist):
        """The certificate, with the record for a coordinator or for Whiteout."""
        m = dict(kid=g.kid, pk=g.rec["pk"], head=g.h, sigs=g.sigs) | (dict(t=g.rec["t"]) if taker.count or taker.white else {}) | (dict(rho=g.rec["rho"]) if taker.white else {})
        return taker.take(**m | twist)
