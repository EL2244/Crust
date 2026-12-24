"""The coordinator's honest courses for leaders_inputs_toy.py. Plays change their messages."""
from _leaders_sign import *

ROWS = {1: (288, 18, 18, 14), 2: (288, 18, 19, 15), 4: (180, 27, 19, 14)}


def profile(n, form, N, f, **more):
    T = more.get("T", f + 1)
    return dict(zip(("W", "W2", "b", "b2"), ROWS[f]), form=form, f=f, T=T, M=2 * f + 1, cap=8, lasting=False, stages=(n.z.k,), turns=0, sets=list(combinations(range(1, N + 1), T))) | more


def each(n, P, f, who=None):
    """One step at each party. Gives None if an honest party refused."""
    out = {j: n.show(f(j, P[j])) for j in (P if who is None else who)}
    return None if any(x is None and not P[j].corrupt for j, x in out.items()) else {j: x for j, x in out.items() if x is not None}


def toward(out, l): return {j: m[l] for j, m in out.items() if l in m}
def numbers(n, out): return {j: n.ev(x) for j, x in out.items()}
def add(n, xs): return sum(n.ev(x) for x in xs) % Q


def keyed(n, P, kind, **msg):
    salts = {j: p.salt(kind) for j, p in P.items()}
    out = each(n, P, lambda j, p: p.begin(kind=kind, salts=salts, **msg))
    if out:
        parts = {a: y for m in out.values() for a, y in m.items()}
        macs = each(n, P, lambda j, p: p.compare(parts=parts))
        return macs and each(n, P, lambda j, p: p.keyed(macs=toward(macs, j)))


def listing(n, P, out, take, then, move=None):
    """Bare points go to all, an Echo follows. move(j, points) changes a list, and move.macs(macs, j) the MACs."""
    macs = out and each(n, P, lambda j, p: take(p, move(j, numbers(n, out)) if move else numbers(n, out)))
    return macs and each(n, P, lambda j, p: then(p, getattr(move, "macs", toward)(macs, j)))


class Group:
    def __init__(g, n, form, N, f, C, P=None, rho=None, t=None, **more):
        g.n, g.p, g.C, g.f = n, profile(n, form, N, f, **more), set(C), f
        g.P = P or {j: Signer(n, j, j in C) for j in range(1, N + 1)}
        g.list, g.good = {j: p.id for j, p in g.P.items()}, [j for j in g.P if j not in C]
        g.su = g.setup()
        g.kid = g.generate(rho, t)

    def setup(g):
        [p.call(p=g.p, list=g.list) for p in g.P.values()]
        out = keyed(g.n, g.P, "set-up")
        return out and out[1]

    def generate(g, rho=None, t=None, who=None):
        n, P = g.n, g.P
        if g.p["form"] == "first":
            out = listing(n, P, each(n, P, lambda j, p: p.list_rho()), lambda p, x: p.take_rho(points=x), lambda p, m: p.list_t(macs=m), rho)
            out = listing(n, P, out, lambda p, x: p.take_t(points=x), lambda p, m: p.last(macs=m), t)
            return out and out[1]
        [(p.call(p=g.p, list=g.list), p.admit("key", g.su)) for p in P.values()]
        salts = {j: p.salt("key", g.su) for j, p in P.items()}
        each(n, P, lambda j, p: p.generate(su=g.su, salts=salts))
        return each(n, P, lambda j, p: p.passed(ok=True), who)[1]

    def key(g, kid=None): return g.P[g.good[0]].disk["keys"][kid or g.kid]
    def again(s, b, a=0, **more): return dict(name=b.names[a], leaders=b.atts[a]["leaders"], g=b.gs[a]) | more

    def batch(g, S, atts, prep=None, kid=None, su=None, approvers=(), P=None, salts=None, req=None, reply=None, hold=False, absent=(), g_shift=0, outs=(), fill=None, **more):
        """Runs a batch. req(j, request) and reply(j, view) change messages. Gives None if an honest party refused."""
        n, P, kid, su = g.n, P or g.P, kid or g.kid, su or g.su
        prep = prep or tuple(range(1, 2 * g.f + 2))
        outs = tuple(l for l in dict.fromkeys(tuple(S) + outs) if l not in prep)
        who = [l for l in dict.fromkeys(prep + outs) if l not in absent]
        salts = salts or {l: (P[l].fresh_salt(kid=kid, su=su) if l in who else bytes(64)) for l in prep + outs}
        msg = dict(kid=kid, su=su, salts=salts, prep=prep, outs=outs, S=S, atts=atts, approvers=approvers, **more)
        out = None not in salts.values() and each(n, P, lambda j, p: p.join(**(req(j, msg) if req else msg)), who)
        if not out:
            return None
        b = Box(rid=out[who[0]][0], S=S, atts=atts, prep=prep, outs=[l for l in outs if l in who], salts=salts, P=P, kid=kid, lists=(fill or {}) | {a: y for _, m in out.values() for a, y in m.items()}, who=who)
        true = sums(n, b.rid, b.lists, g_shift)
        if not true:
            return None
        b.view = dict(lists=b.lists, g={a: x for a, x in true["g"].items() if "name" not in atts[a]}, e=true["e"])
        b.names, b.gs = [x.get("name", (b.rid, a)) for a, x in enumerate(atts)], [x.get("g", true["g"][a]) for a, x in enumerate(atts)]
        b.parts_of = true["parts"]
        b.told = {j: reply(j, b.view) if reply else b.view for j in who}
        each(n, P, lambda v, p: p.private(rid=b.rid, **true["parts"][v]), [v for v in dict.fromkeys(S) if v in who])
        b.macs = each(n, P, lambda j, p: p.rounds(rid=b.rid, **b.told[j]), who if g.p["form"] == "joined" else set(prep))
        return b.macs and (b if hold or g.close(b) else None)

    def close(g, b, points=None, coin=None):
        n, P, prep = g.n, b.P, sorted(set(b.prep))
        if g.p["form"] == "joined":
            return each(n, P, lambda j, p: p.verdict(rid=b.rid, ok=True), b.who)
        out = each(n, P, lambda j, p: p.bare(rid=b.rid, macs=getattr(points, "macs", toward)(b.macs, j), coin=coin), prep)
        b.points = out and {j: points(j, numbers(n, out)) if points else numbers(n, out) for j in b.who}
        b.early = out and each(n, P, lambda j, p: p.checked(rid=b.rid, points=b.points[j]), prep)
        out = b.early and each(n, P, lambda j, p: p.verdict(rid=b.rid, macs=getattr(points, "macs", toward)({l: m[0] for l, m in b.early.items()}, j)), prep)
        return out and (each(n, P, lambda v, p: p.take(rid=b.rid, **b.told[v], points=b.points[v], macs=list(toward(out, v).items())), b.outs) is not None)

    def sign(g, b, a=0, msg=b"m", ctx=b"", approve=True, macs=None, upto=5, start=1, force=False, lie=None, **more):
        """Steps 1 to 5. force replaces a part of psi' by one that passes, and lie(step, j, reply) changes a reply."""
        n, P, S, at = g.n, b.P, list(dict.fromkeys(more.get("S", b.S))), dict(rid=b.rid, a=a)
        word = msg if isinstance(msg, dict) else dict.fromkeys(S, msg)
        say = lambda step, j, r: {k: v for k, v in (lie(step, j, r) if lie else r).items() if k != "sent"}
        tags = lambda out, v: add(n, [m[1][v] for j, m in out.items() if j != v] + [np.zeros(n.m, np.int64)])
        if start == 1:
            [P[j].approve(P[j].disk["keys"][b.kid].get("top", b.kid), ctx, word[j]) for j in S if approve]
            b.out = each(n, P, lambda j, p: p.one(**at, ctx=ctx, msg=word[j], macs=toward(macs or {}, j), **more), S)
            if not b.out or upto == 1:
                return b.out
            one, b.w1 = b.out, add(n, [m[0] for m in b.out.values()])
            b.out, b.parts = each(n, P, lambda j, p: p.two(**at, **say(2, j, dict(w1=b.w1, tag=tags(one, j), sent=one))), S), []
        for _ in g.key(b.kid)["p"]["stages"] if start < 4 else ():
            if not b.out or upto == 2:
                return b.out
            b.parts.append(add(n, b.out.values()))
            two = b.out
            b.out = each(n, P, lambda j, p: p.three(**at, **say(3, j, dict(part=np.full_like(b.parts[-1], Q // 2) if force else b.parts[-1], sent=two))), S)
        if not b.out or upto == 3:
            return b.out
        three, b.psi = b.out, add(n, [m[0] for m in b.out.values()])
        out = each(n, P, lambda j, p: p.four(**at, **say(4, j, dict(psi=b.psi, tag=tags(three, j), sent=three))), S)
        if not out or upto == 4:
            return out
        both = [np.concatenate([n.ev(u), n.ev(m)]) for o, _ in out.values() for u, m in o.values()] + [add(n, [o[i] for _, o in out.values()]) for i in next(iter(out.values()))[1]]
        key = g.key(b.kid)
        return Coordinator(n, key["rho"], key["t"]).five(ctx=ctx, msg=word[S[0]], w1=b.w1, psi=b.psi, g=b.gs[a], u=sum(both)[:n.z.l], m=sum(both)[n.z.l:])
