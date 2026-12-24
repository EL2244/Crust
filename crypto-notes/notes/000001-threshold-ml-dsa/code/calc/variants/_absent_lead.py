"""The ideal parts and the coordinator for tables_absent_inputs.py. The coordinator sees each message, and a play changes its replies through lie."""
from _absent_places import *


class Stop(Exception):
    """An honest place refused, and the run cannot go on."""


def share(R, values, f, who, seed, *label):
    """Points of a polynomial with these slots, uniform given them."""
    return R.line({**dict(zip(slots(len(values)), values)), **{j: R.draw(seed, len(values[0]), label, j) for j in range(f)}}, who)


class Ideal:
    """The check of rows, and the values of attempts, kits and a generated key. Rows hold if the honest points fix each new wire and give its true slots, or if they do not fix it."""

    def __init__(I, net): I.net, I.got, I.out, I.gen = net, defaultdict(dict), {}, {}
    def give(I, place, b): I.got[b["rid"], b["g"]][place.num] = place, b

    def read(I, got, r, d, pick, at):
        who = sorted(got, key=lambda j: got[j][0].corrupt)[:d + 1]
        return I.net.S.rings[r].line({j: pick(got[j][1]) for j in who}, at)

    def let(I, place, rid):
        b = place.mem["batch"].get(rid)
        if not b or b["at"] != 6: return None
        got, S = I.got[rid, b["g"]], I.net.S
        if any(p.num in b["L"] and p.num not in got and not p.corrupt and rid in p.mem["batch"] for p in I.net.places) or len(got) < len(b["L"]): return None
        if (rid, b["g"]) not in I.out:
            I.out[rid, b["g"]] = I.run(got, b, H("ideal", rid), b["L"], b["f"], b["k"])
        out = I.out[rid, b["g"]]
        return out is not None and place.passed(rid=rid, out=out[place.num])

    def run(I, got, b, seed, L, f, k):
        S, good = I.net.S, sum(not p.corrupt for p, _ in got.values())
        if "mask" in b["pts"]:
            _, r, n, d, equal = b["src"][0]
            R, new, old = S.rings[r], I.read(got, r, d, lambda x: x["K"], slots(d - f + 1)), I.read(got, r, f, lambda x: x["s"][r], [-1])[-1]
            kz = b["req"]["kz"]
            want = [old] * k if equal else list(np.concatenate([S.turn(old, t).reshape(-1, kz) for t in range(kz)]).T) + [R.zero(n)] * (d - f + 1 - kz)
            if good > d and not all(R.same(x, y) for x, y in zip(new.values(), want)): return None
        one = lambda R, v, *at: share(R, [v], f, L, seed, *at)
        if b["kind"] == "attempts":
            K, made = I.read(got, 0, f + k - 1, lambda x: x["K"], slots(k)), [None] * k
            true = I.net.pubs[got[L[0]][0].disk["store"][b["kid"]]["t"]].parts[0]
            I.net.bad += ["false u"] * any(not S.rings[0].same(K[t], true) for t in slots(b["req"]["count"]))
            made = [S.nonce(seed, i, K[-1 - i]) for i in range(k)]
            x = share(S.rings[0], [m[0] for m in made], f, L, seed, "x")
            u, coin = ([one(R, v(i), w, i) for i in range(k)] for R, v, w in ((S.rings[0], lambda i: made[i][1], "u"), (S.K, lambda i: S.K.draw(seed, S.K.deg, "coin", i), "coin")))
            blind = [[one(S.K, S.K.draw(seed, S.K.deg, "blind", i, o), "blind", i, o) for o in range(got[L[0]][0].p["T"])] for i in range(k)]
            return {j: [dict(x=x[j], u=u[i][j], coin=coin[i][j], blinds=[y[j] for y in blind[i]]) for i in range(b["req"]["count"])] for j in L}
        if b["kind"] == "kits":
            kits = [S.kit(seed, i) for i in range(b["req"]["count"])]
            I.kits = {(b["g"], i): x for i, x in enumerate(kits)} | getattr(I, "kits", {})
            pts = [{w: v is not None and one(S.K if w == "b" else S.rings[1], v, w, i) for w, v in x.items()} for i, x in enumerate(kits)]
            return {j: [{w: v and v[j] for w, v in x.items()} for x in pts] for j in L}
        if b["kind"] == "gen1": I.gen[b["rid"]] = S.key()
        if b["kind"] == "gen2":
            key = I.gen[b["one"]["rid"]]
            equal, pts = share(S.K, [key.parts[2]] * k, f, L, seed, "equal"), [one(S.K, v, i) for i, v in enumerate(key.parts)]
            return {j: dict(equal=equal[j], pts=[x[j] for x in pts], rho=key.rho, t=key.t) for j in L}
        return dict.fromkeys(L, ())


def profile(N, f, T, kz=None, chain=1, cap=999, nc=9, **panel):
    top = (N + 1 - 2 * f) // 2
    return dict(**panel, N=N, f=f, T=T, kmax=top, kz=kz or {k: tuple(z for z in (1, 2, 4) if z <= top and f + z <= T) for k in range(1, top + 1)}, chain=chain, cap=cap, nc=nc, dealer=b"dealer")


class Com:
    """A committee: a description and its places. Cheaters follow the code with no test."""

    def __init__(K, net, prof, C=(), order=None, machines=None, key=None, caps=(9, 3), take=True):
        K.net, K.S, K.prof, K.N, K.f, K.T, K.all, K.order, K.caps = net, net.S, prof, prof["N"], prof["f"], prof["T"], list(range(prof["N"])), order, caps
        net.ideal = getattr(net, "ideal", None) or Ideal(net)
        K.m = {j: (machines or {}).get(j) or Machine(net, (order, j), j in C) for j in K.all}
        K.p = {j: m.draw(j, order, caps=caps) for j, m in K.m.items()}
        K.desc = dict(profile=prof, keys={j: p.ek for j, p in K.p.items()}, tell={j: p.vk for j, p in K.p.items()}, order=order, caps=caps, rho=key and key.rho, t=key and key.t)
        K.dsc, K.runs, K.key, K.links = H("dsc", K.desc), [], key, {j: p.disk["link"] for j, p in K.p.items()}
        K.taken = take and all([p.take(desc=K.desc) for p in K.p.values()])

    def good(K, L=None): return [j for j in L or K.all if not K.p[j].corrupt]
    def every(K, L, act):
        out = {j: K.net.show(act(K.p[j])) for j in L}
        if any(out[j] is None for j in L): raise Stop
        return out

    def run(K, members=None, star=None, admit=(), who=None, say=None):
        L = members or K.all
        who = who or {j: K.p[j] for j in L}
        go = lambda act: {j: K.net.show(act(j, p)) for j, p in who.items()}
        salts = go(lambda j, p: p.run0(members=L, star=star or L))
        cts = go(lambda j, p: p.run1(salts=[salts.get(l) or ZERO for l in L], say=say or {}))
        macs = go(lambda j, p: p.run2(cts={l: x[j] for l, x in cts.items() if x and j in x}))
        names = go(lambda j, p: p.run3(macs={l: x[j] for l, x in macs.items() if x and j in x}))
        if None in names.values(): raise Stop
        [p.admit(name=names[j], use=u) for j, p in who.items() for u in admit]
        K.runs.insert(0, names[L[0]])
        return names[L[0]]

    def deal(K, key=None, L=None, turns=(), dealer=b"dealer", to=None):
        key, L, seed, R = key or K.S.key(), L or K.all, K.net.rng.bytes(32), K.S.rings
        pts = [share(R[i], [v], K.f, L, seed, i) for i, v in enumerate(key.parts)]
        sets = [[share(R[2], list(K.S.turn(key.parts[2], t).reshape(-1, z).T), K.f, L, seed, z, t) for t in range(z)] for z in turns]
        if dealer == K.prof["dealer"]:      # the network records each message under the key of its link, also one that it holds back
            K.net.show([R[i].add(x[j], R[i].draw(K.links[j], len(x[j]), "link", H(seed), i)) for i, x in enumerate(pts) for j in L])
        runs = list(K.runs)
        K.late = lambda to: K.every(to, lambda p: p.deal(dealer=dealer, salt=H(seed), rho=key.rho, t=key.t, L=L, runs=runs, pts=[x[p.num] for x in pts], turns=[[y[p.num] for y in x] for x in sets]))
        out = K.late(to or L)
        K.kid, K.key = out[(to or L)[0]], key
        return K.kid

    def reseat(K, num, rank=2, machine=None, admit=None):
        K.m[num] = machine or Machine(K.net, (K.order, num, rank))
        K.p[num] = K.m[num].draw(num, K.order, rank, K.caps)
        if not K.p[num].take(desc=K.desc): raise Stop
        K.every([j for j in admit or K.all if j != num], lambda p: p.seat(label=K.p[num].disk["label"], ek=K.p[num].ek))

    def true(K, kid=None, key=None):
        """Whether the honest places store points of the key, on polynomials of degree f."""
        st = {j: K.p[j].disk["store"][kid or K.kid] for j in K.good() if (kid or K.kid) in K.p[j].disk["store"]}
        for i, R in enumerate(K.S.rings):
            line = R.line({j: st[j]["pts"][i] for j in list(st)[:K.f + 1]}, list(st) + [-1])
            if not R.same(line[-1], (key or K.key).parts[i]) or not all(R.same(line[j], x["pts"][i]) for j, x in st.items()): return False
        return all(x["t"] == (key or K.key).t for x in st.values())


class Batch:
    """The coordinator of one batch among the places in who."""

    def __init__(B, K, req, who, lie=None, say=None, salts="salts", loose=False):
        B.K, B.net, B.S, B.who, B.lie, B.loose, B.req = K, K.net, K.S, dict(who), lie or {}, loose, req
        B.L = req["O"] if salts == "olds" else req["L"]
        B.one = B.go(lambda j, p: p.join(req=B.do("req", req, j), say=say or {}))
        if not B.who: raise Stop
        B.joined = dict(B.who)
        B.b = lambda j: B.joined[j].mem["batch"][B.rid[j]]
        B.rid = {j: list(p.mem["batch"])[-1] for j, p in B.who.items()}
        x = B.b(next(iter(B.who)))
        B.x = dict({y: x.get(y) for y in ("src", "f", "k", "test", "T")}, pts=set(x["pts"]))      # the public sizes of the program

    def do(B, name, v, *more): return B.lie[name](v, *more, B) if name in B.lie else v

    def go(B, act):
        out = {j: B.net.show(act(j, p)) for j, p in B.who.items()}
        if None in out.values():
            if not B.loose: raise Stop
            B.who = {j: p for j, p in B.who.items() if out[j] is not None}
        return {j: x for j, x in out.items() if x is not None}

    def sums(B, macs, j, who=None): return xors([macs[l][j] for l in who or B.L if l != j and j in macs.get(l, ())])

    def deal(B):
        L, f, cut = B.L, B.x["f"], defaultdict(dict)
        for name, r, n, d, equal in B.x["src"]:
            R, rows = B.S.rings[r], len(L) - f
            lists, zero = {a: B.one[a]["lists"][name] for a in B.one}, R.zero(-(-n // rows))
            gap = [mix(R, [lists[a]["gap"][t] if a in lists else zero for a in L], rows, n) for t in range(B.x["k"])] if equal else []
            Q = R.line({**dict(zip(slots(len(gap)), gap)), **dict.fromkeys(L[:f], R.zero(n))}, L) if equal else dict.fromkeys(L, R.zero(n))
            for j in L:
                cut[j][name] = B.S.const(R.sub(Q[j], mix(R, [lists[a]["off"][j] if a in lists and a != j else zero for a in L], rows, n)))
        cut = B.do("slices", cut)
        B.two = B.go(lambda j, p: p.dealt(rid=B.rid[j], total=B.do("join", B.sums({a: x["macs"] for a, x in B.one.items()}, j), j), slices=cut[j]))
        cut = dict.fromkeys(L)
        if "mask" in B.x["pts"]:
            _, r, n, d, equal = B.x["src"][0]
            R, sent = B.S.rings[r], [x["terms"] for x in B.two.values() if x["terms"]]
            e = B.do("place", [B.S.const(R.total(list(x))) for x in zip(*sent)])
            cut = B.do("cut", R.line({**dict(zip(slots(d - f + 1), e * B.x["k"] if equal else e)), **dict.fromkeys(L[:f], R.zero(n))}, L))
        B.notes = B.go(lambda j, p: p.placed(rid=B.rid[j], cut=cut[j]))
        return B

    def reply(B, sent, j, who, shape, name):
        pts = [[B.S.const(sent[l]["pts"][i]) if l in sent else B.S.rings[r].zero(B.S.rings[r].deg) for l in who[:d + 1]] for i, (r, d) in enumerate(shape)]
        return B.do(name, dict(pts=pts, total=B.sums({a: x["macs"] for a, x in sent.items()}, j, who)), j, sent)

    def check(B):
        echo = B.go(lambda j, p: p.noted(rid=B.rid[j], notes=B.do("notes", [B.notes.get(l, ZERO) for l in B.L], j)))
        B.form = B.go(lambda j, p: p.echoed(rid=B.rid[j], total=B.do("echo", B.sums(echo, j), j, echo)))
        held = B.L if B.lie.get("hold") is True else B.lie.get("hold", ())      # a play may hold the list of Form back from all or from some, who then neither pass nor refuse
        B.go(lambda j, p: j in held or p.formed(rid=B.rid[j], **B.reply(B.form, j, B.L, B.x["test"], "form")))
        return B

    def end(B):
        B.out = B.go(lambda j, p: B.net.ideal.let(p, B.rid[j]) or None)
        B.g = next(iter(B.out.values()), None)
        return B


def ask(K, kind, L, k, use=None, runs=None, who=None, **more):
    use, who = use or ("kid", K.kid), who or {j: K.p[j] for j in L}
    salts = {j: K.net.show(p.salt(use=use)) for j, p in who.items()}
    return dict(kind=kind, use=use, L=L, k=k, runs=K.runs if runs is None else runs, salts=[salts.get(j) or ZERO for j in L], **more), who


def batch(K, kind, L, k, lie=None, say=None, loose=False, **more): return Batch(K, *ask(K, kind, L, k, **more), lie, say, loose=loose).deal().check().end()
def turns(K, L, k, kz, **x): return batch(K, "turns", L, k, kz=kz, **x).g
def kits(K, L, n=1, **x): return [(g, i) for g in [batch(K, "kits", L, 1, count=n, **x).g] for i in range(n)]


def attempts(K, L, k, kz, n=1, load=None, say=None, **x):
    B = batch(K, "attempts", L, k, kz=kz, load=load, count=n, **x)
    return committed(B, n, say)


def committed(B, n, say=None):
    S, sent, out = B.S, B.go(lambda j, p: p.commit(rid=B.rid[j], say=say or {})), []
    for i in range(n):
        sums = [np.sum([x[i, part] for x in sent.values() if (i, part) in x], 0) for part in range(S.parts)]
        e, w = S.gather([S.const(x) if part else x for part, x in enumerate(sums)], B.x["T"])
        B.go(lambda j, p: p.take_w(item=(B.g, i), w=w))
        out.append(Box(name=(B.g, i), coin=(B.g, "coin", i), e=e, w=w, sent=sent, load=B.req["load"] or B.g))
        B.net.bad.append("commit")
    return out


class List:
    """The coordinator of one list."""

    def __init__(x, K, S, msg, pos, turns, coin=None, kid=None, runs=None, lie=None, approve=True, who=None):
        x.K, x.net, x.A, x.S, x.msg, x.pos, x.lie, x.kid, x.z, x.sig = K, K.net, K.S, S, msg, pos, lie or {}, kid or K.kid, {}, None
        x.name, x.who, F = coin or pos[0][0].coin, who or S, K.S.K
        for j in x.who:
            p = K.p[j]
            if approve: p.approve(kid=x.kid, msg=msg)
            if p.corrupt: [y.update(mark="free") for y in p.mem["items"].values() if y["mark"] != "held"]
        names = [(a.name, k) for a, k in pos]
        x.one = K.every(x.who, lambda p: p.list(kid=x.kid, S=S, msg=msg, coin=x.name, pos=names, runs=x.do("runs", K.runs if runs is None else runs, p.num), turns=x.do("turns", turns, p.num)))
        x.coin = x.A.const(F.total(list(x.one.values())))

    def do(x, name, v, *more): return x.lie[name](v, *more, x) if name in x.lie else v
    def st(x, j): return x.K.p[j].mem["lists"][x.name]      # the whole record of the list; this class reads its digests and picks, which are public

    def number(x):
        A, F, R, f = x.A, x.A.K, x.A.rings[1], x.K.f
        two = x.K.every(x.who, lambda p: p.number(name=x.name, coin=x.do("coin", x.coin, p.num)))
        x.xi = {l: A.const(F.total([m["terms"][x.S.index(l)] for m in two.values()])) for l in x.who}
        x.d, x.picks = {j: x.st(j)["d"] for j in x.who}, x.st(x.who[0])["picks"]
        open_ = lambda j, use, xi: x.net.show(H("seal", x.net.raw(xi), (use, x.d[j], j)))
        x.pts = {j: [A.const(R.sub(y, R.draw(open_(j, "wrap", x.xi[j]), 1, i))) for i, y in enumerate(m["wrap"])] for j, m in two.items()}
        x.ch, x.open = {j: open_(j, "chain", x.xi[j]) for j in x.who}, open_
        x.P = [list(R.line({j: x.pts[j][i] for j in x.who[:f + 1]}, [-1] + x.S[:f]).values()) for i in range(len(x.pos))]
        return x

    def release(x, count=1):
        A, F, R, at = x.A, x.A.K, x.A.rings[2], 0
        while at < len(x.pos) and not x.z:
            n = min(count, len(x.pos) - at)
            ahead = {j: x.st(j) for j in x.who}
            sent = x.K.every(x.who, lambda p: p.next(name=x.name, count=n) if at else p.release(name=x.name, xi=x.do("xi", x.xi[p.num], p.num), P=x.do("P", x.P, p.num), count=n))
            x.d = {j: l["d"] for j, l in ahead.items()}
            for i in range(at, at + n):
                body = {j: cover(A, m[i - at], x.net.F(x.ch[j], "body", x.d[j], i), -1) if m[0]["next"] else m[i - at] for j, m in sent.items()}
                add = lambda use, l: A.const(F.total([b[use][x.S.index(l)] for b in body.values()]))
                seal = lambda j, use: x.net.show(H("seal", x.net.raw(add(use, j)), (use, x.d[j], i, j)))
                x.Z = {j: R.sub(b["z"], R.draw(seal(j, "lock"), len(b["z"]))) for j, b in body.items()}
                kz = A.n // len(x.Z[x.who[0]])
                z = R.add(np.array(list(R.line(x.Z, slots(kz)).values())).T.ravel(), x.pos[i][0].e)
                x.sig = A.finish(x.K.key.t, x.msg, z, x.picks[i], x.pos[i][0].w)
                x.net.bad += ["refused"] * (x.sig is False)      # the stock verifier refused a response of the right format
                fits = R.line({j: x.Z[j] for j in x.who[:-1]}, x.who[-1:])[x.who[-1]]
                if x.sig or R.same(fits, x.Z[x.who[-1]]) and len(x.who) > x.K.f + kz:
                    x.z[i], keys = z, {j: add("lock", j) for j in x.who}
                    break
                if body[x.who[0]]["next"]:
                    x.ch = {j: x.net.show(H(x.ch[j], seal(j, "next"))) for j in x.who}
            at += n
        if x.K.prof["chain"] > 1:
            [x.K.p[j].show(name=x.name, i=min(x.z, default=0), key=keys[j] if x.z else F.zero(F.deg)) for j in x.who]
        return x


def sign(K, L, S, k, kz, set_, msg, load=None, kid=None, count=1, approve=True):
    """Lists on fresh items until one gives a signature."""
    n, ready, use = K.prof["chain"], [], ("kid", kid or K.kid)
    for tries in range(1, 40):
        while len(ready) < n + (n > 1):
            ready += attempts(K, L, k, kz, k, load, use=use)
        if not approve: K.every(S, lambda p: p.report(kid=use[1]))
        pos, spare, ready = list(zip(ready[:n], kits(K, L, n, use=use))), ready[n] if n > 1 else ready[0], ready[n:]
        x = List(K, S, msg, pos, set_, spare.coin, use[1], approve=approve).number().release(count)
        back = [a for a, _ in pos if K.p[S[0]].mem["items"][a.name]["mark"] == "free"]
        [K.p[j].spend(names=[spare.coin] + [y for a, k_ in pos if a not in back for y in (a.name, k_)]) for j in L]
        ready = [a for a in back + ready if n == 1 or K.p[S[0]].mem["items"][a.name]["mark"] == "free"]
        if n > 1: ready = [a for a in ready if a is not spare] + attempts(K, L, k, kz, 1, load, use=use)
        if x.sig: return x.sig


def repair(K, O, R, kid=None, lie=None, key=None, prof=None, who=None, runs=None, loose=False):
    kid, key, L = kid or K.kid, key or K.key, sorted(set(O) | set(R))
    B = Batch(K, *ask(K, "repair", L, 1, ("repair", kid), runs, who, O=O, R=R, rho=key.rho, t=key.t, profile=prof or K.prof), lie, loose=loose).deal().check()
    f, rings, back, B.who = B.x["f"], K.S.rings, [l for l in R if l in B.joined], B.joined
    V = {j: K.net.show(B.who[j].give(rid=B.rid[j])) for j in O if j in B.who and j not in R}
    some = [j for j in V if V[j] is not None][:f + 1]
    if not back or len(some) <= f: raise Stop
    B.V = B.do("V", {l: [K.S.const(X.line({j: V[j][i] for j in some}, [l])[l]) for i, X in enumerate(rings)] for l in R})
    hashes = B.do("hashes", [H("taken", B.b(back[0])["g"], K.net.raw(B.V[l])) for l in R])
    took = {l: B.who[l].given(rid=B.rid[l], V=B.V[l], hashes=hashes) for l in back}
    W = {j: K.net.show(B.who[j].vouch(rid=B.rid[j], hashes=hashes)) for j in V}
    B.do("late", 0)
    return {l: B.who[l].tested(rid=B.rid[l], **B.reply({j: w for j, w in W.items() if w}, l, O, B.x["test"], "W")) for l in back}


def back(K, O, R, **x):
    """A star run, its admission and a repair."""
    K.run(sorted(j for j in K.all if not K.p[j].gone), R, [K.kid, ("repair", K.kid)])
    return repair(K, O, R, **x)


class Move:
    def __init__(x, A, B, O, L, lie=None, kid=None, runs=None, old=None, olds=None, loose=False):
        x.A, x.B, x.O, x.L, x.lie, x.kid, x.net, x.S, olds = A, B, O, L, lie or {}, kid or A.kid, A.net, A.S, olds or {j: A.p[j] for j in O}
        pis = [p.move_out(kid=x.kid, dsc=A.dsc, new=B.desc) for p in olds.values()] + [B.p[j].move_in(kid=x.kid, dsc=A.dsc) for j in L]
        if None in pis: raise Stop
        use = ("move", pis[0])
        [B.p[j].admit(name=r, use=use) for j in L for r in B.runs if r in B.p[j].disk["runs"]]
        salts = {j: x.net.show(p.salt(use=use)) for j, p in olds.items()}
        x.req, who = ask(B, "new", L, 1, use, runs, O=O, old=A.runs if old is None else old, olds=[salts[j] for j in O])
        x.req = x.do("req", x.req)
        x.new = Batch(B, x.req, who, x.lie.get("new"), loose=loose)
        x.old = Batch(A, {**x.req, "kind": "old"}, olds, x.lie.get("old"), salts="olds", loose=loose)
        if len(x.new.rid) < len(L): raise Stop
        x.new.deal().check(), x.old.deal().check()

    def do(x, name, v, *more): return x.lie[name](v, *more, x) if name in x.lie else v
    def total(x, sent): return [x.S.const(R.total([sent[j][i] for j in set(x.O)])) for i, R in enumerate(x.S.rings)]
    def go(x, act): return x.B.every(x.L, lambda p: act(p, x.new.rid[p.num]))

    def shift(x):
        x.sent = x.go(lambda p, rid: p.shift(rid=rid, old=x.old.b(x.O[0])["g"]))
        x.delta = x.total(x.sent)
        return x

    def blind(x, delta=None):
        x.e = x.total(x.go(lambda p, rid: p.shifted(rid=rid, delta=delta or x.delta)))
        return x

    def last(x, e=None):
        x.mu = x.go(lambda p, rid: p.blinded(rid=rid, e=e or x.e))
        return x

    def store(x, to=None):
        out = {j: x.B.p[j].last(rid=x.new.rid[j], **x.new.reply(x.mu, j, x.L, x.new.x["test"], "last")) for j in to or x.L}
        x.B.kid, x.B.key = next((k for j, k in out.items() if k and not x.B.p[j].corrupt), None), x.A.key
        return x.B.kid

    def all(x): return x.shift().blind().last().store()


def marks(K, L):
    echo = K.every(L, lambda p: p.echo(kid=K.kid))
    return K.every(L, lambda p: p.mark(kid=K.kid, total=xors([m[p.num] for l, m in echo.items() if l != p.num])))


def trigger(K, L, S=None):
    """Turns, a first batch and the signed report."""
    S = S or L[:K.T]
    msg = report(K.dsc, K.order, K.kid, K.key.rho, K.key.t)
    return msg, sign(K, L, S, 1, 1, turns(K, L, 1, 1), msg, approve=False)


def born(net, prof, C=(), order=None, turns=(), L=None, **x):
    K = Com(net, prof, C, order, **x)
    K.run(admit=["deal"])
    K.deal(turns=turns, L=L)
    return K


def make(K, L, k=2):
    """Key generation up to its last list. Gives a function that hands this list to some holders."""
    go = lambda kind: Batch(K, *ask(K, kind, L, k, ("gen", 0))).deal().check().end()
    B = go("gen1") and go("gen2")
    def give(to):
        K.kid = K.every(to, lambda p: p.generated(rid=B.rid[p.num], **B.reply(B.out, p.num, L, [(2, K.f + k - 1)], "list")))[to[0]]
        K.key = K.net.pubs[K.p[to[0]].disk["store"][K.kid]["t"]]
        return K.kid
    return give


def heir(A, C=(), order=None, stay=None, prof=None, key=None, members=None):
    """The next committee, on the machines of A but for newcomers."""
    B = Com(A.net, prof or A.prof, C, order or A.order + 1, {j: A.m[j] for j in (A.all if stay is None else stay)}, key or A.key, A.caps)
    B.run(members)
    return B
