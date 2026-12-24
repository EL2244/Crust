"""Parts of gyre_variants_inputs.py: the coordinator, which holds no secret, and the judges of plays."""
from _gyre_variants_sign import *

MSG = b"approved"
World.voids = lambda n, groups, k: np.array([[(g, z) in getattr(n, "void", ()) for z in range(k)] for g in range(groups)], np.int64)


class Key:
    """A key generation. bad holds the numbers of corrupt parties, other gives some parties another committee, and lie is that of one corrupt dealer."""

    def __init__(K, net, form="short", M=5, h=1, k=2, N=None, T=None, levels=None, row=ROWS[0], e=6, bad=(0,), other={}, lie=None, dealers=None, hosts=None, change=None):
        K.net, K.r = net, net.ring
        K.com = dict(M=M, h=h, k=k, N=N or M, T=T or h + 1, A=N is None, levels=levels or (k,), form=form, e=e * (form == "band"), row=row if form == "band" else None)
        net.tasks += 1
        K.mem = [Member(net, p, K.com | other.get(p, {}), net.tasks, p in bad) for p in range(M + (N or 0))]
        if lie:
            K.mem[lie[0]].lie = lie[1]
        K.dealt, hs = [x.start() for x in K.mem], K.mem[:M]
        change and change(K)
        K.ok = None not in K.dealt and all([x.take(part={i: d.get(x.me, {}) for i, d in enumerate(K.dealt)}, **(dict(dealers=dealers) if dealers else {})) for x in hs])
        lists = K.ok and [x.combine() for x in hs]
        dg = K.ok and [x.end(lists=lists) for x in hs]
        last = K.ok and None not in dg and [x.seal() for x in hs]
        K.ok = bool(last) and all([x.store(digest=dg[0], macs={a: m[x.me] for a, m in enumerate(last) if a != x.me}) for x in K.mem])
        if K.ok:
            K.rec, K.s1 = K.mem[0].rec, net.key(K.mem[0].run)["s1"]
            K.kid, K.rho, K.t = K.rec["kid"], K.rec["rho"], K.rec["t"]
            K.host = [Host(net, [x.rec], x.corrupt) for x in K.mem]
            for j, old in enumerate(hosts or ()):      # one process serves two keys
                old.recs[K.kid], K.host[j] = K.mem[j].rec, old

    def holder(K, i): return K.host[party(K.com, i)]
    def wins(K, s1): return s1 is not None and bool((s1 % Q == K.s1).all())


class Batch:
    def __init__(b, K, n=1, donors=(), voids=None, unlike={}, shift=None):
        """unlike gives some helpers other donors, numbers of groups or voids, and shift changes one padded point."""
        b.K, b.M, b.k, b.r, net = K, K.com["M"], K.com["k"], K.r, K.net
        net.tasks += 1
        own = lambda j, x, v: unlike.get(j, {}).get(x, v)
        b.p = [Run(K.host[j], K.host[j].recs[K.kid], net.tasks, own(j, "n", n)) for j in range(b.M)]
        b.told, b.ok, all_ = [], False, range(b.M)
        nonces = [x.start(donors=list(own(x.me, "donors", donors))) for x in b.p]
        deal = None not in nonces and [x.names(nonces=nonces) for x in b.p]
        if not deal or None in deal:
            return
        b.rid = b.p[0].rid
        if shift:
            deal[shift[0]][shift[1]][0] = (deal[shift[0]][shift[1]][0] + shift[2]) % Q
        out = [x.dealt(part={i: deal[i][x.me] for i in x.peers}, voids=own(x.me, "voids", net.voids(x.n, b.k) if voids is None else voids)) for x in b.p]
        for name in ("kept", "opened", "last"):
            if any(o is None for o in out) or len({len(o) for o in out}) > 1:
                return
            b.told.append(lanes(out, all_, b.k))
            out = [getattr(x, name)(told=b.told[-1]) for x in b.p]
        b.ok = None not in out and all([x.done(macs={i: out[i][x.me] for i in x.peers}) for x in b.p])
        b.shown = b.ok and b.p[0].shown

    def true(b, g, z, name): return read([x.values(g, range(b.K.com["T"]), b.K.com["levels"][0])[name] for x in b.p], range(b.M), -z)

    def hand(b, S=None, groups=(0,), level=None, senders=None, unlike={}, takers=None):
        """The attempts that all of S take. unlike names another level to some senders."""
        if not b.ok:
            return []
        K, c = b.K, b.K.com
        S, A = list(S or range(c["T"])), list(senders or range(b.M))
        b.req = req = dict(groups=list(groups), S=S, nonces=[K.holder(j).nonce(K.kid) for j in S], level=level or c["levels"][0], senders=A)
        b.sent = [K.host[a].hand(rid=b.rid, req=req | unlike.get(a, {})) for a in A]
        if None in b.sent or not all([K.holder(j).take(kid=K.kid, rid=b.rid, req=req, shown=b.shown, mac=xor_all(m["macs"][j] for m in b.sent)) for j in S]):
            return []
        lab = label(K.host[0], K.rec, b.rid, req, b.shown)
        return [Attempt(b, req, lab, g, z) for g in groups for z in range(b.k) if (lab, g, z) in K.holder(S[-1]).att]


class Attempt:
    def __init__(a, b, req, lab, g, z):
        a.b, a.K, a.r, a.req, a.name, a.S, a.form, a.d = b, b.K, b.r, req, (lab, g, z), tuple(req["S"]), b.K.com["form"], {}
        a.mine = {x: read([m["vals"][g][x] for m in b.sent], req["senders"], -z) for x in b.sent[0]["vals"][g]}
        a.D, a.mark, a.psi, a.m = b.shown[g, z, 1:], (b.rid, g, z), None, None

    def ask(a, name, **msg):
        a.last = {j: getattr(a.K.holder(j), name)(name=a.name, **msg) for j in a.S}
        out = list(a.last.values())
        return None if None in out or any("vouch" in x or x.keys() != out[0].keys() for x in out) else {x: sum(m[x] for m in out) % Q for x in out[0]}

    def chain(a, stage, *parts): a.d[stage] = H("reply", a.d.get(stage - 1, a.d.get(stage - 2)), list(parts))

    def one(a, msg=MSG):
        [a.K.holder(j).approved.add((a.K.kid, msg, a.S)) for j in a.S]
        a.msg, a.d[1], o = msg, H("attempt", a.name, msg), a.ask("round1", msg=msg)
        a.E = o and (o["E"] + a.mine["E"]) % Q
        return bool(o)

    def two(a, E=None):
        K, r = a.K, a.r
        a.Es = a.E if E is None else E
        a.chain(2, a.Es)
        a.w1 = (-a.D - digits(r, a.Es)) % 16
        a.ct = r.hash(K.rho, K.t, a.msg, a.w1)
        a.c = r.ball(a.ct)
        a.e, o = fips.centre(r.by(a.c, fips.power2round(K.t)[1])), a.ask("round2", E=a.Es)
        if o:
            a.low, a.psi = (o["low"] + a.mine["x"] - 16 * r.by(a.c, K.t)) % Q, (o["psi"] + a.mine["xi"]) % Q if "psi" in o else None
        return bool(o)

    def half(a, low=None):
        low = a.low if low is None else low
        a.chain(3, low)
        o = a.ask("half", low=low)
        a.psi = o and (o["psi"] + a.mine["xi"]) % Q
        return bool(o)

    def shown(a, msg=MSG): return a.one(msg) and a.two() and (a.psi is not None or a.half())
    def strip(a, x, d, seeds): return (x - sum(G(len(x), d, j, g) for j, g in zip(a.S, seeds))) % Q

    def three(a, psi=None, low=None, **more):
        psi, low, stage = a.psi if psi is None else psi, a.low if low is None else low, 4 if a.form == "reuse" else 3
        a.chain(stage, *((psi,) if stage == 4 else (psi, low)))
        a.view, o = (psi, low), a.ask("round3", psi=psi, low=low, **more)
        if o and "o" in o:
            a.o = (o["o"] + a.mine["tags"][0] - a.mine["veil"]) % Q
        elif o:
            a.seeds = (o["locks"] + a.mine["tags"]) % Q
            if "nu" in o:
                a.off = offset(a.D) if "offset formed" not in a.K.net.drop else more.get("o", offset(a.D))
                a.on = band(a.r, a.K.holder(a.S[-1]).recs[a.K.kid]["row"], a.off, a.w1, a.e, psi, low)
                a.nu = a.strip(o["nu"] + a.mine["nu"][a.on], a.d[3], a.seeds)
            else:
                a.m = a.strip(o["m"] + (a.mine["nu"][:a.r.ny] if a.form == "band" else a.mine["m"]), a.d[stage], a.seeds)
        return bool(o)

    def test(a, nu=None): return band_test(a.r, a.off, a.w1, a.e, *a.view, a.on, a.nu if nu is None else nu)

    def four(a, nu=None, seeds=None):
        nu, seeds = a.nu if nu is None else nu, a.seeds if seeds is None else seeds
        a.chain(4, nu, seeds)
        o = a.ask("round4", nu=nu, seeds=seeds)
        if o:
            a.chi = weights(a.K.host[0], a.K.rec, a.d, a.on)
            a.o = (o["o"] + delta(a.chi, a.mine["anu"][a.on], a.mine["alpha"], nu) - a.mine["veil"]) % Q
        return bool(o)

    def release(a, o=None, fix=None):
        o, stage = a.o if o is None else o, 5 if a.form == "band" else 4
        a.chain(stage, o)
        out = a.ask("release", o=o)
        if out:
            a.locks = (out["locks"] + fmul(a.mine["a"], o[None]) + a.mine["aphi"]) % Q
            a.m = a.strip(out["m"] + (a.mine["nu"][:a.r.ny] if stage == 5 else a.mine["m"]), a.d[stage], fix(a) if fix else a.locks)
        return bool(out)

    def bare(a, j, stage):
        """The lock of the corrupt signer j less its seed."""
        return (a.locks[a.S.index(j)] - seed(a.K.holder(j).recs[a.K.kid], a.d[stage], j, a.locks.shape[1])) % Q

    def opened(a):
        true = a.b.true(*a.name[1:], "nu")[:a.r.ny] if a.form == "band" else a.b.true(*a.name[1:], "m")
        return a.m is not None and bool((a.m == true).all())

    def refused(a):
        """The true values fail the test of the form, which under band opening is read on all places."""
        on = np.ones(a.r.ny + a.r.nw, bool)
        if a.form != "band":
            return not (low_test(a.r, a.low, offset(a.D), a.w1, a.e) and high_test(a.r, a.psi))
        return not band_test(a.r, offset(a.D), a.w1, a.e, a.psi, a.low, on, a.b.true(*a.name[1:], "nu"))[0]

    def finish(a):
        K, r = a.K, a.r
        z = (a.psi - a.m) % Q // 8 - Y0 if a.form == "band" else a.psi // 8 - Y0 - unpack(a.m)
        return r.verify(K.rho, K.t, a.msg, a.ct, z, fips.high_bits(r.approx(K.rho, K.t, a.c, z % Q)) != a.w1)

    def sign(a, msg):
        """None if the attempt is refused, else whether the verifier accepts."""
        ok = a.shown(msg) and a.three() and (a.form != "band" or a.test()[0] and a.four()) and (a.form in ("short", "reuse") or a.release())
        return a.finish() if ok else None

    def frees(a, mark=None, req=None, vouches=None, **more):
        v = vouches or a.last
        return all([a.K.host[j].free(mark=mark or a.mark, req=req or a.req, vouches={i: x["vouch"][j] for i, x in v.items() if x and "vouch" in x}, **more) for j in range(a.b.M)])


def pair(K, a, b):
    """Two responses on one nonce give the key."""
    return bool(a) and bool(b) and a.psi is not None and b.psi is not None and bool((a.c != b.c).any()) and K.wins(K.r.over((a.psi - b.psi) * I8 % Q, (a.c - b.c) % Q))


def first(xs, msg=MSG, slot=0):
    a = next((x for x in xs if x.name[2] == slot), None)
    return a if a and a.shown(msg) else None
