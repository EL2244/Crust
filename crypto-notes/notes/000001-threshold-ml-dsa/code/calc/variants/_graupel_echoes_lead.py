"""The coordinator for graupel_echoes_inputs.py, and what the adversary computes from messages."""
from _graupel_echoes_party import *

P0, MOD = PR[0], lambda n: np.array(rows(Q0)[n][2])[:, None]
def field(out, f): return {i: x[f] for i, x in out.items()}
def total(out, f=None): return sum(x if f is None else x[f] for x in out.values()) % PM
def every(who): return Each({i: i for i in who})


class Make:
    """Key generation. snap keeps copies of all processes, log the messages."""

    def __init__(r, net, T, N, C=(), form="B", sources={}):
        r.net, r.T, r.N, r.C, r.form = net, T, N, set(C), form
        r.who = {i: Place(net, i, i in C, sources.get(i)) for i in range(1, N + 1)}
        r.com = dict(T=T, N=N, name="first", keys=[p.ek for p in r.who.values()])
        for p in r.who.values():
            p.told["generate"] = (r.com, form)
        r.blank = {i: twin(p) for i, p in r.who.items()}      # images of the stores before any run
        r.ups = [i for i in range(1, T + 1) if i not in r.C]

    def begin(r, strings={}, form=None):
        """Rounds 0 to 23, until both bits are 1. Parties with no string named get a new one."""
        for _ in range(60):
            g = r.log = dict(task=task_of(r.net, r.com, form or r.form), strings={i: strings.get(i) or r.net.rng.bytes(64) for i in r.who})
            if not (out := ask(r.who, "admit", task=g["task"], i=every(r.who), string=Each(g["strings"]))):
                return False
            g["nonces"] = list(out.values())
            g["cts"] = mail(ask(r.who, "r1", nonces=g["nonces"]), "cts", r.who)
            g["final"] = mail(ask(r.who, "final", cts=g["cts"]), "tags", r.who)
            out = ask(r.who, "r23", tags=g["final"])
            r.sid, g["m23"] = H("sid", g["task"], g["nonces"]), dict(open=total(out, "open"), coin=total(out, "coin"))
            if list(g["m23"]["open"][NX:NX + 2]) == [1, 1]:
                r.o = centred(g["m23"]["open"][:NX], PM)
                return True
        return False

    def echo(r, who, name, out):
        """Hands on the tags of a new round, if there are any, and gives the bodies of the next round."""
        if out and any("tags" in x for x in out.values()):
            r.log[name] = mail(out, "tags", who)
            out = ask(who, name, tags=r.log[name])
        return out and field(out, "body")

    def run(r, strings={}, form=None, stop=None):
        if not r.begin(strings, form):
            return False
        g, who, r.snap = r.log, r.who, {23: {i: twin(p) for i, p in r.who.items()}}
        if not (up := r.echo(who, "e24", ask(who, "r24", **g["m23"]))):
            return False
        g["up"], ups = up, [x for x in up.values() if x]
        if stop == 24:
            return True
        if not ask(who, "table", ct0=[sum(x["ct0"][n] for x in ups) % MOD(n) for n in range(NR)], t=sum(x["t"] for x in ups) % q, points=mail(up, "points", who)) or not (out := ask(who, "r25")):
            return False
        g["c2"], r.snap[25] = total(out), {i: twin(p) for i, p in who.items()}
        if not (out := r.echo(who, "e26", ask(who, "r26", coin=g["c2"]))):
            return False
        g["pr"] = out
        if not ask(who, "lengths", pr=[sum(x["pr"][n] for x in out.values() if x["pr"]) for n in range(NR)], masks=total(out, "masks")) or not (out := ask(who, "r27")):
            return False
        if not (out := ask(who, "r28", coin=total(out))) or not (out := ask(who, "sums", J=total(out, "J"), tags=mail(out, "tags", who))) or not (coin := ask(who, "r29")):
            return False
        if not (out := ask(who, "r30", coin=total(coin), lists=[np.array(x) for x in out.values()])) or not (out := ask(who, "r31", cms=list(field(out, "cm").values()), tags=mail(out, "tags", who))):
            return False
        return finish(r, ask(who, "r32", opens=list(field(out, "open").values()), tags=mail(out, "tags", who)))

    def recs(r): return {i: p.store[H(r.com), i] for i, p in r.who.items() if (H(r.com), i) in p.store}
    def whole(r): return len(r.recs()) == r.N and all(x["mark"] for x in r.recs().values())
    def theirs(r, name): return sum(part(r.snap[23][c].run["a"], name) for c in r.C)      # the masks of corrupt uploaders
    def true(r, s1): return s1 is not None and r.whole() and (s1 == part(r.net.truth[r.sid], "s")[:16]).all()


class Shift:
    """A resharing from all that a key generation or an earlier resharing stored."""

    def __init__(r, old, S, T, N, C=(), sources={}):
        r.net, r.old, r.S, r.T, r.N = old.net, old, tuple(S), T, N
        r.who = {128 + i: Place(r.net, 128 + i, i in C, sources.get(i)) for i in range(1, N + 1)}
        r.com = dict(T=T, N=N, name=H(old.com), keys=[p.ek for p in r.who.values()])
        r.gone = {j % 128: p for j, p in old.who.items() if j % 128 in S}
        rec = next(iter(old.recs().values()))
        r.gk, r.tab = rec["gk"], rec["table"]
        for p in (r.gone | r.who).values():
            p.told["move"] = (r.gk, old.com, r.com, r.S)

    def run(r, stop=7, strings={}):
        both, request = r.gone | r.who, (H(r.gk), H(r.old.com), H(r.com), r.S)
        g = r.log = dict(tid=H("task", request), strings={i: strings.get(i) or r.net.rng.bytes(48) for i in both})
        a, b = (ask(w, "move", request=request, i=every(w), string=Each(g["strings"]), **m) for w, m in ((r.gone, {}), (r.who, dict(table=r.tab))))
        if not (a and b):
            return False
        g.update(nonces=field(a | b, "nonce"), cts=mail(a | b, "cts", both))
        g["rid"] = H("rid", g["tid"], r.S, g["nonces"])
        if not (out := ask(both, "m2", nonces=g["nonces"], cts=g["cts"])) or not (out := ask(r.gone, "m3", tags=mail(out, "tags", r.gone))):
            return False
        g["points"] = mail(out, "points", r.who)
        if not (out := ask(r.who, "m4", tags=mail(out, "tags", r.who), points=g["points"])) or stop == 4:
            return bool(out)
        g["parts"], r.snap = list(out.values()), {i: twin(p) for i, p in r.who.items()}
        if not (out := ask(r.who, "m5", parts=g["parts"])):
            return False
        g["tags"] = Each({j: {i: x[j] for i, x in out.items() if i != j} for j in r.who})
        g["lists"] = out = ask(r.who, "m6", tags=g["tags"])
        return bool(out) if stop == 6 else finish(r, out and ask(r.who, "m7", lists=list(out.values())))

    def recs(r): return {i - 128: p.store[H(r.com), i - 128] for i, p in r.who.items() if (H(r.com), i - 128) in p.store}
    def whole(r): return len(r.recs()) == r.N and all(x["mark"] for x in r.recs().values())


class Batch:
    def __init__(r, keys, S, C=()):
        r.net, r.S, recs = keys.net, tuple(S), keys.recs()
        r.gk, r.tab, r.who, r.sent = recs[S[0]]["gk"], recs[S[0]]["table"], {i: Host(r.net, i, recs[i], i in C) for i in S}, {i: [] for i in S}

    def hand(r, i, id, name, m):
        r.sent[i].append(r.who[i].hand(id=id, name=name, m=m))
        return r.sent[i][-1]

    def all(r, name, ids, **m):
        out = {i: r.hand(i, ids.get(i, 0), name, m) for i in r.S}
        return None if any(x is None for x in out.values()) else out

    def prepare(r, blocks=3):
        task, r.strings = (H(r.gk), blocks, r.S), {i: r.net.rng.bytes(48) for i in r.S}
        cms = {i: r.hand(i, 0, "p1", dict(task=task, string=r.strings[i])) for i in r.S}
        ops = r.all("p2", {}, cms=cms)
        out = r.all("p3", {}, ops=ops)
        r.block, r.bid = batch(r.net, r.tab, H(task), r.S, blocks, cms, ops)
        r.sums = sum(x["bodies"] for x in out.values()) % q
        r.view0 = H("view-bodies", r.bid, field(out, "cms"), r.sums)
        return r.all("end", {}, cms=field(out, "cms"), sums=r.sums)

    def begin(r, J, msg, ids={}, past=()):
        """R1 and R2. The parties in past have taken R1 in a replay, on attempts whose openers have shown."""
        mu = message(r.gk, msg)
        out, on = {i: r.hand(i, ids.get(i, 0), "r1", dict(bid=r.bid, J=J, msg=msg)) for i in r.S if i not in past}, H("opening-view", r.view0, J, mu)
        if any(x is None for x in out.values()):
            return None
        if not past:
            r.ops = {i: [xor(y, flow(48, "view-mask", on, i, functools.reduce(xor, (o["gate"][i] for l, o in out.items() if l != i)), j)) for j, y in zip(J, x["ops"])] for i, x in out.items()}
        if not (out := r.all("r2", ids, on=on, ops=r.ops)):
            return None
        w = opened(r.bid, r.sums, J, r.ops)
        return dict(J=J, on=on, view=H("view-openers", on, r.ops), w=w, c=[challenge(mu, x) for x in w], v=(sum(out.values()) + 128) % (256 * PV) // 256)

    def close(r, g, ids={}):
        """R3. It keeps the summed locks and responses, and gives the attempts whose decoded strings show a response."""
        if not (out := r.all("r3", ids, on=g["on"], v=g["v"])):
            return None
        g["sums"] = [(sum(x[n][0] for x in out.values()) % 2048, sum(x[n][1] for x in out.values())) for n in range(len(g["J"]))]
        return {j: x for n, j in enumerate(g["J"]) if (x := r.unmask(g, n, strings(g["sums"][n][0], r.S)))}

    def sign(r, J, msg, ids={}, past=()):
        g = r.last = r.begin(J, msg, ids, past)
        return g and r.close(g, ids)

    def unmask(r, g, n, uk):
        """The commitment, challenge and response of the n-th attempt under these unlock strings, if they pass the public test: A z - c t is the commitment less a short vector."""
        z = centred((g["sums"][n][1] - sum(uniform(WIDE, 16, "mask-z", r.bid, g["J"][n], i, uk[i]) for i in r.S) + 128) % WIDE // 256, q)
        return (g["w"][n], g["c"][n], z) if abs(r.rest(g["w"][n], g["c"][n], z)).max() < q // 1000 else None

    def rest(r, w, c, z):
        """The second part of the nonce plus c s2."""
        rho, t = r.gk["pk"]
        return centred(w - matrix(rho)[:, :16] @ z + (turns(c) @ t.reshape(2, 8).T).T.ravel(), q)

    def guess(r, g, n):
        """The unlock strings that draws with no key give."""
        j, view = g["J"][n], H("view-values", g["view"], g["v"])
        src = locked(r.net, r.tab, r.block[j // 7], j % 7, g["c"][n], int(g["v"][n]))[1]
        return {i: flow(32, "draw", b"", i, r.strings[i], ("unlock", j, view, src)) for i in r.S}

    def short(r, s1):
        rho, t = r.gk["pk"]
        return abs(s1).max() <= 4 and abs(centred(t - matrix(rho)[:, :16] @ s1, q)).max() <= 4


def decrypt(net, tab, ok):
    """s1 from the table and the opening key."""
    M = net.halves(tab["seed"], Q0)
    return np.array([(int(x) + DELTA // 2) // DELTA for r in S1 for x in crt([(tab["ct0"][r][n] + M[r, p] @ (ok % p)) % p for n, p in enumerate(PR[:2])])[EVEN]])


def two_matrices(r, coin, up, coin2, up2):
    """s1 from the parts of t of all honest uploaders under two matrices."""
    if not all(up2.get(u) for u in r.ups):
        return None
    A, B = (matrix(H("rho", c))[:, :16] for c in (coin, coin2))
    a = solve(A - B, sum(up[u]["t"] - up2[u]["t"] for u in r.ups), q)[0]
    return centred(part(r.o, "s")[:16] + a + (r.theirs("s") + np.zeros(32, np.int64))[:16], q)


def projections(r, more):
    """s1 from projections under the true coin and false ones. Modulo its special prime a row under the opening key reads the mask on this key alone.
    The row has more errors than projections, and each copy gives six equations on 16 values, as 5,632 stand to 15,360 at true sizes."""
    g, z, p = r.log, 9, PR[4]
    if not all(pr.get(u) for _, pr in more for u in r.ups):
        return None
    D = np.concatenate([(projection(r.sid, g["c2"].tobytes()) - projection(r.sid, c.tobytes()))[:6, :256] for c, _ in more])
    y = np.concatenate([sum(g["pr"][u]["pr"][z] - pr[u]["pr"][z] for u in r.ups)[:6] for _, pr in more])
    a = solve(D @ r.net.halves(H("seed", g["m23"]["coin"]), Q0)[z, p], y - D @ sum(g["up"][u]["ct0"][z][2] for u in r.ups), p)[0]
    return decrypt(r.net, next(iter(r.recs().values()))["table"], centred(part(r.o, "ok") + a + r.theirs("ok"), p))
