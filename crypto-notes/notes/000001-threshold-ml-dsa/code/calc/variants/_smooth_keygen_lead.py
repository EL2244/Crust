"""The coordinator of the toy of key generation. A hook takes the run and an honest reply, and gives the reply that is sent."""
from _smooth_keygen_party import *


def ask(who, name, **m):
    out = {i: getattr(p, name)(**{k: v[i] if isinstance(v, Each) else v for k, v in m.items()}) for i, p in who.items()}
    return None if any(x is None for x in out.values()) else out


class Each(dict):
    """A field with one value for each party."""


def mail(out, field, who): return Each({i: {j: x[field][i] for j, x in out.items() if i in x.get(field, {})} for i in who})


class Gen:
    def __init__(r, net, T, N, C=(), size=5, sizes={}, builds={}, name="first", who=None):
        r.net, r.T, r.N, r.C, r.com = net, T, N, set(C), committee(T, N, name)
        r.who = who or {i: Holder(net, i, i in C, builds.get(i)) for i in range(1, N + 1)}
        r.size = {i: sizes.get(i, size) for i in r.who}
        for i, p in r.who.items():
            p.told["generate"] = (r.com, r.size[i])
        r.honest = [p for p in r.who.values() if not p.corrupt]

    def total(r, out, field=None): return sum(x if field is None else x[field] for x in out.values()) % PM
    def early(r, k): return (lambda out: out and r.total(out))(ask(r.who, "r%d" % (21 + 2 * k)))      # the coin with this number, asked before its round

    def run(r, tries=40, until=None, **hook):
        """Runs until the shares are stored, a run fails after round 24 began, or the tries are used. until picks runs by the bits that open in round 23."""
        for _ in range(tries):
            out = r.once(until, hook)
            if out is not None:
                return out
        return False

    def once(r, until, hook):
        do = lambda name, m: hook[name](r, m) if name in hook else m
        tasks = do("task", Each({i: make_task(r.net, r.com, head(min(r.size[i], 128), p.build)) for i, p in r.who.items()}))
        out = ask(r.who, "admit", task=tasks, i=Each({i: i for i in r.who}))
        if not out:
            return False
        out = ask(r.who, "r23", nonces=list(out.values()))
        r.sid, r.m23 = r.who[1].run["sid"], dict(open=r.total(out, "open"), coin=r.total(out, "coin"))
        if list(r.m23["open"][NX:NX + 2]) != (until or [1, 1]) and max(r.m23["open"][NX:NX + 2]) < 2:
            return None
        r.m23 = do("r23", r.m23)
        r.o, r.seed, r.rho = centred(r.m23["open"][:NX], PM), H("seed", r.m23["coin"]), H("rho", r.m23["coin"])
        r.M = r.net.halves(r.seed, 1048573)
        out = r.up = ask(r.who, "r24", **r.m23)
        if not out:
            return False
        ups = [x for x in out.values() if x]
        mod = lambda n: np.array(rows(1048573)[n][2])[:, None]
        r.m24 = do("r24", dict(ct0=[sum(x["ct0"][n] for x in ups) % mod(n) for n in range(NR)], t=sum(x["t"] for x in ups) % q, points=mail(out, "points", r.who)))
        r.ct0 = [(np.array([phi(r.M, 1048573, n, p, r.o) for p in row[2]]) + r.m24["ct0"][n]) % mod(n) for n, row in enumerate(rows(1048573))]
        if not ask(r.who, "table", **r.m24) or not (out := ask(r.who, "r25")):
            return False
        r.c2 = do("coin2", r.total(out))
        if not (out := ask(r.who, "r26", coin=r.c2)):
            return False
        r.Pi, r.out26 = projection(r.sid, r.c2.tobytes()), out
        r.m26 = do("r26", dict(pr=[sum(x["pr"][n] for x in out.values() if x["pr"]) for n in range(NR)], masks=r.total(out, "masks")))
        if not ask(r.who, "lengths", **r.m26) or not (out := ask(r.who, "r27")):
            return False
        r.c3 = do("coin3", r.total(out))
        if not (out := ask(r.who, "r28", coin=r.c3)):
            return False
        r.J = r.total(out, "J")
        r.m28 = do("r28", dict(J=r.J, tags=mail(out, "tags", r.who)))
        if not (out := ask(r.who, "sums", **r.m28)) or not (coin := ask(r.who, "r29")):
            return False
        r.lists = out
        r.m29 = do("r29", dict(coin=r.total(coin), lists=[np.array(x) for x in out.values()]))
        if not (out := ask(r.who, "r30", **r.m29)):
            return False
        do("r30", out)
        if not (out := ask(r.who, "r31", **do("cms", dict(cms=[x["cm"] for x in out.values()], tags=mail(out, "tags", r.who))))):
            return False
        out = ask(r.who, "r32", **do("r31", dict(opens=[x["open"] for x in out.values()], tags=mail(out, "tags", r.who))))
        return finish(r, out)

    def weights(r, coin, pr=None, t=None):
        """The claims of a coin, which anyone can form."""
        t = (matrix(r.rho) @ (part(r.o, "s") % q) + r.m24["t"]) % q if t is None else t
        return weights(r.net, r.sid, coin, 1048573, dict(seed=r.seed, ct0=r.ct0), t, r.rho, r.m26["pr"] if pr is None else pr, r.Pi)

    def stored(r): return [p.store[H(r.com), i] for i, p in r.who.items() if not p.corrupt and (H(r.com), i) in p.store]


def finish(r, out):
    if out:
        for i, p in r.who.items():
            if (H(r.com), i % 128) in p.store:
                p.mark(place=(H(r.com), i % 128), tags={j: x[i] for j, x in out.items() if j != i})
    return bool(out)


class Move:
    def __init__(r, gen, S, T, N, C=(), builds={}, name="second", gk=None):
        r.gen, r.net, r.S, r.T, r.N, r.com = gen, gen.net, tuple(S), T, N, committee(T, N, name)
        rec = gen.stored()[0]
        r.gk, r.tab = rec["gk"], rec["table"]
        r.old, r.who = {j: gen.who[j] for j in S}, {128 + i: Holder(r.net, 128 + i, i in C, builds.get(i)) for i in range(1, N + 1)}
        r.M = r.net.halves(r.tab["seed"], 1048573)
        r.tell()

    def tell(r):
        """The operators tell the request."""
        for p in (r.old | r.who).values():
            p.told["move"] = (r.gk, r.gen.com, r.com, r.S)

    def run(r, table=None, **hook):
        do = lambda name, m: hook[name](r, m) if name in hook else m
        request, both = (H(r.gk), H(r.gen.com), H(r.com), r.S), r.old | r.who
        r.used = table or r.tab
        a, b = ask(r.old, "move", request=request, i=Each({j: j for j in r.old})), ask(r.who, "move", request=request, i=Each({i: i for i in r.who}), table=r.used)
        if not (a and b and (out := ask(both, "m2", nonces=a | b))):
            return False
        r.rid = H("rid", H("task", request), r.S, a | b)
        if not (out := ask(r.old, "m3", **do("m3", dict(tags=Each({j: {i: x[j] for i, x in out.items() if i != j} for j in r.old}))))):
            return False
        if not (out := ask(r.who, "m4", **do("m4", dict(tags=mail(out, "tags", r.who), points=mail(out, "points", r.who))))):
            return False
        r.m5 = do("m5", dict(parts=list(out.values())))
        if not (out := ask(r.who, "m5", **r.m5)):
            return False
        if not (out := ask(r.who, "m6", **do("m6", dict(tags=Each({j: {i: x[j] for i, x in out.items() if i != j} for j in r.who}))))):
            return False
        r.lists = out
        return finish(r, ask(r.who, "m7", **do("m7", dict(lists=list(out.values())))))

    def stored(r): return [p.store[H(r.com), i - 128] for i, p in r.who.items() if not p.corrupt and (H(r.com), i - 128) in p.store]
    def at0(r): return crt(np.array([through({i - 128: x[n] for i, x in list(r.lists.items())[:r.T]}, 0, p) for n, p in enumerate(PR[:2])]))


def false_shares(r, ok):
    """T or more honest parties stored shares that do not lie on one polynomial through the opening key."""
    got = {i % 128: p.store[H(r.com), i % 128]["share"] for i, p in r.who.items() if not p.corrupt and (H(r.com), i % 128) in p.store}
    if len(got) < r.T:
        return False
    first = list(got)[:r.T - 1]
    return any((through({0: ok % p} | {i: got[i][n] for i in first}, j, p) != got[j][n]).any() for j in got if j not in first for n, p in enumerate(PR[:2]))


def harm(r):
    """What honest parties stored in a key generation, against the true secrets."""
    x, out, recs = r.net.truth.get(getattr(r, "sid", None)), set(), r.stored()
    for rec, p in zip(recs, r.honest):
        errs = r.net.errors(x, rec["table"], p.build.get("q0", 1048573))
        tests = dict(row=any(e is None or abs(e).max() > 2**24 or int(e @ e) > error2(len(e), r.T) for e in errs), key=(rec["gk"]["pk"][1] != matrix(rec["gk"]["pk"][0]) @ (part(x, "s") % q) % q).any(),
                     seed=abs(part(x, "k")).sum() > WEIGHT, test=part(x, "a")[0] > KEYCAP, size=rec["table"]["head"][0] != r.size[p.name], dead=rec["table"]["head"][0] < r.T)
        out |= {k for k, v in tests.items() if v}
    out |= {"share"} if recs and false_shares(r, part(x, "ok")) else set()
    out |= {"split"} if len({H(rec["gk"]) for rec in recs}) > 1 else set()
    return out | ({"two heads"} if len({H(rec["gk"]) for rec in recs}) < len({rec["table"]["head"] for rec in recs}) else set())
