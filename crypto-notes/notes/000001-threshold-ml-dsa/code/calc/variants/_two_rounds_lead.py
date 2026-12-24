"""The coordinator for two_rounds_inputs.py. It reads messages and the state of corrupt parties, and copies public digests from a holder."""
from _two_rounds_parties import *


class World(Net):
    def __init__(W, seed=0, drop=()):
        super().__init__(seed, drop)
        W.thin, W.offers, W.engines, W.C, W.seen, W.released, W.count = False, {}, {}, {}, {}, [], 0

    def builds(W, rule):
        W.met.add(rule)
        return rule not in W.drop

    def engine(W, B):
        if B["rid"] not in W.engines:
            W.engines[B["rid"]] = Engine(W, B["kind"], B["holders"], B["f"], B["K"], W.void, B["coin"])
        return W.engines[B["rid"]]

    def scaled(W, party, form, e, told):
        from _two_rounds_scaled import Coin
        return Coin(party, form, e, told)

    def start(W, kind, T, N, bad=(2,), early=True, void=(), f=None, **scale):
        f = f or (T - 1 if kind == "helped" else (T - 1) // 2)
        who, g = tuple(range(1, N + 1)), np.random.default_rng(W.rng.integers(2**62))
        s1, pair = deal(g, KEY.s[:1280] % Q, f, who, Q), {(i, j): W.rng.bytes(32) for i in who for j in who if i < j}
        W.p = {j: Signer(W, j, j in bad, dict(name=b"sharing", T=T, N=N, f=f, nonces=set(), s1=s1[j], pair={l: pair[min(j, l), max(j, l)] for l in who if l != j})) for j in who}
        W.kind, W.T, W.f, W.who, W.bad, W.void, W.form = kind, T, f, who, bad, void, dict(kind=kind, early=early, **scale)
        W.good = [j for j in who if j not in bad]
        for p in W.p.values():
            p.setting = W.form
        return W

    def ask(W, C, what, who, msg=lambda j: {}, key=None):
        """One step at these parties. C["lie"] may change the message for a party, or leave the party out."""
        key, out = key or what, {}
        for j in who:
            m = C["lie"].get(key, lambda j, m: m)(j, msg(j)) if j not in C["out"] else None
            if m is None:
                C["out"].add(j)
            else:
                out[j] = getattr(W.p[j], what)(bid=C["bid"], **m)
                C.setdefault("sent", []).append((j, what, m, out[j]))
        C[key] = out
        if None in out.values():
            raise Refused(key)
        if key == C["upto"]:
            raise Refused("upto")
        return out

    def echo(W, got, senders=None):
        return lambda j: dict(entries={l: x["entry"] for l, x in got.items() if l in (senders or got)}, tags={l: x["tags"].get(j) for l, x in got.items() if l != j and l in (senders or got)})

    def prepare(W, K=4, who=None, S=None, count=None, form=None, told=None, lie={}, upto=None, shift=None):
        """A batch. Gives its record, where C["ready"] says whether all steps passed."""
        form, who = form or W.form, who or (W.who if W.kind != "plain" else W.who[:W.T])
        kind, bid = form["kind"], b"batch %d" % len(W.C)
        S = S or (who[:W.T] if kind == "helped" else who)
        count = count or 2 * W.f + 1
        each = told if callable(told) else lambda j: told or {}
        C = W.C[bid] = layout(kind, who, S, W.f, K, count, each(0), W.builds) | dict(bid=bid, lie=lie, upto=upto, out=set(), ready=False, private=form.get("private"))
        try:
            got = W.ask(C, "task", who, lambda j: dict(name=b"sharing", form=form, who=who, S=S, count=count, K=K) | (dict(told=each(j)) if each(j) else {}))
            nonces = {j: x["nonce"] for j, x in got.items()}
            W.ask(C, "begin", who, lambda j: dict(nonces=nonces) | ({} if shift is None else dict(shift=shift)))
            C["rid"] = H("rid", (b"sharing", form, who, S, count, K, each(who[0]) if W.builds("copies in the hash of the task") else 0), nonces)
            e = C["engine"] = W.engines[C["rid"]]
            for part in (W.link, W.commit, W.hand, W.open) if form["early"] else (W.commit, W.open, W.link, W.hand):
                part(C)
            W.finish(C)
            C.update(ready=True, w=e.w, live=[a for a in range(K) if a not in e.void], free=list(range(K)))
        except Refused as x:
            C["stop"] = x.args[0]
        return C

    def link(W, C):
        who, holders = C["who"], C["holders"]
        got = W.ask(C, "deal", who)
        got = W.ask(C, "take", who, lambda j: dict(points={l: x["points"][j] for l, x in got.items() if l != j}))
        got = C.get("early coin") or W.ask(C, "coin", holders, lambda j: W.echo(got)(j) | dict(which=0), "coin 0")
        got = W.ask(C, "fit", who, lambda j: W.echo(got)(j) | (dict(parts={l: x["entry"] for l, x in C["take"].items()}) if C["private"] else {}))
        C["sums"] = {k: sum(x["x"][k] for x in got.values() if k in x["x"]) % (P if k == "P" else PS[k[1]]) for k in {k for x in got.values() for k in x["x"]}}
        got = W.ask(C, "summed", who, lambda j: W.echo(got)(j) | dict(sums=C["sums"]))
        got = W.ask(C, "coin", holders, lambda j: W.echo(got)(j) | dict(which=1), "coin 1")
        got = W.ask(C, "refuse", who, W.echo(got))
        got = W.ask(C, "link", who, W.echo(got, C["rounders"]))
        W.ask(C, "linked", who, W.echo(got))

    def commit(W, C): W.ask(C, "commit", C["who"])

    def hand(W, C):
        if C["kind"] == "helped":
            got = W.ask(C, "hand", C["who"])
            C["h3"] = [sum(spread(C, x["x"][i], basis(C["slots"], C["who"], p)[:, C["who"].index(h)], p) for h, x in got.items() if x["x"]) % p for i, p in enumerate(PS)]

    def open(W, C):
        got = W.ask(C, "enter", C["holders"], W.echo(C["commit"]))
        C["said"] = sum(x["x"] for x in got.values()) % P
        got = W.ask(C, "gamma", C["holders"], lambda j: dict(sums=C["said"]))
        got = W.ask(C, "check", C["holders"], W.echo(got))
        W.ask(C, "opened", C["holders"], W.echo(got))

    def finish(W, C):
        got = W.ask(C, "keys", C["holders"])
        got = W.ask(C, "rows", C["holders"], W.dealt(C, got))
        j = next(iter(got))
        C.update({k: W.p[j].batches[C["bid"]][k] for k in ("bd", "cd")}, made={a: W.gather({l: x["made"][a] for l, x in got.items()}, C["Sp"]) for a in got[j]["made"]})
        if C["kind"] != "helped":
            return W.ask(C, "ready", list(got), lambda j: dict(h3=[], h5={}))
        S, among = C["S"], C["holders"] if W.builds("weights of H5") else C["who"]
        h5 = {g: sum((mulp(x["x"][g], weigh(h, among, P)) for h, x in got.items() if x["x"]), np.zeros((C["K"], 15), np.int64)) % P for g in ("coin",) + S}
        rows = lambda j: [0] * (j == S[0]) + list(range(1 + LN * S.index(j), 1 + LN * S.index(j) + LN))
        W.ask(C, "ready", S, lambda j: dict(h3=[x[rows(j)] for x in C["h3"]], h5={g: h5[g] for g in ["coin"] * (j == S[0]) + [j]}))

    def dealt(W, C, got):
        """The reply to P5: each holder's points and, if the digest takes them, the hashes of all private parts."""
        mine = lambda j: {g: x["points"][j] for g, x in got.items() if j in x["points"]}
        return lambda j: dict(points=mine(j)) | (dict(parts={l: H(mine(l)) for l in C["holders"]}) if C["private"] else {})

    def gather(W, x, Sp):
        """Tables, reject digests and the sums of rows."""
        return dict(table={g: x[g][:CUT] for g in Sp}, reject={g: x[g][CUT:CUT + 4] for g in Sp}, rows=dict(zip(Sp, (sum(y[(CUT + 4) * (j in Sp):] for j, y in x.items()) % P).reshape(-1, G, 2))))

    def approve(W, m=None, name=b"sharing", named=None):
        W.count += 1
        m = m or b"\0\3ctxblock %d" % W.count
        for p in W.p.values():
            p.approvals.append((name, m, named))
        return m

    def one(W, C, attempts, m=None, S=None, coin=None, to=None, **extra):
        """Round 1. Gives the listing with the reply, or None if a party refuses."""
        m, coin = m or W.approve(), C["free"].pop(0) if coin is None else coin
        named = dict(S=S) if S else dict(S=C["who"][:W.T]) if C["kind"] == "any" else {}
        S = named.get("S", C["S"])
        got = {j: W.p[j].one(bid=C["bid"], coin=coin, attempts=attempts, m=m, **named, **extra) for j in to or sorted(set(S) & set(W.who))}
        if None in got.values():
            return None
        x, mu, handed = sum(y["x"] for y in got.values()) % P, extra.get("mu") or KEY.mu(m), C["kind"] == "helped" and S == C["S"]
        return dict(C=C, S=tuple(sorted(set(S))), Sp=tuple(sorted(set(S))) if C["kind"] == "any" else C["Sp"], coin=coin, m=m, mu=mu, attempts=attempts, got=got, to=list(got),
                    dg1=first(W, C, S, coin, attempts, mu), kappa=x[:1] if handed else x, mac=dict(zip(S, x[1:])) if handed else {})

    def two(W, L, kappa=None, mac=None, to=None, **extra):
        """Round 2 on the true reply, or on another one."""
        if not L:
            return None
        kappa, mac, C = L["kappa"] if kappa is None else kappa, mac or L["mac"], L["C"]
        got = {j: W.p[j].two(bid=C["bid"], coin=L["coin"], kappa=kappa, **(dict(mac=mac[j]) if mac else {}), **extra) for j in to or L["to"]}
        if None in got.values():
            return None
        L = L | (dict(m=extra["m"], mu=KEY.mu(extra["m"])) if extra else {})
        dg2, chain = view(W, C, L["dg1"], L["attempts"], L["mu"], kappa)
        return L | dict(dg2=dg2, chain=chain, used=kappa, bodies={j: x["bodies"] for j, x in got.items()})

    def read(W, L, i, locks):
        """Takes off the locks of position i and sums the bodies. Gives v, the labels and the rest of each body."""
        x, k = L["chain"][i], 1 + LN * len(L["Sp"])
        body = {j: shut(b[i], L["dg2"], j, x["a"], locks[j]) if locks.get(j) else b[i] for j, b in L["bodies"].items()}
        sums = np.array([sum(b[k * n:k * n + k] % p for b in body.values()) % p for n, p in enumerate(PS)])
        v, labels = int(crt(sums[:, 0])), {g: sums[:, 1 + LN * n:1 + LN * n + LN] for n, g in enumerate(L["Sp"])}
        W.note(L["C"], x, v * P // M, (v, labels))
        return v, labels, {j: b[7 * k:] for j, b in body.items()}

    def note(W, C, x, scaled, what=None):
        """Counts an opened test value if it is the true one."""
        a = x["a"] % C["K"]
        if abs(mid(scaled - obj(C["engine"].V[C["idx"][a]]) @ obj(weights(x)), P)) <= C["emax"]:
            W.seen.setdefault((C["bid"], a), {})[x["pick"][2]] = what

    def run(W, L):
        """Walks a list. Gives None, or the first accept with its attempt, seeds, response and signature."""
        locks = dict.fromkeys(L["Sp"], b"") if L and set(L["Sp"]) <= set(L["bodies"]) else None
        for i, x in enumerate(L["chain"] if locks else ()):
            v, labels, rest = W.read(L, i, locks)
            C, a, d = L["C"], x["a"] % L["C"]["K"], v * G // M
            ident = (C["rid"], a, L["dg1"]) if C["kind"] == "any" else (C["rid"], a)
            made = W.gather({j: y[1280:] for j, y in rest.items()}, L["Sp"]) if C["kind"] == "any" else C["made"][a]
            top = {g: walk((ident, g), made["table"][g], v, labels[g]) for g in L["Sp"]}
            seed = {g: (made["rows"][g][d] - sum(cover((ident, h), d, g, top[h]) for h in L["Sp"])) % P for g in L["Sp"]}
            zero = {np.array_equal(reject((ident, g), seed[g]), made["reject"][g]) for g in L["Sp"]}
            L.setdefault("bits", []).append(None if len(zero) > 1 else int(True not in zero)), L.setdefault("seeds", []).append(seed)
            if len(zero) > 1:
                return None
            if True not in zero:
                pts = {g: (rest[g][:1280] - short(1280, Q, "z", L["dg2"], x["a"], seed[g])) % Q for g in L["Sp"]}
                part = at([0], pts, Q)[0]
                z = (part + C["engine"].pub[a, :1280] + x["plus"] + Offsets.vector(x["pick"][0])) % Q
                true = np.array_equal(part, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q)
                W.released += [(C["bid"], a, C["engine"].passes(a, x["pick"][3]))] * true
                sig = KEY.encode(z, *x["pick"][1:4], W.builds("tests of Assemble"))
                return dict(x=x, a=x["a"], seed=seed, pts=pts, true=true, raw=sig, sig=sig if sig and (KEY.verifies(L["m"], sig) or not W.builds("tests of Assemble")) else None)
            locks = {g: H("chain", L["dg2"], locks[g], seed[g]) for g in L["Sp"]}

    def sign(W, C, attempts, *a, **k): return W.run(W.two(W.one(C, attempts, *a, **k)))
    def free(W, L, a, seed): return [W.p[g].reclaim(bid=L["C"]["bid"], coin=L["coin"], a=a, seed=seed[g]) for g in L["Sp"]]
    def twice(W): return any(len(x) > 1 for x in W.seen.values())
    def rejected(W): return any(not ok for _, _, ok in W.released)
    def state(W, C, j): assert j in W.bad; return W.p[j].batches[C["bid"]]

    def near(W, C, m, where=slice(None), minus=None):
        """True if these values of m, beside the opened D, give the statistic values (less those at minus) within 2^12 of 2^44."""
        D, V = obj(C["said"][:-1]), obj(C["engine"].V)
        D, V = (D[where], V[where]) if minus is None else (D[where] - minus[0], V[where] - minus[1])
        return len(V) > 99 and np.abs(mid(obj(m) * P // M + D - V, P)).max() < 2**12
