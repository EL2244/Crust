"""The coordinator of local_cores_inputs.py, honest or with hooks for lies, and the record against which plays are judged."""
import copy

from _local_inputs_sign import *


def pairs(who, record, swap=None, change=None, old=None, skip=()):
    """A run for pair keys among the parties in who. It gives the names that they store. old notes the salts, or replaces them if it holds some, and parties in skip get no MACs."""
    salts = {j: p.hello(record) for j, p in who.items()}
    salts = old or (old is not None and old.update(salts)) or salts
    cts = {j: p.encaps(salts=salts, **({"keys": swap[j]} if swap and j in swap else {})) for j, p in who.items()}
    if None in cts.values():
        return {}
    next(iter(who.values())).net.show(cts)
    macs = {j: p.confirm(cts={l: (change or {}).get((l, j), c[j]) for l, c in cts.items() if l != j}) for j, p in who.items()}
    return {j: p.keep(macs={l: m[j] for l, m in macs.items() if l != j}) for j, p in who.items() if j not in skip}


class Group:
    def __init__(G, net, P=None, C=None, key=True, **more):
        G.net, G.P = net, P or profile(net.size, **more)
        G.all = tuple(range(1, G.P["N"] + 1))
        G.C = set(C or G.all[len(G.all) - G.P["f"]:])
        G.p, G.good = {j: Signer(net, j, G.C) for j in G.all}, [j for j in G.all if j not in G.C]
        G.record = {j: p.ek for j, p in G.p.items()}
        G.run = pairs(G.p, G.record)[1]
        G.su = [p.setup(G.record, G.run, b"") for p in G.p.values()][0]
        G.kid = key and G.generate(G.P)

    def generate(G, P, target=True, prep=None, word=lambda j: "pass", spoil=False):
        if not all(p.take(P=P) for p in G.p.values()):
            return None
        prep = prep or G.all
        [p.admit(H(P), G.su, G.record) for p in G.p.values()]
        req = dict(kid=H(P), su=G.su, prep=prep, salts={j: G.p[j].salt(kid=H(P), su=G.su) for j in prep})
        rid = {G.p[j].generate(req=req, target=target) for j in prep}
        rid = None if None in rid else rid.pop()
        if rid and spoil:      # a failed run shows its pieces and shared parts
            E = G.net.batches[G.su, rid]
            E["views"][G.good[0]] = 1
            K = G.net.make_key(G.su, rid, {j: ml.centred(x.n) for j, x in E["pieces"].items()}, P["f"], RINGS[3], target)
            G.shown = [x.f for x in E["pieces"].values()] + [K["odd"].f]
        kid = rid and next(filter(None, [G.p[j].generated(rid=rid, word=word(j), target=target) for j in prep]), None)
        if kid and P["T"] < P["N"]:      # a stand-in for the ramp key: pieces for each set, with one sum
            one = G.p[1].draw_piece(P, target)
            for j, p in G.p.items():
                p.keys[kid]["x"] = {S: one * (j == S[0]) for S in P["sets"]}
        return kid

    def approve(G, msg, ctx=b"", kid=None, who=None): [G.p[j].approve(kid or G.kid, ctx, msg) for j in (who or G.good) + sorted(G.C)]

    def batch(G, atts=1, kid=None, su=None, S=None, prep=None, who=None, salts=None, stop=None, word=lambda j: "pass", run=None, low=None, void=None, note=None, req=None, over=0, turn={}, hashed=False):
        """atts is a count of attempts on new blocks, or lists of names. It gives the name of the batch if all parties in who pass."""
        kid, su, prep = kid or G.kid, su or G.su, prep or G.all
        P, who = G.p[min(G.C)].keys[kid]["P"], {j: G.p[j] for j in who or prep}
        S = S or P["sets"][-1]
        atts = [[None] * len(blocks(P, S))] * atts if isinstance(atts, int) else atts
        G.req = req or dict(kid=kid, su=su, prep=prep, S=S, atts=atts, salts=salts or {j: p.salt(kid=kid, su=su) for j, p in who.items()})
        told = lambda j: {"turn": turn[j]} if j in turn else {}
        rid = {p.join(req=G.req | told(j), **({"run": run} if run else {})) if hashed else p.join(req=G.req, **({"run": run} if run else {}), **told(j)) for j, p in who.items()}
        if None in rid or len(rid) > 1 or stop == "join":
            return None if None in rid or len(rid) > 1 else rid.pop()
        return G.finish(rid.pop(), who, word, low, void, note, over)

    def finish(G, rid, who=None, word=lambda j: "pass", low=None, void=None, note=None, over=0):
        who = who or G.p
        B = next(iter(who.values())).batches[rid]
        req, P = B["req"], B["K"]["P"]
        sent = {j: m for j, p in who.items() for m in [p.terms(rid=rid)] if j in req["S"]}
        if None in sent.values():
            return None
        d = P["r"] - P["r2"]
        J = [(sum(m["cells"][a] for m in sent.values()) + 2 ** (P["r"] - 5) + len(req["S"]) // 2 + 2 ** d // 2 >> d) % 2 ** P["r2"] + over * 2 ** P["r2"] for a in range(len(req["atts"]))]
        msg = dict(rid=rid, J=J, void=(void or dict)({j: m["void"] for j, m in sent.items()}), note=(note or dict)({j: m["note"] for j, m in sent.items()}), **({"low": low} if low else {}))
        ok = [p.rounded(**msg) for p in who.values()]
        ok = [o and p.verdict(rid=rid, word=word(j)) for o, (j, p) in zip(ok, who.items())]
        G.net.allowed += [functools.partial(G.allow, req, rid, a, B["atts"][a]) for a in range(len(J))]
        return all(ok) and rid

    def names(G, rid, a=0): return G.net.batches[G.su, rid]["plans"][G.good[0]]["atts"][a]

    def one(G, kind, key, who):
        """The value that all honest parties in who have logged, if it is one."""
        got, good = G.net.log.get((kind, key), {}), set(who) - G.C
        views = {repr(plain(got[j]["raw"] if isinstance(got[j], dict) else got[j])) for j in good & got.keys()}
        return good <= got.keys() and len(views) == 1 and got[min(good)]

    def true(G, att, A, lift=True):
        """The values of the view A are those of the functionality. With lift, Lemma 1 holds at each place."""
        n, P = G.net, A["K"]["P"]
        odd, top = ml.centred(next(K for K in n.keys.values() if K["rho"] == A["K"]["rho"])["odd"].n), n.batches[A["su"], att[0]]["tops"][att[1]]
        if P["cover"] < n.size.places or A["mu"] != hashlib.shake_256(A["K"]["tr"] + A["M"]).digest(64):
            return False
        x, shift = (top["xi"].n + 16 * (Q - 1 >> P["r"]) * A["J0"]) % Q, 8 * n.size.times(A["c"], odd)
        U = sum(expand(n, n.pre[h], *att, l, A["bl"]).n for l, h in A["notes"].items()) if A["u"] else sum(n.dither(A["su"], *att, h).n for h in A["holders"])
        return ((x + Q * ((U - x) % 16) - shift - Q * A["w1"] - A["psi"]) % (16 * Q if lift else Q) == 0).all()

    def released(G): return [(key, A) for (kind, key, *_), got in G.net.log.items() if kind == "release" for A in [G.one(kind, key, next(iter(got.values()))["S"])] if A]
    def false(G): return any(not G.true(att, A) for att, A in G.released())

    def refused(G): return any(not B["b0"] for att, _ in G.released() for B in G.net.log["release", att].values())

    def early(G):
        """A dither showed on a false low part, or on one outside the window."""
        return any(kind == "dither" and not (G.true(key, A, False) and window(G.P, A["bl"], A["psi"], np.arange(len(A["psi"]))).all()) for (kind, key, *_), got in G.net.log.items() if kind == "dither" for A in got.values())

    def allow(G, req, rid, a, names):
        """The forms that the functionality shows for this attempt."""
        n, S, att, out = G.net, req["S"], (rid, a), []
        if req["su"] != G.su or S not in G.P["sets"] or a not in n.batches[G.su, rid]["tops"] or not n.passes(G.su, rid, req["prep"]):
            return []
        bl, top, odd = blocks(G.P, S, len(S) // 2 + 1), n.batches[G.su, rid]["tops"][a], next(K for K in n.keys.values() if K["rho"] == G.p[min(G.C)].keys[req["kid"]]["rho"])["odd"]
        u = {l: expand(n, n.pre[h[a]], rid, a, l, bl) for l, h in n.batches[G.su, rid]["views"][G.good[0]][2].items() if h[a] in n.pre}
        for i, (_, x, O) in enumerate(bl):
            out += list(sum(u.values(), top["W"])[x].f) if G.one("top", (att, i), O) else []
            view = G.one("open", (att, i), O)
            if view and n.log.setdefault(("reader", names[i]), att) == att:
                out += list((top["xi"] - odd.times(n.size, np.frombuffer(view[1], np.int64)) * 8)[x].f)
        shown = n.log.get(("dither", att))
        out += [y for v in u.values() for y in v.f] if shown and G.one("check", att, S) and not G.early() else []
        A = G.one("release", att, S)
        return out + (list(sum(B["z"].f for B in n.log["release", att].values())) if A and G.true(att, A) else [])

    def sign(G, att, split=None, who=None, stop=None, on=lambda step, view, at, v: (at, v), extra=lambda step, j: {}, lists=None, inside=False, push=False):
        """One attempt. split puts honest parties on a second view, with twins of the cheaters. on changes a reply, extra adds fields, inside moves sums into the window, push goes on beside refusals."""
        A = next(p.atts[att] for j, p in G.p.items() if att in p.atts and (j in G.C or who))
        P, bl, S = A["K"]["P"], A["bl"], [j for j in A["S"] if j in (who or G.all)]
        twin = lambda p: (q := copy.copy(p), q.__dict__.update(atts={k: dict(v) for k, v in p.atts.items()}, items={k: dict(v) for k, v in p.items.items()}))[0]
        views = [{j: G.p[j] for j in S if j not in (split or ())}] + ([{j: twin(G.p[j]) if j in G.C else G.p[j] for j in S if j in split or j in G.C}] if split else [])
        G.views, J = views, A["J"]

        def call(step, msg):
            out = [{j: getattr(p, step)(att=att, **{**msg(k, j), **extra(step, j)}) for j, p in view.items()} for k, view in enumerate(views)]
            return [{**{j: m for o in out for j, m in o.items() if j not in G.C}, **{j: m for j, m in o.items() if j in G.C}} for o in out]

        def done(out, step): return step == stop or not push and any(m is None for o in out for m in o.values())
        def add(o, i, m): return sum((x[i] for x in o.values() if x and i in x), 0 * bl[i][1]) % m

        def banded(k, o, i, at):
            """The sum of low bits on the band of view k. Each message lies on the band of its sender's view."""
            total = 0 * bl[i][1]
            for j, x in o.items():
                if x and i in x:
                    total[np.isin(bl[i][1], at[k if j in views[k] else 1 - k])] += x[i]
            return total[np.isin(bl[i][1], at[k])] % Q

        def reply(step, at, sums):
            got = []
            for k, v in enumerate(sums):
                if inside and step == "low":
                    v = np.where(window(P, bl, (v + 16 * (Q - 1 >> P["r"]) * J[at[k]]) % Q, at[k]), v, (Q // 2 - 16 * (Q - 1 >> P["r"]) * J[at[k]]) % Q)
                got.append(on(step, k, at[k], v))
            return call(step, lambda k, j: dict(at=got[k][0], v=got[k][1])), got
        every, of = [np.arange(P["cover"])] * len(views), lambda t: [i for i, b in enumerate(bl) if b[0] == t]
        out = call("top", lambda k, j: {})
        if done(out, "top"):
            return None
        G.bits, tops = reply("bit", every, [np.concatenate([add(o, i, 16) for i in range(len(bl))]) for o in out])
        if done(G.bits, "bit") or not push and not all(all(o.values()) for o in G.bits):
            return None
        out, high = call("go", lambda k, j: {}) if stop != "skip" else [{}], [{} for _ in views]
        for t in range(len(P["b"])) if stop != "skip" else ():
            at = [np.concatenate([bl[i][1] for i in of(t)])] * len(views)
            if done(out, "open%d" % t):
                return None
            sums = [np.concatenate([add(o, i, 2 ** 40) << (CUT if P["parts"] else 0) for i in of(t)]) % Q for o in out]
            if P["parts"]:
                [h.update(zip(a, v)) for h, a, v in zip(high, at, sums)]
                out, got = reply("part", at, [v >> CUT for v in sums])
                if done(out, "part%d" % t):
                    return None
                at = [extra("part", 0).get("band", band(P, bl, J, *g)) if "band" in G.net.drop else band(P, bl, J, *g) for g in got]
                sums = [(np.array([h[x] for x in at[k]], np.int64) + np.concatenate([banded(k, o, i, at) for i in of(t)])) % Q for k, (h, o) in enumerate(zip(high, out))]
            out, _ = reply("low", at, sums)
        if P["parts"] and not done(out, "rest") and stop != "skip":
            out, _ = reply("low", every, [(np.array([h[x] for x in every[0]]) + np.concatenate([add(o, i, Q) for i in range(len(bl))])) % Q for h, o in zip(high, out)])
        if done(out, "opened"):
            return None
        out = call("early" if stop == "early" else "check", lambda k, j: {})
        toward = lambda o, j, key=None: {l: (m[key] if key else m)[j] for l, m in o.items() if m and l != j and j in (m[key] if key else m)}
        if stop != "early" and P["check"] == "blinds" and not done(out, "check"):
            out = call("sums", lambda k, j: dict(sums=[sum(m[i] for m in toward(out[k], j).values()) for i in (0, 1)]))
        elif stop != "early" and not done(out, "check"):
            out = call("points", lambda k, j: dict(macs=toward(out[k], j)))
            for step in ("judge", "third")[:1 + (P["dither"] == "own")]:
                if done(out, "points" if step == "judge" else "judge"):
                    return None
                told = lambda k, j: dict(lists={l: m["points"] for l, m in out[k].items() if m}, macs=toward(out[k], j, "macs"), **({"seeds": {l: m["seed"] for l, m in out[k].items() if m}} if step == "third" else {}))
                out = call(step, lambda k, j: (lists or (lambda *a: a[-1]))(step, views[k], j, told(k, j)))
        if any(not m or "z" not in m for m in out[0].values()):
            return None
        return A, (sum(m["z"] for m in out[0].values()) + 2 ** 19) % 2 ** 20 - 2 ** 19

    def output(G, A, z, ctx, msg):
        """Step 6. It gives the signature, and whether the stock verifier accepts it."""
        ps, K = ml.SETS[65], A["K"]
        hint = ml.decompose(ps, (G.net.size.mv(K["A"], z) - ml.times(A["c"], ml.power2round(K["t"])[0] << 13)) % Q)[0] != A["w1"] % 16
        sig = ml.sig_encode(ps, A["ct"], z, hint) if hint.sum() <= 55 and abs(z).max() < 2 ** 19 else None
        good = bool(sig) and ml.stock_verify(ps, K["pk"], ctx, msg, sig)
        G.net.met.add("verify")
        return (sig if good or "verify" in G.net.drop else None), good

    def close(G, att): [p.close(att) for p in G.p.values()]

    def until(G, n, test, make=None, **how):
        """Attempts on new blocks, until the test holds."""
        for _ in range(n):
            rid = (make or G.batch)()
            if not rid:
                return False
            if any((rid, 0) in p.atts for p in G.p.values() if p.corrupt):
                G.got = G.sign((rid, 0), **how)
                G.close((rid, 0))
                if test():
                    return True
        return False
