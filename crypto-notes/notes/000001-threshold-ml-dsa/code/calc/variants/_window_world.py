"""A key among N holders, and the moves that a coordinator and an operator can make with it."""
from _window_parties import *

TILTED = {75: dict(a1=5.195, a2=1.891, lam=0.428, chi=1.473, cap=23), 119: dict(a1=2.876, a2=2.714, lam=0.297, chi=1.470, cap=25)}


def row(N, f, real, tilted=0, km=None, kp=None, room=1, **more):
    """At full size a row of section 3, and for forms a small row: four roots, a peak of 120, reports of 9 bits and room for about six batches. A stored sum stays under stop."""
    km, kp = f + 1 if km is None else km, 64 * f + f + 1 if kp is None else kp
    if not real:
        return dict(P=120, B=820 * room // (N - f), m=18000, km=km, kp=kp, Kmax=4, roots=4, bits=9, stop=WORD, sigma=0) | more | (dict(Qa=12) | (dict(B=10 ** 6) if room == 1 else {}) if tilted else {})
    x, sigma = TILTED.get(tilted, dict(a1=6.0)), 120000 / N ** 0.5
    out = dict(P=640, B=int((sigma ** 2 - 4) * (x["a1"] ** -2 - 64 ** -2)), m=tilted or BETA, km=km, kp=kp, Kmax=42, roots=128, bits=16, stop=2 ** 32, sigma=sigma)
    return out | (x | dict(Qa=int(2 ** x["cap"] / (1 - (32 * tilted + km + kp) / Q) ** 1536)) if tilted else {})


class World:
    def __init__(w, net, size, real=False, tilted=0, beside=None, dealer=b"dealer", share=None, give=True, honest=False, reach=None, **cut):
        """size is (N, f, T, degree, corrupt set). beside is a world on whose hosts this key lives too. share maps a number to the number whose host it shares. reach is the cut of the engine, if it is not that of the row."""
        w.net, (w.N, w.f, w.T, d, C) = net, size
        w.C, w.all, w.dealer, w.made = tuple(sorted(C)), tuple(range(1, w.N + 1)), dealer, 0
        w.good = tuple(j for j in w.all if j not in C)
        w.game = beside.game if beside else Game(net, real, C)
        w.host = beside.host if beside else {j: Host(w.game, j, j in C) for j in w.all}
        w.host.update({j: w.host[l] for j, l in (share or {}).items()})
        alg, seed, r = w.game.alg, net.rng.bytes(32), row(w.N, w.f, real, tilted, **cut)
        reach = reach or (r["kp"], r["km"])
        w.stands = Dealer(net, dealer).make(N=w.N, f=w.f, T=w.T, degree=d, row=r, reach=reach)
        if not w.stands:
            return
        rho, s1, s2, t = alg.key(seed, r)
        w.rec = dict(holders=[w.host[j].name for j in w.all], N=w.N, f=w.f, T=w.T, row=r, rho=rho, t=t)
        w.kid, w.game.s1[rho] = H("kid", dealer, w.rec), s1
        w.F = w.game.F[w.kid] = Round(w.game, w.rec, s2, reach)
        w.co = Coordinator(w.game, w.kid, w.rec, not honest)
        co, key = [alg.pad(seed, "co", e) for e in range(d)], lambda i, j: net.F(seed, "pair", min(i, j), max(i, j))
        place = lambda i: ((s1 + sum(c * pow(i, e + 1, alg.p) for e, c in enumerate(co))) % alg.p, {j: key(i, j) for j in w.all})
        w.first = {i: dict(link=dealer, record=w.rec, places={j: place(j) for j in w.all if w.host[j] is w.host[i]}, kid=w.kid) for i in w.all if w.host[i].name == i}
        [net.show(w.first[c]) for c in C]
        [h.dealers.add(dealer) for h in w.host.values()]
        w.p, w.back = {}, set()
        if give:
            w.give()

    def give(w, who=None):
        got = {i: w.host[i].take(**w.first[i]) for i in who or w.first}
        w.start([j for i in got if got[i] for j in w.first[i]["places"]])
        return all(got.values())

    def start(w, who=None): w.p.update({i: Holder(w.host[i], w.kid, i) for i in (w.all if who is None else who)})
    def disk(w, i): return w.host[i].disks[w.kid, i]
    def say(w, kind, a=b"", b=b"", who=None): [w.host[i].words.add((w.kid, i, kind, a, b)) for i in who or w.all]
    def few(w, h=0): return tuple(sorted((w.good[h],) + w.C + w.good[h + 1:][:w.T - 1 - len(w.C)]))

    def restore(w, who, turn=False):
        """The operator sets disks back to their first state. Either the first honest disk never goes back, or with turn set at most N - f - 1 recover at a time."""
        who = set(who) - set(w.C)
        if (len(w.back | who) > w.N - w.f - 1) if turn else w.good[0] in who:
            return False
        for i in who:
            w.disk(i)["state"] = w.disk(i)["past"][0]
        w.back |= who
        w.start(who)
        return True

    def request(w, S, K, who=None, approve=True, keep=False, **over):
        if approve:
            w.say("deal", *two(S, K))
        if keep:
            w.say("keep")
        hellos = {j: w.p[j].hello() for j in who or w.all}
        for c in set(w.C) & set(hellos) if w.co.corrupt else ():
            hellos[c] |= dict(U=(), O=frozenset(), cnt=0)
        req = all(hellos.values()) and w.co.merge(hellos=hellos, S=S, K=K, roles=w.all[:w.f + 1])
        return req and req | over

    def deal(w, req, each=None, skip=(), admit=True, tag=None):
        """Gives the batch, or None if an honest party refuses. each holds fields for single parties. tag(out, j, i) stands in at Confirm for the tag of a party j that did not deal."""
        out = {j: w.net.show(w.p[j].deal(**(req | (each or {}).get(j, {})))) for j in sorted(set(req["M"]) - set(skip))}
        w.back -= {i for i in w.back if out.get(i) and w.p[i].confirm(rid=out[i]["rid"], tags={j: out[j]["tags"].get(i) if out.get(j) else tag and tag(out, j, i) for j in w.all})}
        if not set(out) - set(w.C) or not all(out[j] for j in out if j not in w.C) or len({x["rid"] for x in out.values() if x}) != 1:
            return None
        b = dict(rid=out[min(set(out) - set(w.C))]["rid"], S=tuple(j for j in out if out[j] and "delta" not in out[j]), K=req["K"], out=out, triple=None)
        b["triple"] = (b["rid"], req["S"], req["K"])
        return b if not admit or w.admit(b) else None

    def admit(w, b):
        [w.p[i].admit(rid=b["rid"], tags={j: x["tags"].get(i) for j, x in b["out"].items() if x}) for i in b["S"]]
        return True

    def ask(w, b, k, name, **msg):
        """One step at all signers, honest ones first. Fields may be functions of the signer."""
        out = {i: w.net.show(getattr(w.p[i], name)(rid=b["rid"], k=k, **{x: v(i) if callable(v) else v for x, v in msg.items()})) for i in sorted(b["S"], key=lambda i: i in w.C)}
        return out if all(out[i] is not None for i in out if i not in w.C) else None

    def message(w, approve=True):
        w.made += 1
        if approve:
            w.say("top", b"", b"message %d" % w.made)
        return b"message %d" % w.made

    def top1(w, b, k): return w.F.b[b["rid"]]["att"][k]["w1"]      # it shows once the attempt is settled

    def attempt(w, b, k, msg=None, ctx=b"", top={}, hash={}, low={}, release={}, until="release", claim=None):
        """Gives the signature, on claim if that is set, or True at an earlier step, or None."""
        msg = msg or w.message()
        if not set(b["S"]) - set(w.C):
            return None
        for name, extra in (("top", dict(ctx=ctx, msg=msg) | top), ("hash", hash), ("low", low), ("release", release)):
            out = extra is None or w.ask(b, k, name, **(extra(w, b, k) if callable(extra) else extra))
            if not out or name == until != "release":
                return out and True
        parts = [z for z in out.values() if z is not None] + [x["delta"][k] for x in b["out"].values() if x and k < len(x.get("delta", ()))]
        return w.co.combine(w1=w.top1(b, k), ctx=(claim or (ctx, msg))[0], msg=(claim or (ctx, msg))[1], parts=parts)

    def close(w, b, who=None): return {i: r for i in who or b["S"] for r in [w.net.show(w.p[i].close(rid=b["rid"]))] if r}

    def settle(w, b, reps, edit=None, who=None):
        """Each holder settles on the reports, after edit(j, list). One that refuses settles at the reserve."""
        for j in who or w.all:
            rs = [(l, r["rep"], r["tags"][j]) for l, r in reps.items()]
            if not w.p[j].settle(triple=b["triple"], reports=edit(j, rs) if edit else rs):
                w.say("settle", b["triple"][0], b"".join(two(*b["triple"][1:])), who=[j])
                w.p[j].settle(triple=b["triple"], reports=[])

    def batch(w, S, K, over={}, edit=None, **how):
        req = w.request(S, K, **over)
        b = req and w.deal(req)
        if b:
            b["sigs"] = [w.attempt(b, k, **how) for k in range(K)]
            w.settle(b, w.close(b), edit)
        return b

    def spend(w, one=None, most=40):
        """Batches until no Deal passes, first large and then of one attempt. one(K) runs a batch."""
        K, one = w.rec["row"]["Kmax"], one or (lambda K: w.batch(w.few(), K))
        for _ in range(most):
            if not one(K):
                if K == 1:
                    break
                K = 1
        return w.game.spent(w.rec)

    def forged(w, sig, ctx, msg): return sig is not None and w.game.alg.verify(w.rec, sig, ctx, msg)
