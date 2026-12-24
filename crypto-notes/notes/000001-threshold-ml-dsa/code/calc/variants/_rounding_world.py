"""The coordinator of smoothed_inputs_toy.py: honest steps with hooks for lies, and the measures of what a play has won."""
from _rounding_steps import *

ROOT = np.exp(1j * np.pi * 7 * np.arange(256) / 256)


def power(c): return abs(c @ ROOT)**2


class World:
    kind = Holder

    def __init__(w, net, d, C, take=True, seeds=None):
        w.net, w.d, w.C, w.all = net, d, set(C), list(range(1, d["N"] + 1))
        w.good = [j for j in w.all if j not in w.C]
        net.adder = Adder(w.good)
        w.p = {j: w.kind(net, j, None, j in w.C) for j in w.all}
        [p.describe(d) for p in w.p.values()]
        w.deals, w.key = w.deal(seeds)
        w.rec = w.key and public(w.key.rho, w.key.t)
        w.kid = w.hand(w.deals)[w.all[0]] if take and w.deals else None

    def deal(w, seeds): return deal(w.net, w.d, seeds)
    def hand(w, deals, to=None, **more): return {j: w.p[j].take(**deals[j] | more) for j in to or w.all}
    def restart(w, who, back=None):
        for j in who:
            w.p[j].disk.at = w.p[j].disk.at if back is None else back[j]
            w.p[j] = w.kind(w.net, j, w.p[j].disk, j in w.C)

    def roles(w, S, makers=None):
        d, of = w.d, makers or w.all
        windows = {"add window": tuple(of[:2 * d["f"] + 1]), "top window": tuple(of[-2 * d["f"] - 1:]), "low window": tuple(of[-2 * d["f"] - 1:])}
        return dict(dealers=tuple(of[-len(d["code"]):]), low=tuple(S[:d["f"] + (2 if d["form"] == "packed" else 1)])) | windows

    def request(w, S, K=1, roles={}, count=None, who=None, agree=True, **more):
        who = who or more.get("makers") or w.all
        hello = {j: w.p[j].hello(kid=w.kid) for j in who}
        [w.p[j].approve(w.kid, tuple(S), K) for j in who if agree]
        return dict(kid=w.kid, S=tuple(S), K=K, roles=w.roles(S, more.get("makers")) | roles, entries={j: (x[0], x[1] if count is None else count) for j, x in hello.items() if x}, **more)

    def batch(w, req, who=None, move=None, deliver=True):
        """Prepare and the rounds of the engine. Gives the batch as the coordinator sees it, or None if an honest party refuses."""
        who = who or sorted(req["entries"])
        got = {j: w.p[j].prepare(**req) for j in who}
        if any(got[j] is None for j in who):
            return None
        a = Box(rid=got[who[0]]["rid"], S=req["S"], roles=req["roles"], got=got, seen={}, who=who, delta=lambda k: [g["delta"][k] for g in got.values() if g["delta"] is not None])
        if w.d["form"] == "ideal":
            tags = lambda i: dict(tags={j: g["tags"][i] for j, g in got.items() if "tags" in g}) if w.d.get("lent") else {}
            ok = [w.p[i].deliver(rid=a.rid, **tags(i)) for i in set(a.S) & set(who)] if deliver else [True]
            return a if all(ok) else None
        reply = {v: np.bitwise_xor.reduce([g["join"][v] for j, g in got.items() if j != v]) for v in who}
        while True:
            sent = {j: w.p[j].round(rid=a.rid, reply=reply[j]) for j in who}
            if any(x is None for x in sent.values()):
                return None
            if sent[who[0]] == "passed":
                return a
            if "verdict" in sent[who[0]]:
                ring = {W.name: W for W in E.CHECK}
                reply = {v: {n: ring[n].total(np.concatenate([x["verdict"][v][n] for j, x in sent.items() if j != v])) for n in sent[who[v == who[0]]]["verdict"][v]} for v in who}
                continue
            true = {p.name: E.add_up(p, [x[p.name] for x in sent.values() if p.name in x]) for p in w.p[who[0]].batch[a.rid].places}
            a.seen |= true
            reply = {j: move(j, dict(true)) if move else true for j in who}

    def top(w, a, k, Mp, **more):
        """Open. Mp is one string or one for each signer. Gives the messages, the sum for w1 and the sums for tags."""
        sent = {i: w.p[i].open(rid=a.rid, k=k, Mp=Mp[i] if isinstance(Mp, dict) else Mp, **more) for i in sorted(set(a.S) & set(w.all))}
        if any(x is None for x in sent.values()):
            return None
        if w.d["form"] == "ideal":
            x = w.net.adder.top(a.rid, k)
            return None if x is None else Box(sent=sent, w=x, w1=x, tag=dict.fromkeys(sent))
        x = np.bitwise_xor.reduce([m["w"] for m in sent.values()])
        arc = w.p[a.who[0]].batch[a.rid].out.arc[k]      # public: it follows from the reply D
        return Box(sent=sent, w=x, w1=(E.word(x.reshape(4, 1536)) + arc).reshape(6, 256) % 16, tag={v: np.bitwise_xor.reduce([m["tags"][v] for j, m in sent.items() if j != v]) for v in sent})

    def answer(w, a, k, t, **more): return {i: w.p[i].answer(rid=a.rid, k=k, w=t.w[i] if isinstance(t.w, dict) else t.w, tag=t.tag[i], **more) for i in t.sent}

    def low(w, a, sent):
        """The low part and the sums for tags from the messages of Low."""
        if any(x is None for x in sent.values()):
            return None
        of = tuple(a.roles["low"])
        if w.d["form"] == "packed":
            psi = np.concatenate([sum(sent[j]["psi"] * lagrange(of, j, Q, s) % Q for j in of) % Q for s in w.d["slots"]]).ravel()
        else:
            psi = sum(sent[j]["psi"] for j in set(of)) % Q
        return psi, {v: sum(m["tags"][v] for j, m in sent.items() if j != v) % Q for v in sent}

    def finish(w, a, k, t, lie=None, **more):
        """From w1 to the sum of responses and corrections. Gives z, or None."""
        sent = w.answer(a, k, t, **more)
        if w.d["form"] in ("fine", "packed"):
            low = w.low(a, sent)
            if low is None:
                return None
            a.psi, more = low[0], lie(*low) if lie else dict(psi=low[0])
            sent = {i: w.p[i].release(rid=a.rid, k=k, **dict(tag=low[1][i]) | more) for i in sent}
        if any(not isinstance(x, np.ndarray) for x in sent.values()):
            return None
        a.parts = list(sent.values()) + a.delta(k)
        return centre(sum(a.parts), PR)

    def agree(w, msg, who=None, ctx=b"", kid=None):
        [w.p[i].approve(kid or w.kid, ctx, msg) for i in who or w.all]
        return form(ctx, msg)

    def sign(w, S, msg, K=1, **more):
        """Batches and attempts until a signature verifies or a batch is refused. Gives the signature and the number of releases."""
        Mp, shown = w.agree(msg, S), 0
        while (a := w.batch(w.request(S, K, **more))):
            for k in range(K):
                t = w.top(a, k, Mp)
                z = w.finish(a, k, t)
                shown += z is not None
                if z is not None and (sig := Reader(w.net, "c").combine(w.rec, b"", msg, t.w1, a.parts)):
                    return sig, shown
        return None, shown

    def valid(w, z, w1, msg, ctx=b"", ct=None):
        """A signature on this message under the key."""
        return z is not None and signature(w.rec, ct or M.challenge(mu_of(w.rec, form(ctx, msg)), w1), z, w1, ctx, msg) is not None

    def opens(w, z): return z is not None and z.std() < 200000      # a sum under pads that do not cancel has a deviation of 302,000

    def spend(w, reqs, prepare=None):
        """Runs all places of these requests. Gives True if more than L sums opened."""
        shown = 0
        for n, make in enumerate(reqs):
            req = make()
            a = (prepare or w.batch)(req)
            for k in range(req["K"] if a and 0 < req["K"] < 64 else 0):
                t = w.top(a, k, w.agree(b"%d %d" % (n, k), a.S))
                shown += bool(t) and w.opens(w.finish(a, k, t))
        return shown > w.d["L"]

    def did(w, step): return [x for j in w.good for x in w.p[j].did if x.step == step]
    def known(w, a, k): return sum(w.own[j, a.rid][k] for j in w.C if (j, a.rid) in w.own)

    def keep(w, a):
        """The adversary copies the pieces of corrupt parties."""
        w.own = getattr(w, "own", {}) | {(j, a.rid): {k: t.y for k, t in w.p[j].batch[a.rid].token.items()} for j in w.C if a.rid in w.p[j].batch}

    def shares(w): return {j: w.p[j].st["rec"][w.kid]["share"] for j in w.C}

    def parity(w, v, c):
        """v holds (odd / 2) c s1 modulo the prime, under the noise. True if the parities of c s1 show."""
        return ((abs(centre(v, PR)) > PR // 4) == (times(c, w.key.s1) % 2 == 1)).mean() > .95

    def divides(w, v, c, x):
        """True if v / c modulo q is x."""
        ch = ntt(c)
        return bool(ch.all()) and (centre(intt(ntt(v) * E.powq(ch, Q - 2) % Q)) == x).all()
