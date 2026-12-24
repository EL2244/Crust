"""The secret rounding after the message, and the coordinator of seed_engine_inputs.py. The coordinator carries messages, and a play changes them. Judges read the true values."""
from cryptography.exceptions import InvalidSignature
from cryptography.hazmat.primitives.asymmetric import mldsa

from _fips204 import BETA, OMEGA, centre, challenge, high_bits, message_rep, pk_encode, power2round, sample_in_ball, sig_encode
from _seed_inputs_parties import *

image = lambda A, x: intt(mat(A, ntt(x % Q)))
turn_c = lambda c, x: intt(ntt(c) * ntt(x) % Q)


def verifies(pk, sig, msg):
    try:
        mldsa.MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg)
    except InvalidSignature:
        return False
    return True


class Rounder(Holder):
    """The program of the secret rounding, and at full size the steps of the capped window with the tests on approval, order, roles, forms, both tags and the window. Stages, the peak test, the ledger, the tests on K and the tags of helpers do not run. Shares of s1 lie modulo q."""

    def program(s, kid, p, e):
        if kid in s.store["profile"] or p["prog"] != "round":
            return super().program(kid, p, e)
        e.ties = Ties(e)
        return rounding(p["size"], e.body["K"], e.body["S"], tags={"K": {e.j: s.store["key"][kid].K}} if p["size"] == 1536 else None)

    def entry(s, kid, p, q):
        if kid in s.store["profile"] or p["size"] != 1536:
            return super().entry(kid, p, q) if p["key"] < 256 else np.rint(s.net.rng.normal(0, 64 / (p["N"] - p["f"])**.5, 1280)).astype(np.int64)
        normal = lambda width, shape: np.rint(s.net.rng.normal(0, width, shape)).astype(np.int64)
        s.y = normal(120000 / p["N"]**.5, (q["body"]["K"], 5, 256))
        return ((image(expand_a(s.store["key"][kid].rho), s.y) + normal(600, (q["body"]["K"], 6, 256))) % Q).ravel()

    def passed(s, b, out):
        b.y = getattr(s, "y", None)
        return super().passed(b, out)

    def layer(s, b, l):
        """Row B5: on the set-up that made the key."""
        su = s.store["key"][b.kid].setup
        return flow(32, "layer", s.pair(s.store["setup"][su]["run"], l), b.kid, su, (min(l, s.j), max(l, s.j)))

    def hand(s, b, k, j, i): return values(P, 1280, None, s.layer(b, i + j - s.j), "hand", b.e.rid, k, j, i).reshape(5, 256)

    @step("g", "k")
    def delta(s, g, k):
        b = s.batches[g]
        s.base(s.j not in b.q["body"]["S"], "role")
        return (b.y[k] - sum(s.hand(b, k, s.j, i) for i in b.q["body"]["S"])) % Q

    @step("g", "k", "msg")
    def r_top(s, g, k, msg):
        s.base(g in s.batches and (s.batches[g].kid, msg) in s.ok, "approval")
        b, a, e, l, at = s.turn(g, k, 0)
        S, a.msg, a.step = e.body["S"], msg, 1
        share = {v: K.sc(weight(0, 0, e.j, S), b.out.top[v].mu[k:k + 1]) ^ e.pads(K, 1, None, S, "top", e.rid, k, v, name_of(msg)) for v in S}
        a.own = share.pop(e.j)
        return dict(w=B.pr(B.mul(weight(0, 0, e.j, S), b.out.w[:, k].ravel())) ^ e.pads(B, 6144, None, S, "top", e.rid, k, None, name_of(msg)), tags=share)

    @step("g", "k", "w", "tag")
    def r_low(s, g, k, w, tag):
        b, a, e, l, at = s.turn(g, k, 1)
        key, S = s.store["key"][b.kid], e.body["S"]
        s.base(fits(w, B, 6144) and fits(tag, K, 1) and (b.out.top[e.j].e[k] ^ tag ^ a.own == K.dot(b.out.own[e.j].reshape(-1, 20, 5)[k], pack(w))).all(), "tag")
        a.w1, a.step = word(w.reshape(4, 6, 256)), 2
        a.c = sample_in_ball(challenge(message_rep(pk_encode(key.rho, power2round(key.t.reshape(6, 256))[0]), a.msg), a.w1))
        L, d = weight(2, 0, e.j, S), name_of(a.msg, w)
        share = {v: (F.sc(L, (b.out.low[v].mu[k:k + 1] - 16 * F.total(F.sc(ntt(a.c), key.sigma[v]))) % Q) + e.pads(F, 1, None, S, "low", e.rid, k, v, d)) % Q for v in S}
        a.own = share.pop(e.j)
        return dict(psi=(L * ((b.out.x[k] - 16 * turn_c(a.c, key.s2.reshape(6, 256)).ravel()) % Q) + e.pads(P, 1536, Q, S, "low", e.rid, k, None, d)) % Q, tags=share)

    @step("g", "k", "psi", "tag")
    def r_release(s, g, k, psi, tag):
        b, a, e, l, at = s.turn(g, k, 2)
        key, S, f = s.store["key"][b.kid], e.body["S"], e.f
        s.base(fits(psi, P, 1536) and fits(tag, F, 1) and ((b.out.low[e.j].e[k] + tag + a.own) % Q == F.dot(key.own, slots(psi))).all(), "tag")
        s.base(psi.min() >= f * -(-Q >> 16) + f + 1 + 16 * BETA and psi.max() < Q - f - 1 - 16 * BETA, "window")
        z = b.y[k] + sum(s.hand(b, k, j, s.j) for j in b.q["prep"] if j not in S) + turn_c(a.c, weight(2, 0, e.j, S) * key.s1.reshape(5, 256) % Q)
        return (z + sum((1 if s.j < i else -1) * values(P, 1280, None, s.layer(b, i), "z", e.rid, k, name_of(a.msg, psi)).reshape(5, 256) for i in S if i != s.j)) % Q


class World:
    kind = Rounder

    def __init__(w, net, p, C=(), more=(), key="deal", first=None):
        """more lists the numbers of strangers in the run for pair keys. first is the set of the first set-up. key is run, deal, or none and open for no key yet, with a dealer and without."""
        MEMO.clear()
        w.net, w.C, w.all = net, tuple(C), tuple(range(1, p["N"] + 1))
        w.pr = p = dict(p, list={j: net.rng.bytes(8) for j in w.all}) | (dict(dealer=b"dealer") if key in ("deal", "none") else {})
        w.p = {j: w.kind(net, j, p["list"][j], j in w.C) for j in w.all}
        w.good = [j for j in w.all if j not in w.C]
        got = [x.take_profile(p=p) for x in w.p.values()]
        w.ok, w.prof, w.seats = all(got), got[0], {}
        if not w.ok:
            return
        w.x = {j: w.stranger(j) for j in more}
        w.run = w.pairs(w.p | w.x)
        w.su = w.setup(first or w.all)
        if key == "run":
            w.admit(w.prof, w.su)
            w.kid = w.batch(kid=w.prof, prep=w.all, body={})[w.good[0]]
        elif key == "deal":
            w.s2 = net.rng.integers(-4, 5, 24)
            w.kid = w.deal(w.all)[w.good[0]]
            w.ok = w.su and w.admit(w.kid, w.su)
            w.su = w.p[1].store["key"][w.kid].setup if p["prog"] in ("round", "coarse") else w.su

    def stranger(w, j):
        x = w.kind(w.net, j, w.net.rng.bytes(8), True)
        x.take_profile(p=w.pr)
        return x

    def pairs(w, seats, origin="run"):
        name, k = w.net.rng.bytes(32), {x: w.net.rng.bytes(32) for x in combinations(sorted(seats), 2)}
        [x.take_run(name=name, parties={l: y.ek if origin == "run" else link_key(y.ek) for l, y in seats.items()}, keys={l: k[min(j, l), max(j, l)] for l in seats if l != j}, origin=origin) for j, x in seats.items()]
        w.seats[name] = seats
        return name

    def setup(w, who, f=None, run=None, names=None, spoil=None):
        """names may give another list of keys than that of the run. spoil names a cheater that sends false MACs."""
        run, f = run or w.run, f or w.pr["f"]
        seats = w.seats[run]
        holders = names or {j: seats[j].ek for j in who}
        salts = {j: x.setup_salt(holders=holders, f=f, run=run) for j, x in seats.items() if j in who or x.corrupt}
        if None in salts.values():
            return None
        sent = [seats[j].setup_send(salts={l: salts[l] for l in who}) for j in salts]
        echo = {j: seats[j].setup_echo(keys={V: k for m in sent for (V, l), k in m.items() if l == j}) for j in salts}
        echo.update({spoil: dict.fromkeys(who, bytes(32))} if spoil else {})
        got = {j: seats[j].setup_store(macs={l: echo[l][j] for l in who if l != j} if j in who else {}) for j in echo if seats[j].su["seeds"]}      # a stranger stores the seeds that it got, if any
        name = got[who[0]] if all(got[j] for j in who) else None
        w.seats[name] = seats
        return name

    def dealt(w, dealer, who, seats=None, **run):
        f, rng, at = w.pr["f"], w.net.rng, seats or w.p
        salt, k, seeds = rng.bytes(32), {x: rng.bytes(32) for x in combinations(who, 2)}, {V: rng.bytes(32) for V in combinations(who, f)}
        got = [at[j].take_setup(dealer=dealer, salt=salt, holders={l: link_key(at[l].ek) for l in who}, f=f, pairs={l: k[min(j, l), max(j, l)] for l in who if l != j}, seeds={V: x for V, x in seeds.items() if j not in V}, **run) for j in who]
        w.seats[got[0]] = w.p
        return Box(name=got[0], pairs=k, seeds=seeds)

    def deal(w, to):
        rng = w.net.rng
        co, salt, k, seeds = rng.integers(0, Q, (w.pr["f"], 24)), rng.bytes(32), {x: rng.bytes(32) for x in combinations(w.all, 2)}, {V: rng.bytes(32) for V in combinations(w.all, w.pr["f"])}
        got = {j: w.p[j].take_key(dealer=b"dealer", prof=w.prof, salt=salt, t=b"t", points=dict(s2=(w.s2 + sum(c * pow(j, i + 1, Q) % Q for i, c in enumerate(co))) % Q),
                                  pairs={l: k[min(j, l), max(j, l)] for l in w.all if l != j}, seeds={V: x for V, x in seeds.items() if j not in V}) for j in to}
        w.seats[w.p[to[0]].store["key"][got[to[0]]].setup] = w.p
        return got

    def admit(w, kid, su, origin=("run", "run")): return all([x.admit(kid=kid, setup=su, origin=origin) for x in w.p.values() if su in x.store["setup"]])

    def batch(w, body, prep=None, outs=(), su=None, kid=None, carried=(), move=None, **more):
        """Gives for each target what it passed with, or None. move(stage, sent, reply) may change replies."""
        su, kid = su or w.su, kid or w.kid
        w.at = at = w.seats[su]
        prep = tuple(prep or sorted(at[w.good[0]].store["setup"].get(su, w.p[w.good[-1]].store["setup"].get(su))["list"]))
        who, w.seen, w.who = prep + tuple(outs), {}, prep + tuple(outs)
        out = dict.fromkeys(who)
        for j in who:
            if at[j].corrupt:      # cheaters and strangers pool their stores
                for x in list(w.p.values()) + list(w.x.values()):
                    if x.corrupt and x is not at[j]:
                        at[j].store["key"].update({k: v for k, v in x.store["key"].items() if k not in at[j].store["key"]})
                        at[j].store["setup"].update({k: dict(v, seeds=dict.fromkeys(combinations(sorted(v["list"]), v["f"]), bytes(32))) for k, v in x.store["setup"].items() if k not in at[j].store["setup"]})
        salts = {j: at[j].salt(kid=kid, setup=su) for j in who}
        if None in salts.values():
            return out
        sent = {j: at[j].join(kid=kid, setup=su, prep=prep, outs=tuple(outs), body=body, carried=tuple(carried), salts=salts, **more) for j in who}
        if None in sent.values():
            return out
        w.rid = at[who[0]].cur.e.rid      # a hash of the request, which the coordinator forms
        reply, stage = {v: np.bitwise_xor.reduce([m[v] for j, m in sent.items() if j != v]) for v in who}, "join"
        while True:
            move and move(stage, sent, reply)
            w.seen[stage] = (sent, reply)
            sent = {j: at[j].round(reply=reply[j]) for j in who if reply.get(j) is not None}
            if stage == "verdict":
                return out | sent
            live = [j for j in sent if sent[j] is not None]
            if len(live) < len(who):
                return out
            b = at[prep[0]].cur
            if "own" in b.e.log:
                stage = "verdict"
                reply = {v: {W.name: W.total(np.concatenate([m[v][W.name] for m in sent.values() if v in m] + [W.zero(1)])) for W in b.e.log["own"]} for v in who}
            else:
                stage = b.e.r
                true = {x.name: (x.to, add_up(x, [m[x.name] for m in sent.values() if x.name in m])) for x in b.places}
                reply = {v: {k: e.copy() for k, (to, e) in true.items() if to in (None, at[v].cur.e.j)} for v in who}

    def said(w, name, to=1):
        """The reply to a place in the record of the coordinator, or None."""
        return next((r[to][name] for st, (_, r) in w.seen.items() if st not in ("join", "verdict") and name in r[to]), None)

    def publish(w, kid, seats):
        """kid gives the name that each reporter is asked for. Gives the public key if a reader on the record of this world takes it."""
        key = next(seats[j].store["key"][k].public for j, k in kid.items())
        return Reader(w.net, "reader").publish(p=w.pr, key=key, reports={j: (seats[j].ek, seats[j].report(kid=k)) for j, k in kid.items()}) and key

    def honest(w): return [j for j in w.who if not w.at[j].corrupt]
    def passed(w, got): return all(got[j] for j in w.honest())
    def e(w, j): return w.at[j].cur.e

    def true(w, ring_, get):
        """For judges: the value of an output, from f + 1 honest points."""
        of = w.honest()[:w.pr["f"] + 1]
        return value(ring_, {w.e(j).j: get(w.at[j].cur.out) for j in of}, tuple(w.e(j).j for j in of))

    def agree(w, S, msg): [w.at[j].ok.add((w.kid, m)) for j in S for m in ([msg[j]] if isinstance(msg, dict) else [msg])]

    def attempt(w, g, S, k=0, msg=b"m", lie=lambda st, v, x: x, stop=9, **more):
        """Steps 6 to 8 on cores. Gives the honest signers that take true."""
        w.agree(S, msg)
        at, setup = w.at, {x: y for x, y in more.items() if x == "setup"}
        w.m = m = {1: {j: at[j].top(g=g, k=k, msg=msg[j] if isinstance(msg, dict) else msg, **setup) for j in S}}
        if None in [x is not None or None for x in m[1].values()] or stop == 1:
            return []
        w.W = {v: lie("top", v, sum(m[1].values()) & 15) for v in S}
        m[2] = {j: at[j].low(g=g, k=k, W=w.W[j], **setup) for j in S}
        if None in [x is not None or None for x in m[2].values()] or stop == 2:
            return []
        w.psi = {v: lie("low", v, sum(m[2].values()) % Q) for v in S}
        m[3] = {j: at[j].eight(g=g, k=k, psi=w.psi[j], **more) for j in S}
        if None in m[3].values():
            return []
        sums = {v: {n: RING[n].total(np.concatenate([m[3][j][v][n] for j in S if j != v])) for n in "RF"} for v in S}
        sums = {v: lie("sums", v, sums[v]) for v in S}
        return [v for v in S if not at[v].corrupt and at[v].decide(g=g, k=k, sums=sums[v])]

    def sign(w, g, S, k, msg):
        """The capped window on one attempt. True if OpenSSL's verifier accepts."""
        w.agree(S, msg)
        key, m = w.p[S[0]].store["key"][w.kid], {j: w.p[j].r_top(g=g, k=k, msg=msg) for j in S}
        top_ = np.bitwise_xor.reduce([x["w"] for x in m.values()])
        m = {v: w.p[v].r_low(g=g, k=k, w=top_, tag=np.bitwise_xor.reduce([x["tags"][v] for j, x in m.items() if j != v])) for v in S}
        m = {v: w.p[v].r_release(g=g, k=k, psi=sum(x["psi"] for x in m.values()) % Q, tag=sum(x["tags"][v] for j, x in m.items() if j != v) % Q) for v in S}
        if any(x is None for x in m.values()):
            return False
        z, w1, t1 = centre(sum(m.values()) + sum(w.p[j].delta(g=g, k=k) for j in w.all if j not in S)), word(top_.reshape(4, 6, 256)), power2round(key.t.reshape(6, 256))[0]
        pk = pk_encode(key.rho, t1)
        ct = challenge(message_rep(pk, msg), w1)
        h = high_bits(image(expand_a(key.rho), z) - turn_c(sample_in_ball(ct), t1 << 13)) != w1
        return abs(z).max() < G1 - BETA and h.sum() <= OMEGA and verifies(pk, sig_encode(ct, z, h), msg)
