"""Parties of cores_adaptive_inputs.py: Nunatak on cores with the rows of Tables E and F (proofs/cores-adaptive.md).

The engine is ideal: it makes keys and batches once all honest preparers have joined one name, passes a key on one true view only, hands each signer its terms at its pass, and answers Check.
A generated key comes from the seeds by the trits of specs/seed-engine.md and specs/nunatak-cores.md. The engine gives the replies for squares, cubes, rho and t, and each holder forms its points from its own seeds.
Batches read no seed. Signatures on reports are ideal too. Rows E3 and E4 are duties of a caller, and a test on the number of the link stands in for its record.
The MACs of approvals and the steps after the message are real, at full size, in one stage, under layer keys, with SHAKE256 for F and Hash. For the plays on panels and pads, openings of rho and t run beside this on one value each, as linear forms.
Tests of the base that no row here changes are always made, under the name "base".
"""
from itertools import combinations

import numpy as np
from cryptography.hazmat.primitives.asymmetric.mldsa import MLDSA65PublicKey
from _fips204 import *
from _inputs_kit import *

G, R = 2 * G2, 11
CELL = (Q - 1) >> R
mul = lambda c, v: centre(intt(ntt(c) * ntt(v % Q) % Q))
hashed = lambda msg: H("message", b"\0\0" + msg)
def xors(xs):
    out = bytes(32)
    for x in xs: out = xor(out, x)
    return out
def weight(j, among, m):
    out = 1
    for i in among:
        if i != j: out = out * (i + 1) * pow(i - j, -1, m) % m
    return out
def profile(N, f, T, M, na=0, sets=("all",), form="rules"): return dict(N=N, f=f, T=T, M=M, na=na, sets=sets, form=form)
def admitted(p):
    """The list that a party forms from the profile: all sets of T, one set, or the runs of neighbours in a cycle."""
    kind, *a = p["sets"]
    if kind == "cycle": return [tuple(sorted({a[0][(i + k) % len(a[0])] for k in range(p["T"])})) for i in range(len(a[0]))]
    return [tuple(a[0])] if kind == "one" else list(combinations(range(p["N"]), p["T"]))


def phi(U, j, m): return int(np.prod([(i - j) * pow(i + 1, -1, m) % m for i in U], dtype=object)) % m


COUNT = (L + K) * 256
residues = lambda k, *label: (np.frombuffer(flow(8 * (2 * COUNT + 8), k, *label), "<u8") % Q).astype(np.int64)
def power(a, e):
    out = np.ones_like(a)
    for bit in bin(e)[2:]: out = out * out % Q * (a if bit == "1" else 1) % Q
    return out
def trits(a, a2, cube):
    """The key from residues, their squares and the opened cubes, or a point of the key from points of the first two. A cube that is zero takes a spare."""
    use, zero = np.arange(2 * COUNT), np.flatnonzero(cube[:2 * COUNT] == 0); use[zero] = [i for i in range(2 * COUNT, 2 * COUNT + 8) if cube[i]][:len(zero)]
    i = power(cube[use], 1862315 * (Q - 2) % (Q - 1)); t = (a[use] * i - a2[use] * i % Q * i) % Q * pow(1898495, -1, Q) % Q
    return ((t[:COUNT] + 3 * t[COUNT:]) % Q).reshape(L + K, 256)


class Key:
    def __init__(k, rho, s, t=None):
        """A key. With t it is a guess s for the public key of rho and t."""
        k.rho, k.s1, k.s2, k.A = rho, s[:L], s[L:], expand_a(rho)
        k.t = (intt(mat(k.A, ntt(k.s1))) + k.s2) % Q if t is None else t
        k.t1, k.t0 = power2round(k.t); k.pk = pk_encode(k.rho, k.t1)
    def sign(k, msg, rng):
        while True:
            y = rng.integers(-G1 + 1, G1 + 1, (L, 256)); w = intt(mat(k.A, ntt(y % Q))) % Q; w1 = high_bits(w)
            ct = challenge(message_rep(k.pk, msg), w1); c = sample_in_ball(ct); z = y + mul(c, k.s1)
            u = (w - mul(c, k.s2)) % Q; h = (high_bits((u + mul(c, k.t0)) % Q) != w1).astype(int)
            if np.abs(z).max() < G1 - BETA and np.abs(centre(u - G * w1)).max() < G2 - BETA and (high_bits(u) == w1).all() and h.sum() <= OMEGA: return sig_encode(ct, z, h)
def stock(p, source):
    """A stock key with points of degree f, as a function of a string."""
    r = np.random.default_rng(list(H("key", source))); rho, s, co = r.bytes(32), r.integers(-4, 5, (L + K, 256)), r.integers(0, Q, (p["f"], L + K, 256))
    k = Key(rho, s); k.points = [(s + sum(co[i] * pow(j + 1, i + 1, Q) % Q for i in range(p["f"]))) % Q for j in range(p["N"])]; return k
def verifies(pk, sig, msg):
    try: MLDSA65PublicKey.from_public_bytes(pk).verify(sig, msg); return True
    except Exception: return False


class Ring(Net):
    """A net with the ideal engine and the log that the judges read."""
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop); n.party, n.joined, n.made, n.calls, n.seeds, n.log, n.given = {}, {}, {}, {}, {}, [], set()
        n.terms, n.views, n.late, n.opened = {}, {}, False, {}
    def on(n, rid, parties): return all(n.party[j].corrupt or j in n.joined.get(rid, ()) for j in parties)
    def verdict(n, rid, panel):
        """All honest holders hold one view, and its replies are the sums of the terms of the whole panel."""
        seen = {repr(n.views.get((rid, j))) for j, x in n.party.items() if not x.corrupt}
        true = [sum(n.terms.get((rid, place, j), Lin({-1: 1})) for j in panel) for place in ("rho", "t")]
        return seen == {repr(true)}
    def key(n, su, rid):
        """The public replies of a key generation."""
        if rid not in n.made:
            ks = n.seeds[su].values(); a, mask = (sum(residues(k, use, rid) for k in ks) % Q for use in ("source", "mask")); cube = a * a % Q * a % Q
            key = n.made[rid] = Key(xors(flow(32, k, "rho", rid) for k in ks), centre(trits(a, a * a % Q, cube)))
            n.opened[rid] = dict(square=(a * a - mask) % Q, cube=cube, rho=key.rho, t=key.t)
        return n.opened[rid]
    def batch(n, rid, key, S, count):
        if rid not in n.made:
            r, T, n.made[rid] = n.rng, len(S), []
            parts = lambda v, m: (lambda a: np.concatenate([a, [(v - a.sum(0)) % m]]))(r.integers(0, m, (T - 1,) + v.shape))
            while len(n.made[rid]) < count:
                xi, xi2, u, u2 = r.integers(0, Q, (L, 256)), r.integers(0, Q, (K, 256)), r.integers(0, 8, (T, L, 256)), r.integers(0, 16, (T, K, 256)).sum(0)
                m, m2 = r.integers(-4, 5, (T, L, 256)), r.integers(-4, 5, (T, K, 256)); arc = (u.sum(0) - xi) % 8
                y = ((xi + arc - u.sum(0)) // 8 - G - m.sum(0)) % Q
                d = parts((intt(mat(key.A, ntt(y))) + m2.sum(0) + (u2 - xi2) * pow(16, -1, Q)) % Q, Q)
                if (d == Q - 1).any(): continue
                J = ((d // CELL).sum(0) + (1 << (R - 5)) + T // 2) % (1 << R); x = (xi2 + 16 * CELL * J) % Q; W = (u2 - x - (J >> (R - 4))) % 16
                n.made[rid].append(dict(J=J, arc=arc, W=W, x=x, xi=xi, key=key, own=list(zip(parts(W, 16), parts(xi2, Q), parts(xi, Q), 8 * m + u))))
        return n.made[rid]
    def check(n, rid, k, S, d, c, W, p2, p1):
        a = n.made[rid][k]
        return all(n.party[j].corrupt or n.calls.get((rid, k, j)) == d for j in S) and (W == a["W"]).all() and ((p2 - a["x"] + 16 * mul(c, a["key"].s2)) % Q == 0).all() and ((p1 - a["xi"] - 8 * mul(c, a["key"].s1)) % Q == 0).all()


class Holder(Party):
    def __init__(s, net, j, p, corrupt=False):
        super().__init__(net, j, corrupt); net.party[j] = s
        s.history, s.want, s.p, s.setups, s.keys, s.dealer, s.owner, s.plants = [], p, None, {}, {}, None, None, False
        s.held, s.sent, (s.sk, s.vk) = {}, {}, net.pair("sig")
        s.restart()
    def fresh(s, size=32): s.history.append(super().fresh(size)); return s.history[-1]
    def fall(s): s.corrupt = True; s.net.tell(*s.history); s.net.log.append(("fall", s.name))
    def forms(s, rule): s.net.met.add(rule); return rule not in s.net.drop
    def base(s, ok):
        if not (s.corrupt or ok): raise Refused("base")
    def keep(s, su, holders, pairs, seeds):
        s.setups[su] = dict(holders=holders, pairs=pairs, seeds=seeds); s.history += list(pairs.values()) + list(seeds.values())
        if s.corrupt: s.net.tell(*s.history)
        return True

    # The caller's acts.
    def approve_msg(s, kid, msg): s.approvals.add((kid, msg)); s.named = (kid, msg); s.net.given.add((s.name, kid, msg))
    def take_back(s, kid, msg):
        s.approvals.discard((kid, msg))
        for g, b in s.batches.items():
            if b["kid"] == kid:
                for a in b["att"].values(): a["at"] = "closed" if a.get("msg") == msg else a["at"]
                s.passed.get(g, set()).discard(hashed(msg))
                if s.keeps("take back drops"): s.sent.get(g, set()).discard(hashed(msg)); s.held.get(g, set()).discard(hashed(msg))
    def restart(s):
        s.salt, s.work, s.batches, s.approvals, s.named, s.passed = None, None, {}, set(), None, {}
        if s.keeps("restart drops"): s.held, s.sent = {}, {}

    @step()
    def take_profile(s):
        p = s.want; kind, *a = p["sets"]; s.base(1 <= p["f"] and 2 * p["f"] < p["M"] <= p["N"] and p["f"] < p["T"] <= p["M"] and p["T"] + p["na"] <= p["N"])
        s.base(all(set(S) <= set(range(p["N"])) for S in admitted(p)))
        s.need(size_of_a_cycle=kind != "cycle" or len(a[0]) == 2 * p["f"] + 1, sets_of_T=all(len(set(S)) == p["T"] for S in admitted(p)))
        s.p = p; return True
    @step("link", "salt", "holders", "pairs", "seeds")
    def take_deal(s, link, salt, holders, pairs, seeds):
        """Dealt pair keys with a set-up on them, or dealt pair keys alone (no seeds), on which the holders make the set-up."""
        s.base(s.p and link == s.dealer and holders == list(range(s.p["N"])))
        s.need(dealer_outside=link not in holders)
        return s.keep(H("dealt", link, salt, holders), holders, pairs, seeds)
    @step("link", "name", "su", "rho", "t", "point")
    def take_split(s, link, name, su, rho, t, point):
        s.base(s.p and s.p["form"] == "base" and link == s.owner and su in s.setups); s.need(owner_outside=link not in range(s.p["N"]))
        return s.store(H("import", link, su, name, rho, t), su, rho, t, point)
    def store(s, kid, su, rho, t, point):
        t1, t0 = power2round(t); s.keys[kid] = dict(p=s.p, pk=pk_encode(rho, t1), t0=t0, point=point, setups={su}); return kid
    @step("kid", "su")
    def admit(s, kid, su):
        s.base(su in s.setups and kid in s.keys); s.whole(su); s.keys[kid]["setups"].add(su); return True
    def whole(s, su): s.need(all_holders=s.p["form"] != "rules" or s.setups[su]["holders"] == list(range(s.p["N"])))
    @step("kid")
    def report(s, kid):
        s.base(kid in s.keys); return (s.name, s.net.sign(s.sk, "report", s.name, kid, H(s.keys[kid]["pk"]), s.keys[kid]["p"]))

    # Key generation.
    @step("kid", "su")
    def draw(s, kid, su):
        s.base(su in s.setups and (s.p and kid == H("profile", s.p) or kid in s.keys and su in s.keys[kid]["setups"])); s.whole(su)
        s.salt = (s.fresh(64), kid, su); return s.salt[0]
    @step("salts", "panel?")
    def join_key(s, salts, panel=None):
        s.base(s.salt and s.salt[1] == H("profile", s.p) and len(salts) == s.p["N"] and salts[s.name] == s.salt[0] and s.setups[s.salt[2]]["holders"] == list(range(s.p["N"])))
        own = list(range(s.p["N"] if s.p["form"] == "rules" else s.p["f"] + 1))
        s.need(senders_of_rho_and_t=panel is None); panel = panel or own
        rid = H("rid", s.salt[1:], salts, panel); s.work = dict(rid=rid, su=s.salt[2], panel=panel, d=rid, at=0, seen=[]); s.salt = None
        s.net.joined.setdefault(rid, set()).add(s.name); return rid
    @step("reply")
    def open_key(s, reply):
        """The reply to the round before, then the own term of rho or t. After the reply for t the holder hands its view to the check."""
        w, n = s.work, s.net; s.base(w and w.get("panel") and w["at"] < 3 and n.on(w["rid"], range(s.p["N"])))
        w["d"] = H(w["d"], reply); w["seen"] += [reply] * (w["at"] > 0); w["at"] += 1
        if w["at"] == 3: n.views[w["rid"], s.name] = w["seen"]; return "checked"
        if s.name not in w["panel"]: return "no place"
        place, own = ("rho", "t")[w["at"] - 1], weight(s.name, w["panel"], PRIME)
        term = sum(n.stream(k, 1, place, w["rid"])[0] * phi(U, s.name, PRIME) for U, k in s.setups[w["su"]]["seeds"].items()) * own + (n.secret(1)[0] if s.plants else 0)
        n.terms[w["rid"], place, s.name] = term; n.log.append(("open", s.name, place))
        if not s.forms("pads on rho and t"): return term
        pad = lambda l: n.stream(s.setups[w["su"]]["pairs"][l], 1, place, w["d"], sorted((s.name, l)))[0] * (1 if s.name < l else -1)
        return term + sum(pad(l) for l in w["panel"] if l != s.name)
    @step()
    def pass_key(s):
        w = s.work; s.work = None; s.base(w and w.get("panel") and w["at"] == 3 and s.net.verdict(w["rid"], w["panel"]))
        o, point = s.net.key(w["su"], w["rid"]), lambda use: sum(residues(k, use, w["rid"]) * phi(U, s.name, Q) % Q for U, k in s.setups[w["su"]]["seeds"].items()) % Q
        return s.store(H("kid", w["rid"], s.p, o["rho"], o["t"]), w["su"], o["rho"], o["t"], trits(point("source"), (point("mask") + o["square"]) % Q, o["cube"]))

    # A batch.
    @step("preparers", "S", "others", "count", "salts", "form?")
    def join(s, preparers, S, others, count, salts, form=None):
        s.base(s.salt and s.salt[1] in s.keys and not s.work); _, kid, su = s.salt; p = s.keys[kid]["p"]
        s.base(len(preparers) == p["M"] and rising(preparers) and set(preparers) <= set(s.setups[su]["holders"]) and s.name in preparers and rising(S) and set(S) <= set(preparers))
        s.base(len(S) == p["T"]); s.need(admitted_S=tuple(S) in admitted(p))
        s.base(len(others) == p["na"] and rising(others) and set(others) <= set(s.setups[su]["holders"]) - set(S) and 0 < count <= 64 and len(salts) == p["M"] and salts[preparers.index(s.name)] == s.salt[0])
        s.need(form_from_the_profile=form is None); form = form or p["form"]
        rid = H("rid", kid, su, preparers, S, others, count, salts, form); s.salt = None
        s.work = dict(rid=rid, kid=kid, su=su, preparers=preparers, S=S, others=others, count=count, form=form)
        s.net.joined.setdefault(rid, set()).add(s.name); return rid
    @step()
    def pass_batch(s):
        b = s.work; s.base(b and "S" in b and s.net.on(b["rid"], b["preparers"])); s.work = None
        made = s.net.batch(b["rid"], s.net.truth[b["kid"]], b["S"], b["count"]); g = H("last", b["rid"])
        b["att"] = {k: dict(at="ready", J=a["J"], own=a["own"][b["S"].index(s.name)]) for k, a in enumerate(made)} if s.name in b["S"] else {}
        s.batches[g] = b; return g

    # Approvals.
    def layer(s, kid, su, l): return s.net.F(s.setups[su]["pairs"][l], "layer", kid, su, sorted((s.name, l)))
    def mac(s, name, kid, su, g, h, a, b):
        if name == "assent":
            name, g, h = name if s.forms("own name") else "approve", g if s.forms("g in the label") else b"", h if s.forms("message in the label") else b""
            a, b = (a, b) if s.forms("ends in order") else (min(a, b), max(a, b))
        return flow(32, "F", s.layer(kid, su, a + b - s.name), (name, g, h, a, b))
    @step("su", "S", "g")
    def approve(s, su, S, g):
        s.base(s.named in s.approvals); kid, msg = s.named; p = s.keys[kid]["p"]
        s.base(p["na"] > 0 and su in s.keys[kid]["setups"] and len(S) == p["T"] and rising(S) and set(S) <= set(s.setups[su]["holders"]) - {s.name} and len(g) == 32); s.whole(su)
        s.net.log.append(("approve", s.name, kid, g, hashed(msg), s.corrupt)); return {j: s.mac("approve", kid, su, g, hashed(msg), s.name, j) for j in S}
    @step("g", "macs")
    def approved(s, g, macs):
        b = s.batches.get(g); s.base(b and b["att"] and b["others"] and s.named in s.approvals and s.named[0] == b["kid"]); h = hashed(s.named[1])
        s.base(macs == [s.mac("approve", b["kid"], b["su"], g, h, a, s.name) for a in b["others"]])
        (s.passed if s.keeps("marks apart") else s.held).setdefault(g, set()).add(h); return True
    @step("g", "msg?", "h?", "su?", "S?")
    def assent(s, g, msg=None, h=None, su=None, S=None):
        b, named = s.batches.get(g), s.named
        if not s.keeps("approval of the caller") and msg is not None and b: named = (b["kid"], msg)
        s.need(approval_of_the_caller=named in s.approvals, batch_held=bool(b))      # with no batch, set-up and set come from the request, and the key from the approval
        s.base(named and (b or su in s.keys[named[0]]["setups"] and S and set(S) <= set(s.setups[su]["holders"])))
        b = b or dict(kid=named[0], su=su, S=S, form=s.keys[named[0]]["p"]["form"])
        s.need(as_a_signer=s.name in b["S"], kid_of_the_approval=b["kid"] == named[0]); s.base(b["form"] == "rules")
        h = hashed(named[1]) if s.keeps("own message") or h is None else h
        s.sent.setdefault(g, set()).add(h); s.net.log.append(("assent", s.name, b["kid"], g, h, s.corrupt))
        return {l: s.mac("assent", b["kid"], b["su"], g, h, s.name, l) for l in b["S"] if l != s.name}
    @step("g", "h", "total", "senders?")
    def assented(s, g, h, total, senders=None):
        b = s.batches.get(g); s.base(b and b["att"] and b["form"] == "rules" and len(h) == len(total) == 32)
        s.need(own_first=s.marked(s.sent, g, h, "sent in this batch", "sent on this hash"))
        senders = [l for l in b["S"] if l != s.name] if s.keeps("senders of the sum") or senders is None else senders
        s.need(the_sum=total == xors(s.mac("assent", b["kid"], b["su"], g, h, l, s.name) for l in senders))
        s.held.setdefault(g, set()).add(h); return True

    def marked(s, marks, g, h, batch, message):
        sets = [marks.get(g, set())] if s.keeps(batch) else list(marks.values())
        return any(h in x if message is None or s.keeps(message) else x for x in sets)

    # The steps after the message.
    def pad(s, b, name, d, shape, m):
        one = lambda l: np.frombuffer(flow(8 * shape * 256, s.layer(b["kid"], b["su"], l), name, b["kid"], d, sorted((s.name, l))), "<u8").reshape(shape, 256) % m
        return sum(one(l).astype(np.int64) * (1 if s.name < l else -1) for l in b["S"] if l != s.name)
    def at(s, g, k, state):
        b = s.batches.get(g); s.base(b and k in b["att"]); a = b["att"][k]
        if a["at"] != state: a["at"] = "closed"; raise Refused("base")
        return b, a, s.keys[b["kid"]]
    @step("g", "k")
    def start(s, g, k):
        b, a, key = s.at(g, k, "ready"); s.base(s.named in s.approvals and s.named[0] == b["kid"]); h = hashed(s.named[1])
        if b["form"] == "rules": s.need(test_before_Top=s.marked(s.held, g, h, "held in this batch", "held on this message"))
        if b["others"]: s.need(approvers_before_Top=s.marked(s.passed if s.keeps("marks apart") else s.held, g, h, "approvers of this batch", None))
        a.update(at="top", msg=s.named[1], d=H("view", g, k, h)); s.net.log.append(("top", s.name, g, b["kid"], a["msg"], s.corrupt))
        return (a["own"][0] + s.pad(b, "top", a["d"], K, 16)) % 16
    @step("g", "k", "reply")
    def block(s, g, k, reply):
        b, a, key = s.at(g, k, "top"); s.base(reply.shape == (K, 256) and ((0 <= reply) & (reply < 16)).all())
        w1 = (reply + (a["J"] >> (R - 4))) % 16; c = sample_in_ball(challenge(message_rep(key["pk"], a["msg"]), w1))
        a.update(at="block", W=reply, w1=w1, c=c, d=H(a["d"], reply))
        return (a["own"][1] - 16 * (mul(c, key["point"][L:]) * weight(s.name, b["S"], Q) % Q) + s.pad(b, "block", a["d"], K, Q)) % Q
    @step("g", "k", "reply")
    def nonce(s, g, k, reply):
        b, a, key = s.at(g, k, "block"); a["at"] = "closed"; s.base(reply.shape == (K, 256) and ((0 <= reply) & (reply < Q)).all())
        p2 = (reply + 16 * CELL * a["J"]) % Q; v = (p2 + a["w1"] - 8 * G) // 16 + mul(a["c"], key["t0"])
        if not (((16 * BETA <= p2) & (p2 < Q - 16 * BETA - 16)).all() and ((v > G2) | (v <= -G2)).sum() <= OMEGA): return "closed"
        a.update(at="nonce", p2=p2, d=H(a["d"], reply)); s.net.calls[b["rid"], k, s.name] = a["d"]
        return (a["own"][2] + 8 * (mul(a["c"], key["point"][:L]) * weight(s.name, b["S"], Q) % Q) + s.pad(b, "nonce", a["d"], L, Q)) % Q
    @step("g", "k", "reply")
    def release(s, g, k, reply):
        b, a, key = s.at(g, k, "nonce"); a["at"] = "closed"; s.base(reply.shape == (L, 256) and ((0 <= reply) & (reply < Q)).all())
        s.base(s.net.check(b["rid"], k, b["S"], a["d"], a["c"], a["W"], a["p2"], reply))
        if not ((8 * BETA <= reply) & (reply < Q - 8 * BETA)).all(): return "closed"
        m = 1 << (72 * len(b["S"]) - 1).bit_length(); return (a["own"][3] + s.pad(b, "release", H(a["d"], reply), L, m)) % m


class Outsider(Party):
    """Publishes a key on reports, against its own record of the holders and the profile."""
    def __init__(s, net, p, vks): super().__init__(net, "outsider"); s.p, s.vks = p, vks
    @step("kid", "pk", "reports")
    def publish(s, kid, pk, reports):
        good = {j for j, sig in reports if j in range(s.p["N"]) and s.net.valid(s.vks[j], sig, "report", j, kid, H(pk), s.p)}
        s.need(reports_of_all=len(good) == s.p["N"]); return bool(good)
