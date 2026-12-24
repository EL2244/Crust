"""The steps after a pass (Tables C and D in proofs/resets-seeds.md) and the coordinator, for resets_seeds_inputs.py. Each signer is a model with one coefficient."""
from _resets_seeds_parties import *


class Holder(Engine):
    def set_of(s, r): return tuple(range(r["p"].f))

    def deal(s, r):
        """Dealt values: the dealer lists one slice for each other party, and makes the seed of a set."""
        if s.j != r["dealer"]:
            return {}
        r["setseed"] = seed = s.net.F(s.store["kept"], "set", r["rid"]) if s.keeps("the seed of a set from its own key") else s.net.hash((r["more"],), "set")
        return {l: (s.net.draw(s.pair(l), "deal", r["rid"]), xor(seed, s.net.F(s.pair(l), "seed", r["rid"], s.j, l)) if l not in s.set_of(r) else b"") for l in r["who"] if l != s.j}

    def slices(s, r, digests, own):
        mine = s.j == r["dealer"]
        s.base(len(digests) == r["p"].N and all(len(h) == 32 for h in digests) and (mine or 0 <= own[0] < PRIME and len(own[1]) == 32 * (s.j not in s.set_of(r))), "form")
        s.need(its_own_digest_of_slices=digests[s.j] == H("slices", r["rid"], s.j, own))
        r["slice"] = own
        s.dealt(r)

    def dealt(s, r):
        d, U = r["dealer"], s.set_of(r)
        if s.j != d:
            s.source(r, "b", [0])
            r["w"]["b"][0] += s.net.draw(s.pair(d), "deal", r["rid"]) - r["slice"][0]
            r["setseed"] = xor(r["slice"][1], s.net.F(s.pair(d), "seed", r["rid"], d, s.j)) if s.j not in U else None
        r["w"]["set"] = {0: s.net.draw(r["setseed"], "set", r["rid"]) * phi(U, s.j, 0) if s.j not in U else Lin(0)}

    def turn(s, att, at, to):
        a = s.att.get(att)
        s.base(a and a["step"] == at, "order")
        a["step"] = to
        return a, s.store["key"][a["kid"]]["w"]

    @step("att", "msg", "A")
    def run(s, att, msg, A):
        a = s.att.get(att)
        s.base(a and s.j in a["S"] and len(set(A)) == len(A) == a["p"].f + 1 and set(A) <= set(a["S"]) and (s.j not in A or msg in s.caller["approved"]), "request")
        a, key = s.turn(att, "batch", "spent")
        p, O = a["p"], a["S"]
        s.cur = r = dict(p=p, prog="run", kid=a["kid"], who=O, pre=a["pre"], S=O, guards=O, w=key | a["w"], known={}, pub={}, rows=[], extra=[], r=0, sent=0, lean=p.lean, rid=a["rid"], msg=msg, A=A)
        r["g0"] = r["g"] = H("run", att, msg, A)
        s.build(r)
        r["ok"] = not p.approve
        return {v: s.net.F(s.pair(v), "approve", r["g0"], s.j, v) for v in O if v != s.j and s.j in A and p.approve}

    @step("macs")
    @ends
    def approved(s, macs):
        r = s.cur
        s.base(not r["ok"] and macs == xors(s.net.F(s.pair(l), "approve", r["g0"], l, s.j) for l in r["A"] if l != s.j), "approval")
        r["ok"] = True
        return True

    @step("att")
    def release(s, att):
        a, key = s.turn(att, "run", "spent")
        who = a["S"][:a["p"].f + 1]
        return dict(z=(a["w"]["y"][0] + key["s", 0][0] * a["c"]) * weight(s.j, who, 0) + s.pad(who, "release", a["g"]) if s.j in who else Lin(0))

    @step("att", "msg")
    def top(s, att, msg):
        s.base(msg in s.caller["approved"] and s.j in s.att.get(att, dict(S=()))["S"], "approval")
        a, _ = s.turn(att, "batch", "top")
        a["d"] = H(a["g"], msg)
        return dict(top=a["w"]["y", 0][0] * weight(s.j, a["S"], 0) + s.pad(a["S"], "top", a["d"]))

    @step("att", "top")
    def respond(s, att, top):
        a, key = s.turn(att, "top", "spent")
        s.base(0 <= top < PRIME, "form")
        d = H(a["d"], top)
        return dict(z=s.noise(a, "y") + key["s", 0][0] * number(d) * weight(s.j, a["S"], 0) + s.pad(a["S"], "respond", d))

    @step("att", "more?", "digest?")
    def commit(s, att, more=None, digest=None):
        a, _ = s.turn(att, "batch", "committed")
        if more and "late" in a and not s.keeps("seeds read the bytes of the string"):
            s.seeds(a, more)
        if a["p"].second:
            part = a["seed"] if more is None or s.keeps("the bytes of Commit from the own key") else more
            a["seed"] = s.net.hash((a["own"], part), s.j, a["g"] if digest is None or s.keeps("the last digest from memory") else digest)
        return dict(e=s.noise(a, "y") + (a["w"]["y", 0][0] - a["w"]["mu"][0]) * weight(s.j, a["who"], 0) + s.pad(a["who"], "commit", a["g"]))

    @step("att", "msg", "w")
    def sign(s, att, msg, w):
        s.base(msg in s.caller["approved"] and s.j in s.att.get(att, dict(S=()))["S"] and 0 <= w < PRIME, "approval")
        a, key = s.turn(att, "committed", "spent")
        d = H(a["g"], w, msg)
        return dict(z=(a["w"]["mu"][0] + key["s", 0][0] * number(d)) * weight(s.j, a["S"], 0) + s.pad(a["S"], "sign", d))


class Lead:
    """The coordinator and the network. A play watches stages through at(stage), and changes replies through lie(round, target, reply)."""

    def __init__(L, net, C=(0,), sets=(), at=None, **fields):
        L.net, L.C, L.prof, L.kept = net, set(C), Prof(**fields), {}
        p, key = L.prof, lambda: net.rng.bytes(32)
        pair, L.seed, cover = ({x: key() for x in xs} for xs in (combinations(p.all, 2), combinations(p.all, p.f), p.covers))
        L.p = [Holder(net, j, j in L.C, dict(pair={l: pair[min(j, l), max(j, l)] for l in p.all if l != j}, seed={U: k for U, k in L.seed.items() if j not in U},
                                             cover={B: k for B, k in cover.items() if j in B}, kept=key(), prof={}, key={}, small={})) for j in p.all]
        L.ever = set()
        L.admit(*sets)
        for j in L.C:
            net.tell(L.p[j].store["kept"], *[k for n in ("pair", "seed", "cover") for k in L.p[j].store[n].values()])
        L.ok = all([x.take_profile(fields=fields) for x in L.p])
        L.kid = L.ok and L.batch(p.all, p.hash, at=at)
        L.keyrid = L.kid and L.rid
        L.slots = L.kid and [L.src(("s", t)) for t in range(p.k)]
        L.key = L.kid and L.slots[:1]

    def admit(L, *sets):
        """Callers admit these sets of guards in place of earlier ones."""
        L.now, L.ever = set(sets), L.ever | set(sets)
        for x in L.p:
            x.store["admitted"] = set(sets)

    def data(L, n=64):
        x = L.net.rng.bytes(n)
        L.net.tell(x)
        return x

    def say(L, m): return L.net.show(m)
    def src(L, name, owner=None, rid=None): return total(L.net.draw(k, "src", rid or L.rid, name) for U, k in L.seed.items() if owner not in U)
    def snap(L, *who): L.kept.update({j: L.p[j].twin() for j in who})
    def smaller(L, who):
        """An ideal set-up among fewer holders, which all of them admit."""
        seed = {U: L.net.rng.bytes(32) for U in combinations(who, L.prof.f)}
        for j in who:
            L.p[j].store["small"][who] = mine = {U: k for U, k in seed.items() if j not in U}
            L.net.tell(*mine.values() if j in L.C else ())
        return [L.p[j] for j in who]

    def approve(L, msg, who): [L.p[j].caller["approved"].add(msg) for j in who]

    def batch(L, S, kid=None, dealer=None, at=None, lie=None, procs=None, more={}):
        P, at = procs or L.p, at or (lambda L, stage: None)
        salts = {x.j: L.say(x.salt(kid=kid or L.kid, data=L.data())) for x in P}
        at(L, "salt")
        return L.named(P, dict(kid=kid or L.kid, who=tuple(salts), S=tuple(S), salts=salts, dealer=S[-1] if dealer is None else dealer, **more), at, lie)

    def named(L, P, q, at=lambda L, stage: None, lie=None):
        L.q, macs = q, {x.j: L.say(x.join(**q, more=L.data())) for x in P}
        if None in macs.values():
            return None
        L.rid, L.macs = P[0].cur["rid"], {x.j: xors(macs[l][x.j] for l in macs if l != x.j) for x in P}
        at(L, "join")
        return L.rounds(P, at, lie) if all([x.joined(macs=L.macs[x.j]) for x in P]) else None

    def rounds(L, P, at, lie=None):
        rd, L.sent, L.told, L.g = 0, {}, {}, {}
        while True:
            rd += 1
            at(L, ("send", rd))
            L.sent[rd] = m = {x.j: L.say(x.send(more=L.data())) for x in P}
            if None in m.values():
                return None
            L.told[rd] = told = L.add(P[0].cur, rd, m)
            at(L, rd)
            go = [x.take(**(lie(rd, x.j, copy.deepcopy(told[x.j])) if lie else told[x.j])) for x in P]
            if None in go:
                return None
            L.g[rd] = P[0].cur["g"]
            if not any(go):
                break
        L.wire = {n: total(x.cur["w"][n][min(v)] * weight(x.j, x.cur["who"], min(v)) for x in P) for n, v in P[0].cur["w"].items()}      # for the judge of a play
        at(L, "last")
        L.m = m = {x.j: L.say(x.verdict(more=L.data())) for x in P}
        L.sums = {v: val(total(m[j][v] for j in m if j != v)) for v in m} if None not in m.values() else None
        at(L, "verdict")
        got = L.sums and [x.finish(sum=L.sums[x.j]) for x in P]
        return got[0] if got and all(got) else None

    def add(L, r, rd, m):
        """It takes off the seals and adds. It reads public data only: the program, the digest and the messages."""
        p, m, K, out = r["p"], {j: dict(x) for j, x in m.items()}, {}, {}
        now = [x for x in r["pl"] + r["extra"] if x["r"] == rd]
        for j, x in m.items():
            tags = [m[l].get("tags", {}).get(j, bytes(32)) for l in r["guards"] if l != j]
            key = flow(32, "hash", tags, ("shut", r["guards"], rd, r["g"], j))
            for i in x.get("shut", ()):
                x[i] = xor(x[i], flow(len(x[i]), key, i)) if isinstance(x[i], bytes) else val(x[i]) - number(key, (i,))
            if any(y["by"] == j and y["id"] in x.get("shut", ()) for y in now):
                K[j] = xors(tags)
        for x in now:
            if x["kind"] == "note":
                out[x["id"]] = m[x["by"]][x["id"]]
            elif x["grp"]:
                out[x["id"]] = sum(val(m[j]["bundle", x["grp"]]) * weight(j, r["who"], x["t"]) for j in m) % PRIME
            else:
                out[x["id"]] = sum(val(m[j].get(x["id"], 0)) for j in x["who"]) % PRIME
        name, told = lambda x: x["id"][0] if isinstance(x["id"][0], str) else x["id"][0][0], {}
        parts = p.parts.get(rd, ()) if r["prog"] == "batch" else ()
        own = {j: (val(d[0]), d[1]) for j, d in m[r["dealer"]]["deal"].items()} | {r["dealer"]: None} if "deal" in m[r["who"][0]] else {}
        for j in m:
            hid = {n for n, Z in parts if j in Z}
            told[j] = dict(reply={x["id"]: out[x["id"]] for x in now if x["to"] in (None, j) and name(x) not in hid})
            told[j].update({"K": K[j]} if j in K else {})
            told[j].update(dict(hashes={i: H("part", rd, r["g"], i, [out[x["id"]] for x in now if name(x) == n]) for i, (n, Z) in enumerate(parts) if j in Z}) if hid else {})
            if own:
                told[j]["reply"]["slices"], told[j]["slices"] = [H("slices", r["rid"], l, own[l]) for l in p.all], own[j]
        L.all = out
        return told

    def resume(L, x, rd, change=lambda q: q, more=1, **send):
        """A copy that has sent round rd takes a changed reply and sends on. Later replies are those of the true run."""
        for i in range(rd, rd + more):
            q = copy.deepcopy(L.told[i][x.j])
            if x.take(**(change(q) if i == rd else q)) is None:
                return None
            m = L.say(x.send(**dict(more=L.data()) | send)) if x.cur["r"] < x.cur.get("last", 99) else L.say(x.verdict(more=L.data()))
            if m is None:
                return None
        return m

    def start(L, P, att, msg, A):
        macs = {x.j: L.say(x.run(att=att, msg=msg, A=A)) for x in P}
        return None not in macs.values() and (not L.prof.approve or all([x.approved(macs=xors(macs[l][x.j] for l in A if l != x.j)) for x in P]))

    def finish(L, att, S, msg=b"m", at=lambda L, stage: None, lie=None, P=None):
        """The steps after a pass. It gives True if a true response shows."""
        p, P, rid = L.prof, P or L.p, L.rid
        L.approve(msg, S)
        noise = lambda: total(x.noise(x.att[att], "y") for x in P if p.form == "frazil" or x.j in S)
        both = lambda ms, k: None if None in ms else val(total(m[k] for m in ms))
        if p.form == "yedoma":
            O = [P[j] for j in S]
            g = L.start(O, att, msg, tuple(S[:p.f + 1])) and L.rounds(O, at, lie)
            return bool(g) and both([L.say(x.release(att=g)) for x in O], "z") == val(L.src("y", rid=rid) + L.key[0] * O[0].att[g]["c"])
        if p.form == "frazil":
            at(L, "commit")
            e = both([L.say(x.commit(att=att)) for x in P], "e")
            z = e is not None and both([L.say(P[j].sign(att=att, msg=msg, w=e)) for j in S], "z")
            y = total(x.att[att]["w"]["y", 0][0] * weight(x.j, p.all, 0) for x in P)
            return z is not None and (z + e) % PRIME == val(y + noise() + L.key[0] * number(H(att, e, msg)))
        L.topped = top = both([L.say(P[j].top(att=att, msg=msg)) for j in S], "top")
        at(L, "top")
        z = top is not None and both([L.say(P[j].respond(att=att, top=top)) for j in S], "z")
        return z is not None and z == val(noise() + L.key[0] * number(H(H(att, msg), top)))
