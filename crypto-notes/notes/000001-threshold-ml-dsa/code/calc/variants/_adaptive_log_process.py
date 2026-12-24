"""Processes of Gyre on a log with the lasting dealing (proofs/adaptive-gyre.md, Table C). Used by adaptive_log_inputs.py."""
from _adaptive_log_dealing import *


def size(com): return len(com["keys"]), com["T"], com["f"], min(com["f"], len(com["keys"]) - com["T"])
def places(com): return list(range(1, len(com["keys"]) + 1))


def fits(com, j, head):
    """R3 on a lasting header."""
    others = [l for l in places(com) if l != j]
    return set(head) == {"Z", "roots", "troot", "Sigma"} and head["Z"] == after(j, others, com["f"]) and sorted(head["roots"]) == others and len(head["Sigma"]) == com["f"] + 1


class Process(Party):
    def __init__(s, net, disk, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.disk, s.j, s.life, s.approved, s.outs, s.S, s.marks = disk, j, net.rng.bytes(8), [], {}, {}, []
        if corrupt:
            net.tell(disk["seed"], disk["sk"])

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def sign(s, *m): return s.net.sign(s.disk["sk"], *m)
    def names(s, sid): return (sid, 0 if s.forms("number zero") else 1)
    def chain(s, digest): return digest if s.forms("digest in call") else None

    def lasting(s, sid, digest, com, vals, bend=None, long=False):
        N, T, f, a = size(com)
        label = (sid if s.forms("sid in keys") else None, s.j, vals if s.forms("share in keys") else None, None if s.forms("no fresh bytes") else s.fresh())
        keys = {l: s.net.keys(s.disk["seed"], f, N, "lasting", label, l if s.forms("receiver in keys") else None) for l in places(com) if l != s.j}
        Z = after(s.j, keys, f) if s.forms("fixed set") else tuple(sorted(s.marks[:f] + list(after(s.j, set(keys) - set(s.marks), max(f - len(s.marks), 0)))))
        return deal(s.net, s.names(sid), s.chain(digest), s.j, places(com), f, Z, [vals[0] if s.forms("given mask") else None] + vals[1:], keys, bend, long)

    def stored(s, X, i, copy=None):
        """The lasting part of dealer i, under which a member tests."""
        out, (N, T, f, a) = X["out"], size(X["com"])
        head = out["pos"][i]["head"] if s.keeps("output header") or copy is None else copy
        if s.forms("lasting names"):
            return Part(s.net, s.names(out["sid"]), s.chain(out["digest"]), i, places(X["com"]), f, V + 1, head)
        return Part(s.net, (X["sid"], 1), None, i, X["members"], f, V + 1, head)

    @step("output", "sigs")
    def hold(s, output, sigs):
        com = output["signer"]
        s.need(endorsed=lambda: com in s.approved and all(p in places(com) for p in sigs) and sum(s.net.valid(com["keys"][p - 1], g, "endorse", output["sid"], H(output)) for p, g in sigs.items()) > com["f"],
               output_shape=lambda: all("share" in e or fits(output["com"], j, e["head"]) for j, e in output["pos"].items()))
        s.outs[H(output)] = output
        return True

    def own(s, out):
        """S8. A revealed position passes with no header."""
        e = out["pos"][s.j]
        if "share" in e:
            if not (s.forms("revealed passes") or s.corrupt):
                raise Refused("revealed passes")
            return None
        vals = s.net.unseal(e["box"], s.disk["seed"], "share-pad", out["sid"], s.j, e["nonce"])
        d = s.lasting(out["sid"], out["digest"], out["com"], vals)
        s.need(own_header=d["part"].head == e["head"])
        s.read = vals
        return d

    @step("opened")
    def join(s, opened):
        sid, out = H(opened), s.outs.get(opened["out"])
        com = out["com"] if out else opened["target"]
        if not com:
            raise Refused("J5")
        N, T, f, a = size(com)
        members = sorted(opened["lives"])
        if sid in s.S or opened["lives"].get(s.j) != s.life or not T <= len(members) <= T + a or not set(members) <= set(places(com)) or com not in s.approved or bool(out) != (opened["out"] is not None):
            raise Refused("J3 to J5")
        s.need(task_approved=opened["target"] in s.approved + [None], no_void=lambda: not out or not any(out["pos"][l].get("void") for l in members))
        last, x, bend = out and s.own(out), s.fresh(), getattr(s, "bend", {})
        if last and "last" in bend:
            last = bend["last"]
        keys = {l: s.net.keys(s.net.F(s.disk["seed"], x) if not s.corrupt else x, f, N, "hedge", sid, l) for l in members if l != s.j}
        new = deal(s.net, (sid, 1), None, s.j, members, f, after(s.j, keys, f), [None] * (ROWS + 1), keys, bend.get("new"))
        s.S[sid] = X = dict(sid=sid, open=opened, com=com, out=out, members=members, mine=(new, last), parts={}, got={}, pts={s.j: [new["own"], last and last["own"]]}, said={}, fwd={}, told={}, guilty=set(), deal=None)
        X["parts"][s.j] = [new["part"], last and last["part"]]
        s.net.show(new["part"].head)
        box = lambda d, l: dict(key=d["keys"][l], item=d["items"][l], path=d["path"])
        return dict(frames={l: dict(sid=sid, frm=s.j, head=new["part"].head, new=box(new, l), last=last and box(last, l) | ({} if s.forms("path resent") else dict(path={})), lhead=None if s.keeps("output header") else last and last["part"].head) for l in keys}, good=s.say(X, s.j, "good"))

    def say(s, X, i, word):
        h = H(X["parts"][i][0].head)
        return dict(by=s.j, i=i, head=h, word=word, sig=s.sign("statement", X["sid"], i, h, word))

    def true(s, X, m): return m["by"] in X["members"] and s.net.valid(X["com"]["keys"][m["by"] - 1], m["sig"], "statement", X["sid"], m["i"], m["head"], m["word"])
    def lasts(s, X, i): return bool(X["out"]) and "share" not in X["out"]["pos"][i]

    def header(s, X, i, head, copy=None):
        if i not in X["parts"]:
            X["parts"][i] = [Part(s.net, (X["sid"], 1), None, i, X["members"], X["com"]["f"], ROWS + 1, head), s.stored(X, i, copy) if s.lasts(X, i) else None]
        return X["parts"][i]

    @step("sid", "frm", "head", "new", "last", "lhead?", "share?")
    def take_deal(s, sid, frm, head, new, last, lhead=None, share=None):
        X = s.S[sid]
        if frm in X["got"] or frm not in X["members"]:
            raise Refused("R4, R5")
        p, q = s.header(X, frm, head, lhead)
        X["got"][frm], X["told"][frm] = (new, last), share
        if q and not s.keeps("degree"):
            q.shaped = lambda: True
        if not p.passes(s.j, **new):
            raise Refused("D7")
        s.need(good_both=lambda: bool(last) and q.passes(s.j, **last) if q else last is None)
        if (X["deal"] or {}).get(frm, H(p.head)) == H(p.head) or not s.keeps("counted header"):      # D13, for a frame that comes after DEAL
            X["pts"][frm] = [plus(b["item"], r.flow(s.j, b["key"][0])) if r and b else None for r, b in ((p, new), (q, last))]
            X["said"][frm] = True
        return s.say(X, frm, "good")

    @step("sid", "asker", "about", "goods")
    def answer(s, sid, asker, about, goods):
        X = s.S[sid]
        N, T, f, a = size(X["com"])
        ok = {m["by"] for m in goods if s.true(X, m) and m["i"] == s.j and m["head"] == H(X["parts"][s.j][0].head)}
        if len(ok) < T or asker not in ok or len(about) > len(X["members"]) - T or set(about) & ok or not set(about) <= set(X["members"]):
            raise Refused("D10")
        s.marks = [l for l in about if l not in s.marks] + s.marks
        return {l: [d and d["part"].give(l, asker, d["keys"][l], d["items"][l], d["path"]) for d in X["mine"]] for l in about}

    @step("sid", "i", "leaves", "goods")
    def forward(s, sid, i, leaves, goods):
        X = s.S[sid]
        p, q = X["parts"][i]
        ok = {m["by"] for m in goods if s.true(X, m) and m["i"] == i and m["head"] == H(p.head)}
        fine = {l: b for l, b in leaves.items() if p.valid(l, s.j, b[0]) and (not q or not s.keeps("leaf both") or b[1] and q.valid(l, s.j, b[1]))}
        done = (i == s.j or i in X["said"]) and set(X["members"]) - {i, s.j} <= ok | fine.keys()
        return dict(out={l: dict(sid=sid, i=i, frm=s.j, head=p.head, leaf=b) for l, b in fine.items()}, done=s.say(X, i, "done") if done else None)

    @step("sid", "words")
    def hold_deal(s, sid, words):
        X = s.S[sid]
        N, T, f, a = size(X["com"])
        words = [m for m in words if s.true(X, m)]
        by = lambda i, h, w: {m["by"] for m in words if (m["i"], m["head"]) == (i, h) and m["word"] in w}
        count = {i: h for i, h in {(m["i"], m["head"]) for m in words} if by(i, h, ("good", "done")) == set(X["members"]) or len(by(i, h, ("done",))) >= T}
        if len(count) < T or s.net.held.setdefault((sid, "DEAL"), H(words)) != H(words):
            raise Refused("D12, R7")
        X["deal"], X["digest"], X["good"] = count, H(words), {i: by(i, h, ("good", "done")) for i, h in count.items()}
        for i, h in count.items():
            if i in X["pts"] and H(X["parts"][i][0].head) != h and s.keeps("counted header"):
                X["pts"].pop(i), X["said"].pop(i, None)
        return sorted(count)

    @step("sid", "i", "fwd")
    def rebuild(s, sid, i, fwd):
        X = s.S[sid]
        f, got = X["com"]["f"], []
        fwd = {m["frm"]: m for m in fwd if H(m["head"]) == X["deal"][i] and m["frm"] in X["members"]}
        if i in X["pts"] or not fwd:
            raise Refused("D14")
        X["parts"].pop(i, None)
        for t, r in enumerate(s.header(X, i, next(iter(fwd.values()))["head"])):
            L = dict([(h, m["leaf"][t]) for h, m in sorted(fwd.items()) if r and m["leaf"][t] and r.valid(s.j, h, m["leaf"][t])][:f + 1])
            if r and len(L) <= f:
                raise Refused("D14")
            if r:
                k0, b = read({h: b["k"] for h, b in L.items()}, 0, KP), next(iter(L.values()))
                if not r.agree(s.j, k0, b["keyhash"], b["total"]):
                    X["guilty"].add(i)
                    return dict(sid=sid, i=i, frm=s.j, head=X["deal"][i] if s.forms("fresh digest") or not t else H(r.head), part=t, stubs={h: {k: b[k] for k in ("k", "cuthash", "leaves", "keyhash")} for h, b in L.items()}, total=b["total"], path=b["path"])
                cols = [coefs({h: b["cut"][u] for h, b in L.items()}) for u in range(len(b["cut"]))]
                got.append(plus(([cols[0][0]] + sum(cols[1:], []))[:r.count], r.flow(s.j, k0)))
        X["pts"][i] = (got + [None])[:2]
        return "points"

    @step("sid", "i", "frm", "head", "part", "stubs", "total", "path")
    def take_complaint(s, sid, i, frm, head, part, stubs, total, path):
        X = s.S[sid]
        f, both = X["com"]["f"], X["parts"][i]
        r = both[part]
        if not r or not head == X["deal"][i] == H(both[0].head) or frm in X["good"][i] or frm == i or s.j == i or len(stubs) != f + 1 or not all(r.stub(frm, h, b) for h, b in stubs.items()):
            raise Refused("D14")
        s.need(one_part=lambda: r.rooted(frm, total, path))
        if not any(x and x.rooted(frm, total, path) for x in both) or r.agree(frm, read({h: b["k"] for h, b in stubs.items()}, 0, KP), next(iter(stubs.values()))["keyhash"], total):
            raise Refused("D14")
        X["guilty"].add(i), X.setdefault("lack", {}).setdefault(i, set()).add(frm)
        s.corrupt or s.net.convicted.add((sid, i))
        if i not in X["said"]:
            return {}
        help_ = lambda t, x, b, m: dict(k0=b["key"][0], leaf=x.give(s.j, m, **b)) if x and (t == part or s.forms("help both")) else None
        return {m: dict(sid=sid, i=i, frm=s.j, help=[help_(t, x, b, m) for t, (x, b) in enumerate(zip(both, X["got"][i]))]) for m in X["members"] if m != i}

    @step("opened", "words", "i", "frm", "stubs", "total", "path", "lhead?")
    def judge(s, opened, words, i, frm, stubs, total, path, lhead=None):
        """A reader outside the session names the dealer of a lasting part."""
        out = s.outs.get(opened["out"])
        if not out:
            raise Refused("S7")
        X, f = dict(sid=H(opened), com=out["com"], members=sorted(opened["lives"])), out["com"]["f"]
        r = Part(s.net, s.names(out["sid"]), s.chain(out["digest"]), i, places(out["com"]), f, V + 1, out["pos"][i]["head"] if s.keeps("reader forms") or lhead is None else lhead)
        if any(s.true(X, m) and (m["by"], m["i"]) == (frm, i) for m in words) or len(stubs) != f + 1 or not all(r.stub(frm, h, b) for h, b in stubs.items()) or not r.rooted(frm, total, path):
            raise Refused("D14")
        return not r.agree(frm, read({h: b["k"] for h, b in stubs.items()}, 0, KP), next(iter(stubs.values()))["keyhash"], total)

    @step("sid", "i", "helps")
    def relay(s, sid, i, helps):
        X = s.S[sid]
        f, out = X["com"]["f"], {l: [None, None] for l in X.get("lack", {}).get(i, set()) | ({s.j} - X["good"][i])}
        for t, r in enumerate(X["parts"][i]):
            fit = lambda h, b: r and b and r.valid(h, s.j, b["leaf"]) and r.agree(h, b["k0"], b["leaf"]["keyhash"], b["leaf"]["total"])
            L = dict([(m["frm"], plus(m["help"][t]["leaf"]["cut"], cut(r.flow(m["frm"], m["help"][t]["k0"]), f, s.j))) for m in helps if i in X["guilty"] and fit(m["frm"], m["help"][t])][:f + 1])
            for l in out if len(L) > f else ():
                out[l][t] = vec(L, l)
        return out

    @step("sid", "i", "relays")
    def take_relays(s, sid, i, relays):
        X = s.S[sid]
        f, got = X["com"]["f"], []
        for t, r in enumerate(X["parts"][i]):
            sl = {h: v[t] for h, v in relays.items() if v[t]}
            B = r and decode(sl, f)
            if r and not B:
                raise Refused("D16")
            cols = r and [coefs({h: v[u] for h, v in B.items()}) for u in range(len(r.beta))]
            got.append(r and ([cols[0][0]] + sum(cols[1:], []))[:r.count])
        X["pts"][i] = got
        return True

    def value(s, X, n):
        D, f = sorted(X["deal"]), X["com"]["f"]
        r, g = divmod(n, len(D) - f)
        return sum((X["pts"][k][0][r + 1] * pow(k, g, PRIME) for k in D), 0) % PRIME

    def key(s, X):
        """X2, or the point that the ideal circuit of key generation gives."""
        if not X["out"]:
            return s.net.first[s.j]
        N, T, f, a = size(X["com"])
        Q = sorted(X["deal"])[:f + a + 1]
        one = lambda k: X["pts"][k][1][1:] if s.lasts(X, k) else X["out"]["pos"][k]["share"] if s.keeps("constant") or not X["told"].get(k) else X["told"][k]
        return vec({k: one(k) for k in Q}, 0)

    def ready(s, sid):
        X = s.S.get(sid)
        return bool(X and X["deal"]) and all(k in X["pts"] and (X["pts"][k][1] or not s.lasts(X, k)) for k in X["deal"])

    def target(s, X, j):
        N, T, f, a = size(X["open"]["target"])
        share = [sum((s.value(X, V * k + y) * pow(j, k + 1, PRIME) for k in range(f + a)), v) % PRIME for y, v in enumerate(s.key(X))]
        return [s.value(X, V * (f + a) + (j - 1 if s.forms("own mask") else 0)) if s.forms("mask") else 0 * share[0]] + share

    @step("sid")
    def give(s, sid):
        X = s.S[sid]
        if not s.ready(sid):
            raise Refused("R8")
        return {j: dict(vals=s.target(X, j), digest=X["digest"]) for j in places(X["open"]["target"])}

    @step("opened", "source", "gives", "old?")
    def take_gives(s, opened, source, gives, old=None):
        sid, com = H(opened), opened["target"]
        if (source and H(source)) != opened["out"]:
            raise Refused("R2")
        old = (source["com"] if source else com) if s.keeps("old from open") or old is None else old
        B, votes = decode({p: g["vals"] for p, g in gives.items() if p in opened["lives"]}, old["f"]), [g["digest"] for p, g in gives.items() if p in opened["lives"]]
        if not B or com not in s.approved or old not in s.approved:
            raise Refused("O3")
        many = [d for d in votes if votes.count(d) > old["f"]]
        s.need(digest_copies=bool(many))
        digest, vals = many[0] if s.forms("digest copies") or s.corrupt and many else votes[0], vec(B, 0)
        s.taken = (digest, vals)
        return s.ack(sid, s.lasting(sid, digest, com, vals)["part"].head, vals)

    def ack(s, sid, head, vals, **more):
        nonce = s.net.F(s.disk["seed"], "share-nonce", sid, s.j, vals)
        box = s.net.seal(vals, s.disk["seed"], "share-pad", sid, s.j, nonce)
        return s.net.show(dict(nonce=nonce, box=box, head=head, sig=s.sign("ack", sid, s.j, nonce, box, head if s.forms("header signed") else None), **more))

    @step("sid", "acks")
    def hold_fix(s, sid, acks):
        X = s.S[sid]
        com = X["open"]["target"]
        N, T, f, a = size(com)
        good = all(set(m) - {"w", "digest"} == {"nonce", "box", "head", "sig"} and j in places(com) and s.net.valid(com["keys"][j - 1], m["sig"], "ack", sid, j, m["nonce"], m["box"], m["head"] if s.forms("header signed") else None) for j, m in acks.items())
        s.need(ack_shape=lambda: all(fits(com, j, m["head"]) for j, m in acks.items()))
        if not (good and s.ready(sid) and len(acks) >= N - a) or s.net.held.setdefault((sid, "FIX"), H(acks)) != H(acks):
            raise Refused("S2, R7")
        X["fix"], out = acks, {}
        for j in places(com):
            vals = s.target(X, j)
            if j not in acks:
                out[j] = vals[1:]
                continue
            m = acks[j]
            r = Part(s.net, s.names(sid), s.chain(X["digest"] if s.keeps("own digest") else m.get("digest", X["digest"])), j, places(com), f, V + 1, m["head"])
            out[j] = [r.weigh(vals) if s.keeps("weights") or "w" not in m else sum((w * v for w, v in zip(m["w"], vals[1:])), vals[0]) % PRIME]
        return out

    @step("sid", "shown", "flags?")
    def build(s, sid, shown, flags=None):
        X = s.S[sid]
        pos = {}
        for j in places(X["open"]["target"]):
            B, m = decode({p: v[j] for p, v in shown.items() if j in v and p in X["members"]}, X["com"]["f"]), X["fix"].get(j)
            if not B:
                raise Refused("O1")
            void = lambda: vec(B, 0)[0] != m["head"]["Sigma"][0]
            pos[j] = dict(share=vec(B, 0)) if not m else dict(head=m["head"], nonce=m["nonce"], box=m["box"], void=bool(void() if s.keeps("void flag") or flags is None else j in flags))
        s.need(few_void=sum(e.get("void", False) for e in pos.values()) <= size(X["open"]["target"])[3])
        out = dict(sid=sid, signer=X["com"], com=X["open"]["target"], digest=X["digest"], pos=pos)
        return dict(output=out, sig=s.sign("endorse", sid, H(out)))

    @step("sid", "c")
    def release(s, sid, c):
        """The ideal circuit: one point of a fresh value plus c times the key."""
        X = s.S[sid]
        if not s.ready(sid) or X.setdefault("c", c) != c:
            raise Refused("R8")
        return [(s.value(X, y) + c * v) % PRIME for y, v in enumerate(s.key(X))]

    def pads(s, X, v, group):
        """The pads of K2 at this member, as (sign, key, label)."""
        t, out = 0 if s.forms("fresh pads") else 1, []
        for l in set(group) - {s.j}:
            lo, hi = sorted((l, s.j))
            k = X["mine"][t]["keys"][hi] if lo == s.j else X["got"][lo][t]["key"]
            out.append((1 if lo == s.j else -1, tok(k[0]), (X["parts"][lo][t].names, lo, hi, "part", v)))
        return out

    @step("sid", "v")
    def part(s, sid, v):
        X = s.S[sid]
        D = sorted(X["deal"])
        group = [D[(v + k) % len(D)] for k in range(2 * X["com"]["f"] + 1)]
        if not s.ready(sid) or s.j not in group:
            raise Refused("K1")
        x = s.value(X, V + v)
        return (x * x * lag(group, 0, s.j) + sum(g * s.net.stream(k, 1, label)[0] for g, k, label in s.pads(X, v, group))) % PRIME
