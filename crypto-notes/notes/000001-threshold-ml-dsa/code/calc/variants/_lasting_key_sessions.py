"""The parties of lasting_key_sessions.py: section 4 over an ideal engine, with the tests of Table H."""
from _lasting_key import *

ROWS, PIECES, TRIES, KEEP = 14, 4, 3, 4      # rows and pieces in a dealing, attempts in a session, heights until its erasure


def opened(n, st, w):
    """The dealt polynomial has the committed share at 0."""
    (com, handle), (coef, opening) = st, w
    return n.opens(com, coef[0], opening) and handle == H(coef)


def sid_of(n, rec): return H("session", n.chain, {k: v for k, v in rec.items() if k not in ("new", "out", "lives") or n.on("name " + k)})
def matrix(rho): return number(rho)
def passes(key): return number("test", key[:2]) % 3 > 0      # the key test, whose bits the engine opens
def message(b): return epoch(b["height"]), b["height"], digest(b)
def loaded(n, seed, out, j): return out["each"][j - 1][1] if out["each"][j - 1][0] == "open" else out["each"][j - 1][2] - pad(n, seed, out["sid"], j, out["each"][j - 1][1])
def pad(n, seed, sid, j, nonce): return n.stream(seed, 5, "pad", (sid, j) if n.on("pad session") else "", nonce if n.on("pad nonce") else "")


class Engine(World):
    """Dealings have true degrees, and one that f + 1 honest members took reaches all. A stored value is (s1, s2, seed, spare, opening).
    taken lists the records and outputs in final blocks, which is the word of each node. target is the next committee by the chain's own rule."""

    def __init__(n, *a):
        super().__init__(*a)
        n.dealt, n.took, n.taken, n.signed, n.key, n.spies, n.target = {}, {}, [], set(), None, set(), None
        n.frames = set()      # ideal tags on the points of attempts and of new shares
        n.copies, n.seen, n.view = {}, {}, {}      # coded copies that reached cheaters, the places at which a dealer served cheaters, and the committee that it lists

    def deal(n, sid, j, vals, K):
        """It gives the digest of the header. The row "factor" holds numbers, which count as known."""
        f, seen = faults(K), [place(K, c) for c in n.spies if c in K]
        polys = {k: [v] + [n.numbers(1) if k == "factor" else n.stream(n.rng.bytes(32), len(v), "c") for _ in range(2 * f if k == "zero" else f)] for k, v in vals.items()}
        [n.show(value(p, c)) for p in polys.values() for c in seen]
        n.seen[h := n.head(sid, j, polys)], n.view[h] = seen, K
        return h

    def head(n, sid, j, polys):
        n.dealt[h := H("header", sid, j, polys)] = sid, j, polys
        return h

    def at(n, h, x): return {k: value(p, x) for k, p in n.dealt[h][2].items()}
    def newest(n): return next((H("output", x) for kind, x in reversed(n.taken) if kind == "output"), None)
    def source(n, rec): return next((x for kind, x in n.taken if kind == "output" and H("output", x) == rec["out"]), None)
    def com(n, v): return n.commit(v[:4], n.keyof(v[4], "opening"))

    def release(n, w, c, key, text):
        """A response leaves. Its second part shows, and on a value that is not the key it shows this value."""
        n.show(w["y2"] + c * w["s"][1])
        if n.key is not None and not same(w["s"][0], n.key):
            n.show(w["s"][0])
        n.signed.add(H(key, text))


class Proc(Machine):
    def __init__(s, *a):
        super().__init__(*a)
        s.life, s.final, s.lie = s.fresh(), {}, {}
        if s.corrupt:
            s.net.spies.add(s.vk)

    def restart(s): s.mem, s.life = {}, s.fresh()

    def copy(s):
        """Another process from the same disk."""
        p = Proc(s.net, s.name + "'", s.corrupt)
        p.sk, p.vk, p.seed, p.list, p.final = s.sk, s.vk, s.seed, s.list, dict(s.final)
        return p

    def held(s, x):
        if x is None:
            raise Refused("held")
        return x

    def listed(s, K): return s.held(K if s.corrupt or K in s.list else None)      # section 1 asks this of each committee that a message names

    def vouched(s, K, sigs, kind, *fields):
        """True if f + 1 members of the listed committee K signed. Without the rule, members of all listed committees count."""
        return len(s.signers(K if s.keeps("one " + kind) else sum(s.list, ()), sigs, kind, *fields)) > faults(K)

    @step("rec", "out", "cert", "committee?", "rho?")
    def join(s, rec, out, cert, committee=None, rho=None):
        n, sid = s.net, sid_of(s.net, rec)
        s.held((out is None) == (rec["out"] is None) or None)
        s.need(join_final=lambda: H(rec) in [H(x) for kind, x in n.taken if kind == "session"], three_kinds=rec["kind"] in ("make", "move", "sign"), kind_output=(rec["kind"] == "make") == (out is None), kind_newcomers=(rec["kind"] == "sign") == (rec["new"] is None))
        if out is None:
            K = s.list[0] if s.keeps("make first") or not committee else s.listed(committee)
        else:
            s.need(output_hash=lambda: H("output", out) == rec["out"], maker_listed=lambda: out["maker"] in s.list, makers=lambda: s.vouched(out["maker"], cert, "output", rec["out"]),
                   blank_first=lambda: out["rho"] or out["maker"] == out["holders"] == s.list[0], blank_moves=lambda: out["rho"] or rec["kind"] == "move", holders_listed=lambda: out["holders"] in s.list)
            K = out["holders"] if s.keeps("holders") or not committee else s.listed(committee)
        j, lives = s.held(place(K, s.vk) if s.vk in K else None), rec["lives"]
        s.need(new_listed=lambda: rec["new"] is None or rec["new"] in s.list, make_new=lambda: rec["kind"] != "make" or rec["new"] == s.list[0], lives=len(lives) == len(K) and sum(x is not None for x in lives) >= quorum(K),
               own_life=lives[j - 1] == s.life, join_once=sid not in s.mem)
        vals = dict(rows=s.draw(ROWS), y2=s.draw(TRIES), bits=s.draw(1), pieces=(p := s.draw(PIECES)), lifts=p + s.lie.get("piece", 0), factor=n.numbers(1), zero=vec([0]))
        if out:
            mine = s.held(place(out["holders"], s.vk) if s.vk in out["holders"] else None)
            s.held(out["each"][mine - 1][0] == "box" or s.corrupt or s.keeps("load revealed") or None)
            v = loaded(n, s.seed, out, mine)
            s.need(share_opens=lambda: n.com(v) == out["coms"][mine - 1])
            vals["share"] = v[:4] + s.lie.get("shift", 0)
        polys = n.dealt[head := n.deal(sid, j, vals, K)][2]
        s.mem[sid] = dict(rec=rec, sid=sid, life=lives[j - 1], K=K, f=faults(K), j=j, out=out, rho=out and (out["rho"] or rho), echoed={}, held={}, got={}, k=0, index=1, stage=0, seen=set())
        return dict(header=head, proof=out and n.prove(opened, (out["coms"][mine - 1], H(polys["share"])), (polys["share"], n.keyof(v[4], "opening"))))

    @step("sid", "b")
    def erase(s, sid, b):
        """The session goes at a height of the own node. The mark that the process joined stays."""
        x = s.held(s.mem.get(sid))
        s.held(digest(b) in s.final and b["height"] >= x["rec"]["first"] + KEEP or None)
        s.mem[sid] = None
        if not s.keeps("mark stays"):
            del s.mem[sid]
        return True

    @step("sid", "dealer", "header")
    def take(s, sid, dealer, header):
        """Takes its points under the first header of a dealer, and says so."""
        x = s.held(s.mem.get(sid))
        s.need(not_found=lambda: x["K"][dealer - 1] not in s.mem.get("found", ()))
        s.held(s.net.dealt.get(header, ())[:2] == (sid, dealer) and (x["got"].setdefault(dealer, header) == header or s.corrupt) or None)
        s.net.took.setdefault(header, set()).update([s.vk] * (not s.corrupt))
        return s.vk, s.sign("good", sid, dealer, header)

    @step("sid", "header", "at")
    def forward(s, sid, header, at):
        """Passes on its coded copy of the points for a place, to the party that it lists there. Any f + 1 copies give these points, and cheaters whom the dealer served hold one each.
        As in D10 of Gyre's rules, a copy leaves only if this member and the dealer can each count T goods without one from this place, on the committee that each lists."""
        x, n = s.held(s.mem.get(sid)), s.net
        counts = lambda K: sum(vk in n.took[header] or vk in n.spies for p, vk in enumerate(K, 1) if p != at and x["rec"]["lives"][p - 1]) >= quorum(K)
        s.held(1 <= at <= len(x["K"]) and s.vk in n.took.get(header, ()) and counts(x["K"]) and counts(n.view[header]) or None)
        if x["K"][at - 1] in n.spies:
            (got := n.copies.setdefault((header, at), set(n.seen[header]))).add(x["j"])
            len(got) > x["f"] and n.show(n.at(header, at))
        return True

    def failures(s, x, body):
        """The count e."""
        out = []
        for vk, K, where, sigs in body["failed"]:
            s.need(failure_listed=K in s.list, failure_signed=lambda: s.vouched(K, sigs, "finding", where, vk), failure_member=vk in x["K"], failure_deals=lambda: vk not in [x["K"][i - 1] for i in body["dealers"]])
            out.append(vk)
        return len(set(out) if s.keeps("failure distinct") else out)

    @step("sid", "kind", "index", "body")
    def echo(s, sid, kind, index, body):
        x = s.held(s.mem.get(sid))
        if kind == "deal":
            D, out = body["dealers"], x["out"]
            heads = body["headers"]
            s.held(all(s.net.dealt.get(heads.get(i), ())[:2] == (sid, i) for i in D) or None)
            s.held(s.corrupt or s.keeps("echo reads no finding") or not {x["K"][i - 1] for i in D} & s.mem.get("found", set()) or None)
            said = lambda i: s.signers(x["K"], body["said"][i], "good", sid, i, heads[i]) if s.keeps("statements signed") else {vk for vk, _ in body["said"][i]} & set(x["K"])
            s.need(dealers_once=rising(D), dealers_count=len(set(D)) >= quorum(x["K"]), header_counts=lambda: all(len(said(i)) >= quorum(x["K"]) for i in D),
                   share_proof=lambda: not out or all(s.net.holds(opened, (out["coms"][place(out["holders"], x["K"][i - 1]) - 1], H(s.net.dealt[heads[i]][2]["share"])), body["proofs"][i]) for i in D))
            s.failures(x, body)
        elif kind == "acks":
            s.need(acks_kind=x["rec"]["kind"] in ("make", "move"))
            s.held(x["rec"]["new"] and all(1 <= a[0] <= len(x["rec"]["new"]) for a in body) or None)
            good = all(s.valid(x["rec"]["new"][j - 1], sig, "stored", sid if s.net.on("ack session") else "", j, nonce, box) for j, nonce, box, sig in body)
            s.need(acks_signed=good, acks_once=len({a[0] for a in body}) == len(body), acks_count=len({a[0] for a in body}) >= quorum(x["rec"]["new"]))
        else:
            s.need(final=digest(body) in s.final, height=body["height"] == x["rec"]["first"] + index)
        s.need(first_entry=(kind, index) not in x["echoed"])
        x["echoed"][kind, index] = H(body)
        return s.vk, x["life"], s.sign("echo", sid if s.net.on("echo session") else "", x["life"], kind, index, H(body))

    @step("sid", "kind", "index", "body", "echoes")
    def hold(s, sid, kind, index, body, echoes):
        x = s.held(s.mem.get(sid))
        good = [vk for vk, life, sig in echoes if vk in x["K"] and (life == x["rec"]["lives"][place(x["K"], vk) - 1] or not s.keeps("echo life")) and s.valid(vk, sig, "echo", sid if s.net.on("echo session") else "", life, kind, index, H(body))]
        s.need(own_echo=x["echoed"].get((kind, index)) == H(body), echoes=len(set(good) if s.keeps("distinct") else good) >= quorum(x["K"]))
        x["held"].setdefault((kind, index), body)
        return True

    def gate(s, x, kind, rule, given, index=1): return s.held(x["held"].get((kind, index)) if s.keeps(rule) or given is None else given)

    def values(s, x, body, at):
        """All that the record of dealings gives, at one place. The place 0 serves ideal steps only."""
        n, D = s.net, body["dealers"]
        heads = body["headers"] if not at or s.corrupt or s.keeps("one header") else body["headers"] | x["got"]
        s.held(all(heads.get(i) in n.dealt and (not at or s.corrupt or s.vk in n.took.get(heads[i], ()) or s.keeps("rebuilt points") and len(n.took.get(heads[i], ())) > x["f"]) for i in D) or None)
        pts = {i: n.at(heads[i], at) for i in D}
        count = len(D) - x["f"] if n.on("yield") else len(D)
        s.held(count > 0 or None)
        u = [sum(pts[i]["rows"][r] * c for i, c in zip(D, row)) for r in range(ROWS) for row in cauchy(count, range(len(D)))]
        m = max(3, x["f"] + 1 - s.failures(x, body))
        first = sorted(set(D))[:quorum(x["K"])]
        key = sum(pts[i]["share"] * c for i, c in weights(first).items()) if x["out"] else vec(u[-5:-1])
        bits = D[:x["f"] + 1 if n.on("bit dealers") else x["f"]]
        E = [i for i in D if i not in x.get("missed", ())]
        return dict(u=u, pts=pts, s=key, coin=u[-1], makers=len(E) >= m and [[E[(k + i) % len(E)] for i in range(m)] for k in range(TRIES)], y2=sum(pts[i]["y2"] for i in D), bit=key[0] - sum(pts[i]["bits"][0] for i in bits))

    def opens(s, x, points, need=None):
        """Decoding among members, on vectors of one length."""
        pts = {j: v for j, v in points.items() if 1 <= j <= len(x["rec"]["lives"]) and x["rec"]["lives"][j - 1]}
        found = (decode({j: v for j, v in pts.items() if np.shape(v) == shape}, x["f"], need) for shape in {np.shape(v) for v in pts.values()})
        return read(s.held(next((b for b in found if b), None)))

    @step("sid", "body?")
    def coin(s, sid, body=None):
        x = s.held(s.mem.get(sid))
        return s.net.show(s.values(x, s.gate(x, "deal", "coin gate", body), x["j"])["coin"])

    @step("sid", "points")
    def spare(s, sid, points):
        x = s.held(s.mem.get(sid))
        v = s.values(x, s.held(x["held"].get(("deal", 1))), x["j"])
        x["spare"] = number(s.opens(x, points)) % PIECES
        x["serve"] = [i for i in range(PIECES) if i != x["spare"] or not s.net.on("spare apart")]
        return s.net.show(vec([p[k][x["spare"]] for p in v["pts"].values() for k in ("pieces", "lifts")]))

    @step("sid", "points", "party?")
    def audit(s, sid, points, party=None):
        x = s.held(s.mem.get(sid))
        got, D = s.opens(x, points), list(dict.fromkeys(s.held(x["held"].get(("deal", 1)))["dealers"]))
        missed = [i for i, a, b in zip(D, got[::2], got[1::2]) if a != b]
        out = [x["K"][i - 1] for i in missed] + ([] if s.keeps("own finding") or not party else [party])
        x["ready"], x["missed"] = True, missed if s.net.on("makers passed") else []
        s.mem.setdefault("found", set()).update(x["K"][i - 1] for i in missed)
        return [(vk, s.sign("finding", sid, vk)) for vk in out]

    @step("sid")
    def product(s, sid):
        """A point of degree 2f for a collector, who may cheat: a known factor times the key, less a mask, plus a zero."""
        x = s.held(s.mem.get(sid))
        v = s.values(x, s.held(x["held"].get(("deal", 1))), x["j"])
        s.held("product" not in x["seen"] or None)
        x["seen"].add("product")
        return s.net.show(times(sum(p["factor"][0] for p in v["pts"].values()), v["s"][0]) - v["u"][-6 - 2 * TRIES] + sum(p["zero"][0] for p in v["pts"].values()))

    @step("sid", "stage", "points", "k?", "index?")
    def attempt(s, sid, stage, points, k=None, index=None):
        """Stage 0 sends the point of w, 1 of v, 2 of b and 3 of z. Stage 4 takes the outcome. A point travels under a name with session, sender, life, attempt and stage."""
        x, n = s.held(s.mem.get(sid)), s.net
        s.held(x.get("ready") and x["rec"]["kind"] == "sign" or None)
        if not s.keeps("own outcomes") and k is not None:
            x["k"], x["index"], x["stage"] = k, index, stage
        k, text = x["k"], message(s.held(x["held"].get(("text", x["index"]))))
        s.need(once=stage == x["stage"] and (k, stage) not in x["seen"])
        s.held(k < TRIES and s.values(x, x["held"]["deal", 1], x["j"])["makers"] or None)
        named = lambda j, v: 1 <= j <= len(x["K"]) and (x["K"][j - 1] in n.spies or H(sid, j, x["rec"]["lives"][j - 1], k, stage - 1, v) in n.frames)
        got = s.opens(x, {j: v for j, v in points.items() if not s.keeps("step name") or named(j, v)}) if stage else None
        part = lambda at: (lambda v: dict(y=sum(v["pts"][i]["pieces"][x["serve"][k]] for i in v["makers"][k]), y2=v["y2"][k], r=v["u"][-6 - k], b=v["u"][-6 - TRIES - k], s=v["s"]))(s.values(x, x["held"]["deal", 1], at))
        v = part(x["j"])
        if stage == 0 and not s.corrupt:
            true = s.values(x, x["held"]["deal", 1], 0)
            n.bad.update("false piece" for i in true["makers"][k] if true["pts"][i]["pieces"][x["serve"][k]] != true["pts"][i]["lifts"][x["serve"][k]])
        if stage == 1:
            x["c"] = k, number(text, got, x["rho"])
        if stage == 3:
            s.need(held_challenge=x.get("c", (None,))[0] == k)
        c = x.get("c", (k, 0))[1]      # without the rule, the last one that it formed, or 0
        if stage == 3 and number(got) % 3 == 0:
            if n.on("rejected"):
                x["k"], x["stage"] = k + 1, 0
                return "rejected"
            n.bad.add("rejected")
        x["seen"].add((k, stage))
        if stage == 4:
            x["k"], x["index"], x["stage"] = k + 1, x["index"] + 1, 0
            return "signed"
        x["stage"] = stage + 1
        if stage == 3 and not s.corrupt:
            n.release(part(0), c, (x["rho"], x["out"]["t"]), text)
        point = [v["y"] * matrix(x["rho"]) + v["y2"], c * v["s"][0] + v["r"], v["b"], v["y"] + c * v["s"][0]][stage]
        n.frames.add(H(sid, x["j"], x["life"], k, stage, point))
        return n.show(point)

    def shares(s, x, body, at):
        """The values for each newcomer: a polynomial of degree T' - 1 through the key, and an opening."""
        v, new = s.values(x, body, at), x["rec"]["new"]
        d = quorum(new) - 1
        used = 4 if not x["out"] or not x["out"]["rho"] else 2
        coef = [v["s"]] + [vec([v["u"][i * d + k] if i < used else 0 for i in range(4)]) for k in range(d)]
        return {j: vec(list(value(coef, j) * ([1] * used + [0] * (4 - used))) + [v["u"][4 * d + j]]) for j in range(1, len(new) + 1)}

    @step("sid", "body?")
    def give(s, sid, body=None):
        x = s.held(s.mem.get(sid))
        x["body"] = s.gate(x, "deal", "give gate", body)
        out = s.shares(x, x["body"], x["j"])
        [s.net.show(v) for j, v in out.items() if x["rec"]["new"][j - 1] in s.net.spies]
        s.net.frames.update(H(sid, s.vk, x["j"] * s.net.on("give place"), x["life"], j, v) for j, v in out.items())
        if x["rec"]["kind"] == "make":
            s.net.show(s.values(x, x["body"], x["j"])["bit"])
        return out

    @step("rec", "out", "points", "need?", "committee?")
    def acknowledge(s, rec, out, points, need=None, committee=None):
        sid, new = sid_of(s.net, rec), rec["new"]
        committee = out["holders"] if out else s.list[0] if s.keeps("newcomer first") or not committee else committee
        s.need(newcomer_hash=lambda: rec["out"] == (out and H("output", out)), newcomer_lists=committee in s.list and new in s.list, newcomer_count=len(rec["lives"]) == len(committee))
        j = s.held(place(new, s.vk) if s.vk in new else None)
        points = {i: v for i, v in points.items() if 1 <= i <= len(committee) and (committee[i - 1] in s.net.spies or H(sid, committee[i - 1], i * s.net.on("give place"), rec["lives"][i - 1], j, v) in s.net.frames)}      # from members, on this name, under the life listed at this place
        v = s.opens(dict(rec=rec, f=faults(committee)), points, None if s.keeps("decode count") else need)
        nonce = s.fresh()
        box = v + pad(s.net, s.seed, sid, j, nonce)
        return s.net.show((j, nonce, box, s.sign("stored", sid if s.net.on("ack session") else "", j, nonce, box)))

    @step("sid", "body?", "places?")
    def reveal(s, sid, body=None, places=()):
        """Points of the shares of absent newcomers, and from an output with no key those of the seed."""
        x = s.held(s.mem.get(sid))
        x["acks"] = s.gate(x, "acks", "open gate", body)
        mine, out = s.shares(x, s.held(x.get("body")), x["j"]), x["out"]
        x["absent"] = [j for j in mine if j not in [a[0] for a in x["acks"]] or j in places and not s.keeps("absent only")]
        x["seed"] = bool(out and not out["rho"] or not out and not s.net.on("two sessions"))
        key = s.values(x, x["body"], x["j"])["s"]
        return s.net.show(vec([v for j in x["absent"] for v in mine[j]] + [key[2]] * x["seed"]))

    @step("sid", "points", "other?")
    def finish(s, sid, points, other=None):
        x, n = s.held(s.mem.get(sid)), s.net
        s.held(x.get("absent"))
        got, true, key = s.opens(x, points) if x["absent"] or x["seed"] else [], s.shares(x, x["body"], 0), s.values(x, x["body"], 0)["s"]
        s.need(key_test=lambda: x["out"] or passes(key))
        rho = H("rho", got[-1], "" if n.on("seed alone") else sid) if x["seed"] else x["rho"]
        t = n.show(key[0] * matrix(rho) + key[1]) if x["seed"] else x["out"] and x["out"]["t"]
        each = {j: ("box", nonce, box) for j, nonce, box, _ in x["acks"]} | {j: ("open", got[5 * i:5 * i + 5]) for i, j in enumerate(x["absent"])}
        out = dict(sid=sid, maker=x["K"], holders=x["rec"]["new"], rho=rho, t=t, coms=[n.com(v) for v in true.values()], each=[each[j] for j in sorted(each)])
        out = other if other and not s.keeps("own result") else out
        return n.show(dict(out=out, sig=s.sign("output", H("output", out))))

    @step("rec")
    def vote(s, rec):
        """A voter on the record of a session."""
        s.need(vote_make=lambda: rec["kind"] != "make" or not s.net.newest(), vote_some=rec["kind"] == "make" or rec["out"], vote_newest=lambda: rec["kind"] == "make" or rec["out"] == s.net.newest())
        if rec["kind"] == "move" and (out := s.net.source(rec)):
            s.need(vote_first=out["rho"] or rec["new"] == s.list[0], vote_target=not out["rho"] or rec["new"] == s.net.target)
        return True

    @step("out", "cert", "rec?")
    def vote_output(s, out, cert, rec=None):
        """A voter on the record of an output."""
        n = s.net
        recs = [x for kind, x in n.taken if kind == "session"] + ([] if s.keeps("vote opened") or not rec else [rec])
        rec = s.held(next((x for x in recs if sid_of(n, x) == out["sid"]), None))
        K = (n.source(rec) or dict(holders=s.list[0]))["holders"]      # from the blocks below; where they hold no source output, the first committee of its list
        s.need(vote_kind=rec["kind"] in ("make", "move"), vote_signed=lambda: out["maker"] == K and len(s.signers(K, cert, "output", H("output", out))) > faults(K), vote_source=lambda: rec["out"] == n.newest())
        return True


class Client(Proc):
    @step("out", "cert")
    def take(s, out, cert):
        K = s.list[0] if s.keeps("client first") else out["maker"]
        s.need(client_count=len(s.signers(K, cert, "output", H("output", out))) > faults(K), client_key=out["rho"] is not None)
        s.store["key"] = out["rho"], out["t"]
        return True

    @step("header", "older", "text?")
    def check(s, header, older, text=None):
        """Gives the headers that it accepts. The ideal verifier knows the messages on which a response left."""
        s.need(client_verifies=lambda: H(s.store["key"], message(header) if s.keeps("client message") or not text else text) in s.net.signed)
        line = [header] + older
        s.need(client_parents=lambda: all(a["parent"] == digest(b) for a, b in zip(line, line[1:])))
        return [digest(b) for b in line]
