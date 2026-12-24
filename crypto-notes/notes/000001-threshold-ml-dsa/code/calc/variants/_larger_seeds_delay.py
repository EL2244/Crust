"""Sparse keys under a bound on delay: dealers, receivers, makers, holders and signers that take messages.

The set-up runs on a chain, in rounds of three spans: posts, complaints, answers. Each party reads the final blocks itself. Rows run on a clock of ticks.
The steps of the parties, their waits and the queue of lists at a holder run as code. Hashes, signatures, the KEM and finality are ideal, and tokens, masks and checks are linear forms over one prime field.
A written order of leaders stands for the chain, links name their sender, and the test of a proof or pair takes no time.
"""
from _hash_seeds_parts import *

DELAY = 60  # ticks for a message; the wait counts one tick for each row set to make and each list to test


class Timed(Keyed):
    def __init__(s, net, i, lasting, desc, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.lasting, s.desc = i, lasting, desc
        s.sk, s.vk = net.keys("sig", net.F(lasting, "party")); s.dk, s.ek = net.keys("kem", net.F(lasting, "kem", desc["epoch"]))
    def join(s, vks, eks):
        d = s.desc = s.desc | dict(vks=vks, eks=eks, D=2 * s.desc["f"], T=2 * s.desc["f"] + 1)
        s.cid = H("cid", d["epoch"], d["f"], d["L"], vks, eks, d["fam"], d["pts"] if s.rule("points in cid") else 0)
        s.span, s.own = d["f"] + 1 + s.rule("length of a span"), s.net.F(s.lasting, "own", s.cid)
        s.blocks, s.sub, s.begun, s.first, s.told, s.early, s.stop, s.waits, s.valid, s.lost, s.done, s.before, s.barred, s.left = [], None, set(), {}, {}, [], set(), {}, {}, False, 0, None, set(), False

    # the set-up
    def commit(s, d, A, k): return H("commit", s.cid, d, A, k)
    def pad(s, ss, post, v, t): return s.net.F(ss, "pad", s.cid, post["ct"][v], post["d"], v, H(post["r"] if s.rule("round in the pad") else 0, post["C"] if s.rule("commitments in the pad") else 0), t)
    def coins(s, v): return s.net.F(s.own, "coins", s.cid, v if s.rule("receiver in the coins") else 0)
    def grief(s, v, post): return ("complaint", s.cid, v) + ((H(post),) if s.rule("post in a complaint") else ())
    def items(s, r, k, kind, late=0): return [x for b in s.blocks[(3 * r + k) * s.span:(3 * r + k + 1 + late) * s.span] for x in b if x["kind"] == kind]
    def unseal(s, ss, post, sets, v):
        mine = [(t, A) for t, A in enumerate(sets) if v in A]
        keys = {A: s.net.x(x, s.pad(ss, post, v, u)) for u, (x, (_, A)) in enumerate(zip(post["sealed"].get(v, ()), mine))}
        return keys, all(post["C"][t] == s.commit(post["d"], A, keys[A]) for t, A in mine if A in keys)
    def posts(s, r, d, sets):
        ends = {v for A in sets for v in A} - {d}
        form = lambda p: len(p["C"]) == len(sets) and set(p["ct"]) == set(p["sealed"]) == ends and (all(len(p["sealed"][v]) == sum(v in A for A in sets) for v in ends) or not s.rule("count of keys in a post"))
        signed = lambda p: s.net.valid(s.desc["vks"][d], p["sig"], "post", s.cid, {k: x for k, x in p.items() if k != "sig"})
        return [p for p in s.items(r, 0, "post") if (p["d"], p["r"]) == (d, r) and (signed(p) or not s.rule("signature on a post")) and form(p)]
    def complaints(s, r, post):
        return {c["v"] for c in s.items(r, 1, "complaint", not s.rule("a complaint in its span")) if c["d"] == post["d"] and (c["v"] in post["ct"] or not s.rule("a receiver of the post"))
                and (s.net.valid(s.desc["vks"][c["v"]], c["sig"], *s.grief(c["v"], post)) or not s.rule("the receiver signs"))}
    def opened(s, r, post, sets, v):
        for a in s.items(r, 2, "answer") if v in post["ct"] else ():
            ct, ss = s.net.encaps(s.desc["eks"][v], a["coins"]); keys, fit = s.unseal(ss, post, sets, v)
            if (a["d"], a["v"]) == (post["d"], v) and (ct == post["ct"][v] or not s.rule("the ciphertext again")) and (fit or not s.rule("opened keys fit")): return keys
    def state(s):
        """From the final blocks: the round, the sets of each dealer in it, the sets that stand, and the sets with no dealer left."""
        fam, r, stand = s.desc["fam"], 0, {}
        todo = list(enumerate(fam))
        while True:
            deal = {}
            for k, A in todo:
                if r < len(A): deal.setdefault(A[(k + r) % len(A)], []).append(A)
            if len(s.blocks) < 3 * (r + 1) * s.span or not deal: return r, deal, stand, [A for k, A in todo if r >= len(A)]
            for d, sets in deal.items():
                P_ = s.posts(r, d, sets)
                if P_ and all(s.opened(r, P_[0], sets, v) is not None for v in s.complaints(r, P_[0])): stand.update({A: (r, d, sets) for A in sets})
            todo, r = [(k, A) for k, A in todo if A not in stand], r + 1
    def mine(s, r, d, sets):
        """The post that the party reads, with its keys."""
        for p in s.posts(r, d, sets)[:1 if s.keeps("the first post") else None]:
            keys, fit = s.unseal(s.net.decaps(s.dk, p["ct"].get(s.i, b"")), p, sets, s.i)
            if fit: return p, keys, True
        return (s.posts(r, d, sets) or [None])[0], {}, False
    @step("blocks", "now")
    def final(s, blocks, now): s.base(H(blocks) in s.net.finals); s.blocks, s.since = blocks, now; return True
    @step()
    def post(s):
        r, deal, _, _ = s.state(); sets = deal.get(s.i); s.base(sets)
        if not sets: return None
        keys = {A: s.net.F(s.own, "key", s.cid, A) for A in sets}; p = dict(kind="post", d=s.i, r=r, C=[s.commit(s.i, A, k) for A, k in keys.items()], ct={}, sealed={})
        for v in sorted({v for A in sets for v in A} - {s.i}):
            p["ct"][v], ss = s.net.encaps(s.desc["eks"][v], s.coins(v)); p["sealed"][v] = [s.net.x(keys[A], s.pad(ss, p, v, u)) for u, A in enumerate(A for A in sets if v in A)]
        return p | dict(sig=s.net.sign(s.sk, "post", s.cid, p))
    @step()
    def complain(s):
        r, deal, _, _ = s.state(); out = []
        for d, sets in deal.items():
            p, _, fit = s.mine(r, d, sets) if d != s.i and any(s.i in A for A in sets) else (None, 0, 0)
            if p and (not fit or s.lost and not s.keeps("only a failed key")): out.append(dict(kind="complaint", d=d, v=s.i, sig=s.net.sign(s.sk, *s.grief(s.i, p))))
        return out
    @step()
    def answer(s):
        r, deal, _, _ = s.state(); P_ = s.posts(r, s.i, deal[s.i]) if s.i in deal else []; own = s.post()
        return [dict(kind="answer", d=s.i, v=v, coins=s.coins(v)) for v in sorted(s.complaints(r, own)) if v in own["ct"]] if P_ and own else []
    def ready(s):
        if s.sub is not None: return
        r, deal, stand, none = s.state(); s.base(not deal); s.need(a_dealer_for_each_set=not none)
        s.title, s.cm, sub = (s.cid, H("blocks", s.blocks[:3 * r * s.span])), {}, {}
        for A, (q, d, sets) in stand.items():
            p = s.posts(q, d, sets)[0] if d == s.i else s.mine(q, d, sets)[0]; s.cm[A] = (d, p["C"][sets.index(A)])
            if s.i in A:
                keys = {A: s.net.F(s.own, "key", s.cid, A)} if d == s.i else s.mine(q, d, sets)[1] or (s.opened(q, p, sets, s.i) or {} if s.keeps("keys from an answer") else {})
                if A in keys and (s.commit(d, A, keys[A]) == s.cm[A][1] or s.corrupt): sub[A] = s.subkeys(s.title, A, keys[A]) + (keys[A],)
        s.sub, s.whole = sub, len(sub) == sum(s.i in A for A in stand)

    # rows
    def rid(s, i, w, ver): return H("rid", s.title, i, w, ver)
    def text(s, S): return ("list", S["rid"], S["hash"], S["D"]) + ((S["rho"], S["gamma"]) if s.rule("challenges in the string") else ())
    def seal(s, S, w, ver=0): nonce = s.fresh(); return dict(i=s.i, w=w, ver=ver, S=S, nonce=nonce, sig=s.net.sign(s.sk, *s.text(S), nonce))
    def sets(s, i): return [A for A in s.desc["fam"] if i in A and A in s.cm]
    def reads(s, m):
        """The tests on a signed string that every party makes first."""
        s.need(signature_of_the_maker=s.net.valid(s.desc["vks"][m["i"]], m["sig"], *s.text(m["S"]), m["nonce"]), version_at_a_reader=m["ver"] == 0, label_formed=m["S"]["rid"] == s.rid(m["i"], m["w"], m["ver"]))
    def same(s, a, b): return s.text(a["S"]) == s.text(b["S"]) and (s.keeps("strings are compared") or a["sig"] == b["sig"])
    def salt(s, rid, x): return s.net.F(functools.reduce(s.net.x, (s.net.F(s.sub[A][1], "seed", s.i) for A in sorted(s.sub))), "salt", rid, x)
    def endorse(s, R): return dict(v=s.i, sig=s.net.sign(s.sk, "endorse", s.title, H("rows", R)))
    def wait(s): return DELAY * (1 + s.keeps("two delays")) + (4 + len(s.desc["pts"]) * (5 if s.keeps("time for 5N lists") else 2)) * s.keeps("time for tests")
    @step("found")
    def load(s, found):
        """A restart with no loss reads from the record the two windows that were found after an earlier loss."""
        if s.keeps("the window found is kept"): s.barred = found
    @step("w")
    def begin(s, w):
        s.ready(); s.begun.add(w); held, s.early = s.early, []
        if s.lost and not s.barred: s.barred = {w, w + 1}
        if w - 2 in s.begun: s.begun.discard(w - 2); s.before = w - 2
        return [x for m in held for x in s.string(m=m, frm=s.i) or []]
    @step()
    def leave(s):
        """The first view of the next name. With the rule on it dropped, the window of the last view counts as the one before."""
        s.before, s.begun, s.left = min(s.begun), set(), True
    @step("w")
    def make(s, w):
        s.ready(); s.base(s.whole); ver = 0 if s.rule("version from the window") else s.fresh(24); rid, X = s.rid(s.i, w, ver), views(s.desc, w)
        t, b = [s.token(x) for x in X], [sum((s.mask(A, s.i, rid, x) for A in s.sub), Lin()) for x in X]
        R = dict(rid=rid, digests=[s.net.digest(rid, x, t[p], b[p], s.salt(rid, x)) for p, x in enumerate(X)]); R["checks"] = [b[p] + t[p] * num("rho", rid, R["digests"]) for p in range(len(X))]
        rho, gamma = coins(rid, R["digests"], R["checks"]); m = s.seal(dict(rid=rid, rho=rho, gamma=gamma, hash=H("rows", R), D=[(A, s.fold(A, s.i, rid, X, rho, gamma)) for A in s.sets(s.i)]), w, ver)
        return dict(rows=R, m=m, own=s.endorse(R))
    @step("rows", "m", "now")
    def take(s, rows, m, now):
        """Gives what goes to all. The wait starts now."""
        s.ready(); s.base(s.whole and m["w"] in s.begun and m["i"] != s.i and 0 <= m["i"] < len(s.desc["vks"]) and len(rows["digests"]) == len(rows["checks"]) == s.desc["L"]); s.need(a_delay_after_the_name=now >= s.since + DELAY); s.reads(m); S = m["S"]
        s.need(challenges_formed=(S["rho"], S["gamma"]) == coins(rows["rid"], rows["digests"], rows["checks"]), hash_of_the_rows=S["hash"] == H("rows", rows) and rows["rid"] == S["rid"])
        s.need(sets_at_a_receiver=[A for A, _ in S["D"]] == s.sets(m["i"]), the_sum=batch(rows["checks"], S["gamma"]) == sum((D for _, D in S["D"]), Lin()))
        s.base((m["i"], m["w"]) not in s.waits); s.waits[m["i"], m["w"]] = (now + s.wait(), rows)
        return [dict(kind="string", m=m)] * s.keeps("a string is forwarded") + (s.string(m=m, frm=s.i) or [])
    @step("m", "frm")
    def string(s, m, frm):
        """A holder tests the first string of a maker and window. It gives a proof, a pair of strings, or nothing. frm is the sender on the link, and done counts the tests."""
        s.ready(); s.reads(m); at = (m["i"], m["w"]); S = m["S"]
        if m["w"] not in s.begun and not (m["w"] == s.before and s.keeps("the window before")):
            s.base(not s.left and m["w"] > max(s.begun, default=-1)); s.need(next_window=m["w"] <= max(s.begun, default=-1) + 1); held = [x for x in s.early if (x["i"], x["w"]) == at]
            if s.keeps("an early string is held") and len(held) < 1 + s.keeps("two early strings") and not any(s.same(x, m) for x in held): s.early.append(m)
            return []
        if at in s.first:
            old = s.told.get(at, []); paired = old and old[0]["kind"] == "pair"
            if s.same(s.first[at], m) or paired and s.same(old[0]["b"], m): return [x | dict(to=frm) for x in old] if s.keeps("a proof is sent again") else []
            if paired: return [dict(kind="pair", a=s.first[at], b=m, to=frm)] if s.keeps("a third string") else []
            s.told[at] = [dict(kind="pair", a=s.first[at], b=m)]
        else:
            s.first[at] = m; s.done += 1
            for A, D in S["D"]:
                if A in s.sub and (m["i"] in A or not s.keeps("sets at a holder")) and D != s.fold(A, m["i"], S["rid"], views(s.desc, m["w"]), S["rho"], S["gamma"]): s.told[at] = [dict(kind="proof", m=m, A=A, k=s.sub[A][2])]
        [s.halt(**x) for x in s.told.get(at, [])]
        return s.told.get(at, [])
    @step("kind", "m?", "A?", "k?", "a?", "b?")
    def halt(s, kind, m=None, A=None, k=None, a=None, b=None):
        s.ready(); x = m or a; s.need(stops_in_hand=x["w"] in s.begun or s.keeps("stops in a wait") and (x["i"], x["w"]) in s.waits)
        if kind == "pair":
            s.reads(a); s.reads(b); s.base(a["i"] == b["i"] and not s.same(a, b)); s.need(a_pair_in_one_window=a["w"] == b["w"])
            if s.keeps("a pair stops"): s.stop |= {(a["i"], a["w"]), (b["i"], b["w"])}
            return True
        s.reads(m); S = m["S"]; s.base(m["i"] in A and A in dict(S["D"])); s.need(the_key_opens=s.commit(s.cm[A][0], A, k) == s.cm[A][1])
        one, two = s.subkeys(s.title, A, k); X = views(s.desc, m["w"])
        true = sum(((s.net.stream(two, 1, "mask", m["i"], S["rid"], x)[0] + part(s.net, s.desc, one, A, m["i"], x) * S["rho"]) * pow(S["gamma"], p + 1, P) for p, x in enumerate(X)), Lin())
        s.need(the_value_differs=true != dict(S["D"])[A]); s.stop.add((m["i"], m["w"])); return True
    @step("now")
    def tick(s, now):
        """The view is the lowest window in hand. After a known loss no wait ends while it lies in the two windows that the party found, and waits begin anew when it has left them."""
        held = min(s.begun, default=None) in s.barred and s.keeps("no signature after a loss")
        if held and s.keeps("the wait lasts"):
            if s.keeps("a wait begins anew"): s.waits = {at: (now + s.wait(), R) if R else (t, R) for at, (t, R) in s.waits.items()}
            if not s.keeps("stops stay"): s.stop = set()
            return []
        due = [at for at, (t, R) in s.waits.items() if R and t <= now]; fit = lambda w: w in s.begun or w == s.before or not s.keeps("the window at the end")
        out = [(s.waits[at][1], s.endorse(s.waits[at][1])) for at in due if at not in s.stop and fit(at[1]) and not held and not (s.left and s.keeps("no signature after the name"))]
        for at in due: s.waits[at] = (0, None)
        return out
    @step("rows", "i", "w", "ver", "words")
    def hold(s, rows, i, w, ver, words):
        s.ready(); s.base(rows["rid"] == s.rid(i, w, ver) and rising([k["v"] for k in words]) and all(0 <= k["v"] < len(s.desc["vks"]) for k in words) and all(s.net.valid(s.desc["vks"][k["v"]], k["sig"], "endorse", s.title, H("rows", rows)) for k in words))
        s.need(T_signatures=len(words) >= s.desc["T"]); s.valid.setdefault((i, w), []).append(rows); return True
    @step("x")
    def vote(s, x): R = s.valid.get((s.i, x // s.desc["L"])); s.base(R and s.whole); return R and dict(i=s.i, t=s.token(x), salt=s.salt(R[0]["rid"], x))
    @step("x", "votes")
    def accept(s, x, votes):
        w, p = divmod(x, s.desc["L"]); s.base(len(votes) == s.desc["T"] and rising([v["i"] for v in votes]) and all(any(opens(R, p, x, v["t"], v["salt"]) for R in s.valid.get((v["i"], w), ())) for v in votes))
        return through([(s.desc["pts"][v["i"]], v["t"]) for v in votes])
