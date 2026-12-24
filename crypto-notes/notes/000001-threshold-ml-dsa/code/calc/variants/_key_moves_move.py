"""The steps of a move and its disputes (Tables D and E), for key_moves_inputs.py. A member is (side, number), with side 0 for old and 1 for new."""
from _key_moves_world import *


def forms(net, rule):
    """A rule on how a value is formed, which corrupt devices follow too."""
    net.met.add(rule)
    return rule not in net.drop


def members(req): return [(0, i) for i in req["S"][0]] + [(1, j) for j in req["S"][1]]
def name(net, kids, m): return (kids[m[0]], m[1]) if forms(net, "names with kid") else m[1]
def digest(mv, dif, items): return H("move digest", mv, dif, items)
def weigh(dm): return coins(D, "gamma", dm), coins(1, "theta", dm)[0]
def dot(g, x): return sum((v * k for k, v in zip(g, x)), Lin(0))
def value(cs, x): return sum((c * pow(x, k + 1, P) for k, c in enumerate(cs)), Lin(0))
def summary(net, kids, dm, m, O): return H("summary", dm, name(net, kids, m), O)
def factor(sm, g0): return coins(1, "factor", sm, g0)[0]
def sign_of(a, b): return 1 if a < b else -1


def run_name(net, req, nonces):
    devs = [req["dev"][m] for m in members(req)]
    return H("move", req["kids"], req["S"] if forms(net, "sets in mv") else None, devs if forms(net, "devices in mv") else None, nonces)


def link(net, secret, kids, mv, a, b, ct=None): return net.F(secret, "link", mv, [name(net, kids, m) for m in sorted((a, b))], ct)
def masks(net, lk, mv): return net.stream(lk, D + 1, "move stream", mv)
def tag(net, lk, kids, mv, dm, a, b): return flow(32, "move echo", lk, mv, dm, name(net, kids, a), name(net, kids, b))
def term(net, lk, mv, dm): return (lambda x, g, t: dot(g, x[:D]) * t + x[D])(masks(net, lk, mv), *weigh(dm))
def part(net, sigma, G, mv, sm, chi, m): return net.stream(sigma, 1, "move mask", G, mv, m[1])[0] * chi + net.stream(sigma, 1, "blind", G, sm, m[1])[0]


def row_term(q, chi, row):
    (g, t), m = weigh(q["dm"]), q["owner"]
    return -dot(g, row * (weight(q["S"][m[0]], m[1]) * (1 - 2 * m[0]) % P)) * t * chi


def asked(net, q):
    """D. The value and the public bytes always enter. The ends enter by name, so only the order of the kids gives their sides."""
    out = {k: v for k, v in q.items() if k not in ("mv", "dm", "key", "ct", "kids", "owner", "other")}
    for rule, fields in (("kids in D", ("kids",)), ("run in D", ("mv", "dm")), ("key in D", ("key",)), ("ct in D", ("ct",))):
        if forms(net, rule):
            out.update({k: q.get(k) for k in fields})
    return H("question", out | dict(ends=[name(net, q["kids"], q[e]) for e in ("owner", "other")]))


def claim_ok(s, files, descs, q, who, c, joins):
    k = q[who][0] if forms(s.net, "kid of the end") else 0
    keys = s.device(files, q["kids"][k], descs[k], q[who][1], c["dev"], joins)
    return s.net.valid(keys[2], c["sig"], "claim", q["kind"], who, c["dev"], asked(s.net, q))


def ends(s, q):
    a, b, S = q["owner"], q["other"], q["S"]
    if a[0] not in (0, 1) or b[0] not in (0, 1):
        raise Refused("ends")
    inside = lambda m: m[1] in S[m[0]]
    s.need(ends=a != b and inside(a) and (a[0] == b[0] if q["kind"] == "proof" else inside(b)), roles=q["kind"] != "term" or a < b)


class Moves:
    def admit(s, req):
        kids = req["kids"]
        side = next((k for k in (0, 1) if kids[k] in s.disk["stores"]), None)
        if side is None:
            raise Refused("no store")
        st, files = s.load(kids[side]), s.files(kids[side])
        s.store(kids[side], side == 0)
        moves = [m for f in files for m in f["moves"]]
        ap = next((m for m in reversed(moves) if (m["parent"], m["child"]) == kids), None)
        s.need(approval=ap, newest=lambda: not ap or ap["number"] == max(m["number"] for m in moves), no_trigger=not any(t["child"] == kids[1] for f in files for t in f["triggers"]))
        docs = {side: dict(rec=st["rec"], desc=s.d), 1 - side: req["docs"][1 - side]}
        s.docs(kids[1 - side], docs[1 - side]["rec"], docs[1 - side]["desc"])
        A, B = docs[0]["desc"], docs[1]["desc"]
        s.need(certificate=s.certified(kids[1], B, req["cert"]), parent=B["parent"] == kids[0])
        s.need(**{k if k in ("form_moves", "lower") else "copies_" + k: v for k, v in s.copies(B, kids[0], A).items()}, copies_key=(B["rho"], B["t"]) == public(docs[0]["rec"]))
        keys = [k for d in (A, B) for v in d["keys"].values() for k in set(v) if k is not None]
        s.need(number=lambda: not ap or ap["number"] == B["gen"], all_distinct=len(set(keys)) == len(keys))
        dif = req["dif"]
        if side == 0 and s.keeps("own dif"):
            t = s.disk.get("trigger", {})
            s.need(own_trigger=A["gen"] == 0 or t.get("child") == kids[0] and any(t["digest"] == u["digest"] for f in files for u in f["triggers"]))
            dif = -st["rec"]["phi"] if A["gen"] == 0 else t["dif"] if t.get("child") == kids[0] else st["difs"][-1]
        return dict(req=req, kids=kids, side=side, kid=kids[side], files=files, descs=(A, B), dif=dif, joins=req["joins"] | s.held(kids[side]))

    def chosen(s, r, rule):
        req, T = r["req"], 2 * s.d["row"][1] + 1
        s.need(**{rule: all(len(S) == T and rising(S) and set(S) <= set(seats(s.d["row"])) for S in req["S"])})
        r["keys"] = {m: s.device(r["files"], r["kids"][m[0]], r["descs"][m[0]], m[1], req["dev"][m], r["joins"]) for m in members(req)}

    def at(s, run, stage):
        r = s.mem.get("runs", {}).get(run)
        if not r or r["stage"] < stage or r["shut"]:
            raise Refused("order")
        s.need(once=r["stage"] == stage)
        r["shut"] = True
        return r

    def done(s, r, stage, out):
        r.update(shut=False, stage=stage + 1)
        return out

    @step("req")
    def hello(s, req):
        r = s.admit(req)
        s.chosen(r, "sets")
        r["me"] = (r["side"], s.i)
        if r["me"] not in members(req):
            raise Refused("no place")
        s.need(own_device=req["dev"][r["me"]] == (H("seat", s.disk["ap"]) if "ap" in s.disk else 0))
        nc = s.fresh()
        s.mem.setdefault("runs", {})[nc] = r | dict(stage=3, shut=False, nc=nc, signed=set())
        return nc

    @step("run", "nonces", "keys?")
    def links(s, run, nonces, keys=None):
        r = s.at(run, 3)
        ms, me = members(r["req"]), r["me"]
        s.need(own_bytes=len(nonces) == len(ms) and nonces[ms.index(me)] == run)
        r["mv"] = mv = run_name(s.net, r["req"], nonces)
        r["link"] = {m: link(s.net, s.sigma(r["kid"], tuple(sorted((m[1], me[1])))), r["kids"], mv, me, m) for m in ms if m[0] == me[0] and m != me}
        if me[0]:
            return s.done(r, 3, True)
        r["across"] = {}
        for m in (m for m in ms if m[0]):
            key = r["keys"][m][3] if s.keeps("link from device") or not keys else keys[m]
            if key is None:
                raise Refused("no key for links")
            cn = s.fresh()
            ct, ss = s.net.encaps(key, cn)
            r["across"][m], r["link"][m] = dict(key=key, ct=ct, coins=cn), link(s.net, ss, r["kids"], mv, me, m, ct)
        hashes = [H("ciphertext", v["ct"]) for v in r["across"].values()]
        sig = s.sign("id", "ciphertexts", mv if forms(s.net, "mv in list") else None, me[1], hashes)
        return s.done(r, 4, dict(cts={m: v["ct"] for m, v in r["across"].items()}, hashes=hashes, sig=sig, item=s.opened(r)))

    @step("run", "got")
    def open_new(s, run, got):
        r = s.at(run, 4)
        me, mv, place = r["me"], r["mv"], r["req"]["S"][1].index(r["me"][1])
        r["across"] = {}
        for m in ((0, i) for i in r["req"]["S"][0]):
            g = got[m]
            s.need(signed_list=s.net.valid(r["keys"][m][0], g["sig"], "ciphertexts", mv if forms(s.net, "mv in list") else None, m[1], g["hashes"]),
                   own_ciphertext=len(g["hashes"]) == len(r["req"]["S"][1]) and g["hashes"][place] == H("ciphertext", g["ct"]))
            ss = s.net.decaps(s.has("link"), g["ct"])
            r["across"][m], r["link"][m] = dict(key=s.pub[3], ct=g["ct"], ss=ss), link(s.net, ss, r["kids"], mv, me, m, g["ct"])
        return s.done(r, 4, s.opened(r))

    def mask(s, r, m, x, label, sm):
        """The point at x of a value over all parties that member m knows."""
        return sum((s.net.stream(s.sigma(r["kid"], G), 1, label, G, sm, m[1])[0] * phi(s.d["row"], G, x) for G in s.store(r["kid"], False)["seeds"] if m[1] in G and (x in G or not x)), Lin(0))

    def opened(s, r):
        me = r["me"]
        s.net.links += [(((r["kids"][me[0]], me[1]), (r["kids"][m[0]], m[1])), lk) for m, lk in r["link"].items()]
        r["sum"] = sum((masks(s.net, lk, r["mv"]) * sign_of(me, m) for m, lk in r["link"].items()), const([0] * (D + 1)))
        lam = getattr(s, "lie", {}).get("lam", weight(r["req"]["S"][me[0]], me[1])) * (1 - 2 * me[0])
        r["item"] = (s.point(r["kid"], 0) * (lam % P) + r["sum"][:D] + getattr(s, "lie", {}).get("shift", 0), r["sum"][D] - s.mask(r, me, 0, "move mask", r["mv"]))
        return r["item"]

    @step("run", "items")
    def echo(s, run, items):
        r = s.at(run, 5)
        ms, me = members(r["req"]), r["me"]
        s.need(count=list(items) == ms, own_entry=lambda: same(items[me][0], r["item"][0]) and items[me][1] == r["item"][1])
        r.update(items=items, dm=digest(r["mv"], r["dif"], items))
        return s.done(r, 5, {m: tag(s.net, lk, r["kids"], r["mv"], r["dm"], me, m) for m, lk in r["link"].items()})

    def true(s, r, m, O, g0, x, dm, lam=None):
        """The own point, or at the owner any point, of chi Delta + Gamma - g0."""
        (g, t), (u, n), sm = weigh(dm), r["items"][m], summary(s.net, r["kids"], dm, m, O)
        lam = (weight(r["req"]["S"][m[0]], m[1]) if lam is None else lam) * (1 - 2 * m[0]) % P
        row = s.point(r["kid"], x if m[1] == s.i else m[1])
        return (dot(g, u - row * lam) * t - O + n + s.mask(r, m, x, "move mask", r["mv"])) * factor(sm, g0) + s.mask(r, m, x, "blind", sm) - g0

    @step("run", "tags")
    def prove(s, run, tags):
        r = s.at(run, 6)
        me, mv, dm = r["me"], r["mv"], r["dm"]
        r["tags"] = tags
        s.need(echo=all(tags.get(m) == tag(s.net, lk, r["kids"], mv, dm, m, me) for m, lk in r["link"].items()))
        O = sum((term(s.net, lk, mv, dm) * sign_of(me, m) for m, lk in r["link"].items()), Lin(0)) + getattr(s, "lie", {}).get("O", lambda r: 0)(r)
        g0 = s.mask(r, me, 0, "blind", summary(s.net, r["kids"], dm, me, O))
        f2, lam = 2 * s.d["row"][1], getattr(s, "lie", {}).get("lam")
        s.need(zero=lambda: s.true(r, me, O, g0, 0, dm) == 0)
        nodes = getattr(s, "lie", {}).get("nodes", range(1, f2 + 1))
        r.update(O=O, g0=g0, poly=through({0: Lin(0)} | {x: s.true(r, me, O, g0, x, dm, lam) for x in nodes})[1:])
        return s.done(r, 6, dict(O=O, g0=g0, poly=r["poly"]))

    @step("req", "nonces", "items", "O", "polys", "dm?", "lam?", "dif?")
    def passes(s, req, nonces, items, O, polys, dm=None, lam=None, dif=None):
        r = s.admit(req)
        s.chosen(r, "pass_sets")
        ms, side = members(req), r["side"]
        s.need(pass_count=len(nonces) == len(ms) and list(items) == ms and list(O) == ms)
        r.update(mv=run_name(s.net, req, nonces), items=items)
        r["dm"] = dm = digest(r["mv"], r["dif"], items) if s.keeps("form dm") or dm is None else dm
        if not s.keeps("echoed dm"):
            [x.update(dm=dm) for x in s.mem.get("runs", {}).values() if x.get("mv") == r["mv"]]
        new = sum((u for u, _ in items.values()), r["dif"]) if s.keeps("form dif") or dif is None else dif
        s.need(sum_zero=sum(O.values(), Lin(0)) == 0, each_polynomial=list(polys) == [m for m in ms if m[0] == side], degree=all(len(v[1]) == 2 * s.d["row"][1] for v in polys.values()))
        for m, (g0, poly) in polys.items():
            w = None if s.keeps("form weights") or not lam else lam.get(m)
            if s.keeps("point") and value(poly, s.i) != s.true(r, m, O[m], g0, s.i, dm, w):
                s.mem["check"] = r | dict(me=(side, s.i), failed=dict(m=m, O=O[m], g0=g0, a=value(poly, s.i)), signed=set())
                raise Refused("point")
        if side:
            st = s.store(r["kid"], False)
            if s.keeps("certificate first"):
                st["cert"] = req["cert"]
            if s.keeps("store dif"):
                st["difs"] = [new]
            if s.keeps("note"):
                s.disk["echo"] = True
            s.spend()
        out = dict(kid=r["kid"], seat=s.i, dev=H("seat", s.disk["ap"]) if "ap" in s.disk else 0, dm=dm, O=O, dif=new, shown=H("shown", polys))
        return out | dict(sig=s.sign("id", "pass", out))

    @step("kid", "trig")
    def see(s, kid, trig):
        """Step 7."""
        files = s.files(kid)
        t = accept(s, files, trig)
        s.store(kid, False)
        s.need(**{"shown" if t["child"] != kid else "shown new": any(t["digest"] == u["digest"] for f in files for u in f["triggers"])})
        if t["child"] != kid:
            s.need(order_above=t["number"] > s.d["gen"])
        s.disk["trigger"] = t
        s.cut("trigger stored")
        if t["child"] != kid:
            return s.erase() or True
        s.mem.pop("runs", None), s.spend()
        return True

    @step("kid")
    def closed(s, kid):
        files = s.files(kid)
        later = [m for f in files for m in f["moves"] if m["number"] > s.d["gen"] or not s.keeps("closed number")]
        if not s.keeps("closed by a move"):
            later += [dict(parent=s.d["parent"]) for f in files for a in f["seats"][-1:] if a["kid"] == kid]
        if not s.d["parent"] or not later:
            raise Refused("open")
        s.need(closed_parent=any(m["parent"] == s.d["parent"] for m in later))
        return s.erase() or True

    @step()
    def abandon(s):
        """Step 5 of the rule: an operator may erase a place that has sent no echo."""
        ap, st = s.disk.get("ap"), s.disk["stores"]
        s.need(word_note=not s.disk.get("echo"), word_first=lambda: ap or not st or s.d["parent"], word_joined=not ap or ap["kid"] not in st)
        return s.erase() or True

    @step("run")
    def terms(s, run):
        r = s.mem["runs"][run]
        s.need(terms_after_echo="O" in r)
        return {m: term(s.net, lk, r["mv"], r["dm"]) for m, lk in r["link"].items()}

    def question(s, r, kind, owner, other, a, ct=None):
        me = r["me"]
        q = dict(kind=kind, kids=r["kids"], mv=r["mv"], dm=r["dm"], S=r["req"]["S"], owner=owner, other=other, a=a)
        ends(s, q)
        peer = other if me == owner else owner
        if kind == "proof":
            f = r.get("failed") or r
            return q | dict(item=r["items"][owner], O=f["O"], g0=f["g0"])
        if peer[0] != me[0]:
            x = r["across"][peer]
            if ct and not s.keeps("own ciphertext in D"):
                x = next(v for v in r["across"].values() if v["ct"] == ct)
            q.update(key=x["key"], ct=x["ct"])
        return q

    def formed(s, r, q):
        """The value of a question from the own seeds, row and links, for the second test before a claim."""
        o, j = q["owner"], q["other"]
        if q["kind"] == "proof":
            return s.true(r, o, q["O"], q["g0"], j[1], q["dm"])
        lk = r["link"][j if r["me"] == o else o]
        return tag(s.net, lk, r["kids"], r["mv"], r["dm"], o, j) if q["kind"] == "echo" else term(s.net, lk, r["mv"], r["dm"])

    def claim(s, r, q, who):
        at = (q["kind"], q["owner"], q["other"])
        s.need(claim_once=at not in r.setdefault("claimed", set()), second_test=lambda: (s.formed(r, q) == q["a"]) == (who == "owner"))
        r["claimed"].add(at)
        dev = H("seat", s.disk["ap"]) if "ap" in s.disk else 0
        r["signed"].add(asked(s.net, q))
        r["q"] = q
        return dict(dev=dev, sig=s.sign("claim", "claim", q["kind"], who, dev, asked(s.net, q)))

    @step("run", "kind", "owner", "a?")
    def complain(s, run, kind, owner, a=None):
        r = s.mem["check"] if kind == "proof" else s.mem["runs"][run]
        me = r["me"]
        if "dm" not in r:
            raise Refused("order")
        if kind == "proof":
            owner, a, failed = r["failed"]["m"], r["failed"]["a"], True
        elif kind == "echo":
            a = a if s.corrupt else r["tags"][owner]
            failed = a != tag(s.net, r["link"][owner], r["kids"], r["mv"], r["dm"], owner, me)
        else:
            failed = a != term(s.net, r["link"][owner], r["mv"], r["dm"])
        s.need(failed_test=failed)
        return s.claim(r, s.question(r, kind, owner, me, a), "other")

    def sent(s, r, kind, other):
        if {"proof": "poly", "echo": "dm", "term": "O"}[kind] not in r:
            raise Refused("nothing sent")
        return value(r["poly"], other[1]) if kind == "proof" else (tag(s.net, r["link"][other], r["kids"], r["mv"], r["dm"], r["me"], other) if kind == "echo" else term(s.net, r["link"][other], r["mv"], r["dm"]))

    @step("run", "kind", "other", "claim", "joins", "ct?")
    def owns(s, run, kind, other, claim, joins, ct=None):
        r = s.mem["runs"][run]
        q = s.question(r, kind, r["me"], other, s.sent(r, kind, other), ct)
        s.need(complaint_first=lambda: claim_ok(s, r["files"], r["descs"], q, "other", claim, r["joins"] | joins))
        return s.claim(r, q, "owner")

    @step("run", "kind", "peer", "claim", "joins", "a?")
    def opens(s, run, kind, peer, claim, joins, a=None):
        """The gate, and all that may open behind it."""
        r = s.mem["check"] if run is None else s.mem["runs"][run]
        me, q = r["me"], r.get("q")
        if not q or (q["kind"], {q["owner"], q["other"]}) != (kind, {me, peer}):
            s.need(own_claim=False)
            q = s.question(r, kind, peer, me, a)
        who = "other" if q["owner"] == me else "owner"
        s.need(**{"gate across" if kind != "proof" and peer[0] != me[0] else "gate": lambda: claim_ok(s, r["files"], r["descs"], q, who, claim, r["joins"] | joins)})
        r.pop("q", None)
        if kind != "proof" and peer[0] != me[0]:
            if me[0]:
                s.need(no_ss=False)
                return dict(ss=r["across"][peer]["ss"])
            return dict(coins=next(v["coins"] for v in r["across"].values() if v["ct"] == q["ct"]))
        st, pair = s.store(r["kid"], False), tuple(sorted((me[1], peer[1])))
        path = s.net.leaves(s.d["row"], st["rec"], st["seeds"], *((me[1], peer[1])))
        if kind != "proof":
            return dict(chi=s.chi(r["kid"], pair), path=path)
        G = next(G for G in st["seeds"] if peer[1] in G)
        sm = summary(s.net, q["kids"], q["dm"], q["owner"], q["O"])
        t = part(s.net, s.sigma(r["kid"], G), G, q["mv"], sm, factor(sm, q["g0"]), q["owner"])
        dev = H("seat", s.disk["ap"]) if "ap" in s.disk else 0
        row = s.point(r["kid"], peer[1])
        tr = row_term(q, factor(sm, q["g0"]), row)
        return dict(chis=[s.chi(r["kid"], U) for U in st["seeds"] if peer[1] in U], row=row, path=path,
                    last_row=dict(G="row", row=row, salt=s.net.salt(st["rec"], pair, st["seeds"]), term=tr, dev=dev, sig=s.sign("claim", "last", dev, asked(s.net, q), "row", tr)),
                    last=dict(G=G, chi=s.chi(r["kid"], G), term=t, dev=dev, sig=s.sign("claim", "last", dev, asked(s.net, q), G, t)))


def judge(s, files, docs, c, joins):
    """A certificate: the question, the role of the signer, its claim, and coins or a leaf with its path. Gives the member that it names."""
    net, q, who = s.net, c["q"], c["who"]
    descs, m = [docs[k]["desc"] for k in (0, 1)], q[who]
    ends(s, q)
    rec, pair = docs[m[0]]["rec"], tuple(sorted((q["owner"][1], q["other"][1])))
    if q["kind"] == "proof":
        x = c["last"]
        keys = s.device(files, q["kids"][m[0]], descs[m[0]], m[1], x["dev"], joins)
        sm = summary(net, q["kids"], q["dm"], q["owner"], q["O"])
        chi = factor(sm, q["g0"]) if s.keeps("judge forms") else c.get("chi", factor(sm, q["g0"]))
        leaf = H("row", rec["sid"], pair, x["salt"], x["row"]) == c["path"][-1] if x["G"] == "row" else H("anchor", rec["sid"], x["G"], x["chi"]) in c["path"]
        s.need(judge_path=leaf and H("node", rec["sid"], pair, c["path"]) == rec["roots"][pair])
        formed = row_term(q, chi, x["row"]) if x["G"] == "row" else part(net, net.F(x["chi"], "sigma", q["kids"][m[0]], x["G"]), x["G"], q["mv"], sm, chi, q["owner"])
        bad = net.valid(keys[2], x["sig"], "last", x["dev"], asked(net, q), x["G"], x["term"]) and x["term"] != formed
    else:
        ok = claim_ok(s, files, descs, q, who, c["claim"], joins)
        if q["owner"][0] != q["other"][0]:
            ct, ss = net.encaps(q["key"], c["coins"])
            s.need(coins_fit=ct == q["ct"])
            lk = link(net, ss, q["kids"], q["mv"], q["owner"], q["other"], q["ct"])
        else:
            s.need(judge_path=H("node", rec["sid"], pair, c["path"]) == rec["roots"][pair] and H("anchor", rec["sid"], pair, c["chi"]) == c["path"][-2])
            lk = link(net, net.F(c["chi"], "sigma", q["kids"][m[0]], pair), q["kids"], q["mv"], q["owner"], q["other"])
        equal = q["a"] == (tag(net, lk, q["kids"], q["mv"], q["dm"], q["owner"], q["other"]) if q["kind"] == "echo" else term(net, lk, q["mv"], q["dm"]))
        bad = ok and (equal == (who == "other") or not s.keeps("judge role"))
    if not bad:
        raise Refused("names nobody")
    if any(K.kid == q["kids"][m[0]] and m[1] not in K.C for K in net.coms):
        net.wins.add("named")
    return m


def accept(s, files, trig):
    kids, docs, ps = trig["kids"], trig["docs"], trig["passes"]
    ap = next((m for f in files for m in f["moves"] if (m["number"], m["parent"], m["child"]) == (trig["number"], *kids)), None)
    s.need(trigger_approval=ap)
    for k in (0, 1):
        s.need(trigger_docs=H("id", docs[k]["rec"]) == kids[k] and H("description", docs[k]["desc"]) == docs[k]["rec"]["did"])
    s.need(approval_fits=lambda: not ap or (docs[1]["desc"]["gen"], docs[1]["desc"]["parent"]) == (ap["number"], ap["parent"]))
    if any(x["kid"] not in kids for x in ps):
        raise Refused("kid of a pass")
    have = set()
    for x, k in ((x, k) for x in ps for k in (0, 1) if kids[k] == x["kid"]):
        keys = s.device(files, kids[k], docs[k]["desc"], x["seat"], x["dev"], trig["joins"])
        s.need(pass_signature=s.net.valid(keys[0], x["sig"], "pass", {a: v for a, v in x.items() if a != "sig"}))
        have.add((k, x["seat"]))
    one = lambda f, xs: len({H(x[f]) for x in xs}) <= 1
    s.need(one_dm=one("dm", ps), one_O=one("O", ps), one_dif=all(same(x["dif"], trig["dif"]) for x in ps), one_digest=all(one("shown", [x for x in ps if x["kid"] == k]) for k in kids))
    for c in trig["certs"]:
        at = c["q"][c["who"]][0]
        kid = c["q"]["kids"][at]
        s.need(certificate_kid=kid in kids)
        k = kids.index(kid) if kid in kids else at
        m = judge(s, files, {at: docs[k], 1 - at: docs[1 - k]} if kid in kids else c["docs"], c, trig["joins"])
        have |= {(k, m[1])} if s.keeps("certificate side") else {(0, m[1]), (1, m[1])}
    s.need(all_seats=have >= {(k, j) for k in (0, 1) for j in docs[k]["desc"]["keys"]})
    return dict(number=trig["number"], child=kids[1], dif=trig["dif"], digest=H("trigger", trig))


class Taker(Reader):
    @step("at", "kid0", "trig")
    def take(s, at, kid0, trig):
        f = s.net.channels[at].file(kid0)
        t = accept(s, [f], trig)
        s.need(take_newest=t["number"] == max((m["number"] for m in f["moves"]), default=0), take_once=all(u["number"] != t["number"] for u in f["triggers"]))
        f["triggers"].append(t)
        return True

    @step("at", "kid0", "docs", "cert", "joins")
    def names(s, at, kid0, docs, cert, joins):
        k = cert["q"][cert["who"]][0]
        s.need(judge_docs=H("id", docs[k]["rec"]) == cert["q"]["kids"][k] and H("description", docs[k]["desc"]) == docs[k]["rec"]["did"])
        return judge(s, [s.net.channels[at].file(kid0)], docs, cert, joins)

    @step("kid", "rec", "desc", "cert")
    def key(s, kid, rec, desc, cert):
        """A verifier takes a public key. The length of a record is one root for each pair, and phi unless the description names a parent."""
        s.docs(kid, rec, desc, "verifier ")
        s.need(verifier_length=len(rec["roots"]) == len(list(combinations(seats(desc["row"]), 2))) and (rec["phi"] is None) == bool(desc["parent"]), generation_0=desc["gen"] == 0)
        if s.certified(kid, desc, cert) and public(rec) in s.net.planted:
            s.net.wins.add("planted")
        return True


class Run:
    """A coordinator's run from A to B. who maps members to devices, and the adversary sees each message."""

    def __init__(r, A, B, S=None, dev=None, who=None, joins=None, dif=None, docs=None):
        r.A, r.B, r.net = A, B, A.net
        S = S or (pick(A), pick(B))
        t = [t["dif"] for t in A.file["triggers"] if t["child"] == A.kid]
        r.req = dict(kids=(A.kid, B.kid), docs=docs or {0: A.docs, 1: B.docs}, cert=B.cert, S=S, joins=joins or {}, dif=dif if dif is not None else t[-1] if t else -A.rec["phi"] if A.rec["phi"] is not None else const([0] * D))
        r.ms = members(r.req)
        r.req["dev"] = {m: 0 for m in r.ms} | (dev or {})
        r.who = {m: (A, B)[m[0]].p[m[1]] for m in r.ms} | (who or {})
        r.reqs = {}

    def hello(r, only=None):
        r.id = {m: r.who[m].hello(req=r.reqs.get(m, r.req)) if only is None or m in only else ZERO for m in r.ms}
        r.on = [m for m in r.ms if only is None or m in only]
        r.nonces = [must(r.id[m]) for m in r.ms]
        return r

    def open(r, keys=None, change=lambda m, got: got):
        out = {m: r.net.show(must(r.who[m].links(run=r.id[m], nonces=r.nonces, **(dict(keys=keys) if keys else {})))) for m in r.on}
        r.lists = {m: v for m, v in out.items() if not m[0]}
        r.items = {m: v["item"] for m, v in r.lists.items()}
        for m in (m for m in r.on if m[0]):
            got = {a: dict(ct=v["cts"][m], hashes=v["hashes"], sig=v["sig"]) for a, v in r.lists.items() if m in v["cts"]}
            r.items[m] = r.net.show(must(r.who[m].open_new(run=r.id[m], got=change(m, got))))
        return r

    def echo(r, lists=None):
        r.tags = {m: must(r.who[m].echo(run=r.id[m], items=(lists or {}).get(m, r.items))) for m in r.on}
        return r

    def prove(r, strict=True):
        r.out = {m: r.net.show(r.who[m].prove(run=r.id[m], tags={a: r.tags[a][m] for a in r.on if a != m})) for m in r.on}
        if strict:
            [must(v) for v in r.out.values()]
            r.O = {m: v["O"] for m, v in r.out.items()}
        return r

    def ahead(r): return r.hello().open().echo().prove()
    def polys(r, side): return {m: (v["g0"], v["poly"]) for m, v in r.out.items() if m[0] == side}

    def ask(r, side, x, **change):
        return x.passes(**dict(req=r.req, nonces=r.nonces, items=r.items, O=r.O, polys=r.polys(side)) | change)

    def passes(r, devs=None, change=lambda side, j: {}):
        devs = devs or [(k, j, x) for k, K in enumerate((r.A, r.B)) for j, x in K.p.items()]
        r.got = [v for k, j, x in devs for v in [r.ask(k, x, **change(k, j))] if v]
        return r

    def trigger(r, certs=(), dif=None):
        return dict(number=r.B.d["gen"], kids=r.req["kids"], docs=r.req["docs"], passes=r.got, certs=list(certs), joins=r.req["joins"], dif=must(r.got or None)[0]["dif"] if dif is None else dif)


def pick(K): return tuple(sorted(sorted(K.C & set(seats(K.row)))[:K.f] + K.good[:K.T - min(len(K.C), K.f)]))
def post(K, trig, kid0=None, at=None): return Taker(K.net, "channel").take(at=at or K.d["channel"], kid0=kid0 or K.file["kid0"], trig=trig)


def seen(trig, *coms):
    for x in list(coms[0].net.devices):
        for K in coms:
            if not x.corrupt and K.kid in x.disk["stores"]:
                x.see(kid=K.kid, trig=trig)


def moved(A, B, **how):
    """An approved move that runs to its end. Gives the trigger."""
    must(approve(A, B))
    trig = Run(A, B, **how).ahead().passes().trigger()
    must(post(A, trig))
    seen(trig, A, B)
    return trig


from _key_moves_plays import HONEST, IDLE, TABLE  # noqa: E402
