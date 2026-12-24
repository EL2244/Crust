"""Holders of Yedoma with no state that take messages and make the tests of Tables A to D (proofs/exact-stateless.md)."""
from _yedoma_stateless_engine import *
from _inputs_kit import Net, Party, Refused, controls, flow, step  # isort: skip (its names go last)

FORMING = {r for r, _ in Run.CUT.values()} | {"the blind B", "the factor Lambda", "the blinds Bv", "the zero of a check", "the mask omega", "masks of a prover", "kid in labels", "version in labels", "Bv reads the digest after E2",
                                              "a blind for each v", "fixed lines read mu", "order of lines", "low digits of kept lines only", "no fact from a void", "digits of a gate at h > 0 only", "gate after check B", "Mark is kept"}
RING = {W.name: W for W in RINGS}
num = lambda x, top=256: type(x) is int and 0 <= x < top
distinct = lambda x: len(set(x)) == len(x)
ranged = lambda V: 197 <= V.min() and V.max() <= G - 197 + 1023      # each count starts with this test
whole = lambda m, names: isinstance(m, dict) and set(m) == set(names) and all(SE.fits(m[a], RING[a], 1) for a in names)
def fields(x, must, may=""):
    if not isinstance(x, dict) or not set(must.split()) <= set(x) <= set(must.split()) | set(may.split()): raise Refused("fields")
def name_of(dealer, profile, rho, t, salt): return H("dealt", dealer, flat(profile), rho, t, salt)
def asked(kid, version, sender, body): return H("request", kid, version, sender, flat(body))
WIRES, NO_SESSION = {}, ("none", "vouch", "low", "band", "end", "count", "release")
class Lack(Exception): pass


class Holder(Party):
    """The caller gives number, profile, expected dealers, the list of names held before, the key for reports and approvals."""
    def __init__(s, net, j, corrupt, profile, dealers, sk, cheat=None):
        super().__init__(net, j, corrupt); s.j, s.profile, s.dealers, s.sk, s.cheat = j, profile, dealers, sk, cheat or (lambda name, m: m)
        s.held, s.stores, s.origin, s.approved, s.mem, s.lazy = set(), {}, {}, {}, {}, False
    def forms(s, rule): s.net.met.add(rule); return rule not in s.net.drop
    def forget(s): s.mem = {}

    # ---- Table A
    @step("link", "sig", "deal", "bytes")
    def take(s, link, sig, deal, bytes):
        fields(deal, "profile number salt rho t seed pairs key", "kid dealer"); pr = s.profile
        if not s.net.valid(link, sig, "deal", s.j, flat(deal)): raise Refused("link")
        s.need(expected_dealer=link in s.dealers, form_of_the_profile=pr["form"] == "no state", three_f_plus_one=pr["N"] == 3 * pr["f"] + 1, terms_of_the_deal=(deal["profile"], deal["number"]) == (pr, s.j))
        dealer = link if s.forms("dealer from the link") else deal.get("dealer", link)
        kid = name_of(dealer, deal["profile"], deal["rho"], deal["t"], deal["salt"]) if s.forms("kid formed") else deal.get("kid")
        s.need(one_store_for_a_kid=kid not in s.held)
        own = H("own", bytes) if s.forms("a key for cookies for each store") else H("own", s.j)
        s.held.add(kid); s.origin[kid] = dealer; s.stores[kid] = Store(deal["number"], kid, deal["profile"], Public(pr["size"], deal["rho"], deal["t"]), deal["seed"], deal["pairs"], Box(**deal["key"]), own)
        return kid
    @step("kid", "question")
    def report(s, kid, question):
        if kid not in s.stores: raise Refused("store")
        r = dict(kid=kid, tr=s.stores[kid].pub.tr, profile=s.stores[kid].profile, dealer=s.origin[kid], question=question, number=s.j)
        return dict(report=r, sig=s.net.sign(s.sk, "report", flat(r)))
    @step("kid", "version", "M", "release")
    def approve(s, kid, version, M, release): s.approved[kid, version, M] = release

    # ---- tags, cookies and knowledge
    def mac(s, key, *a): return H(key, s.k.kid * s.forms("kid in tags and cookies"), s.version * s.forms("version in tags and cookies"), *a, size=32)
    def cookie(s, c): return s.mac(s.k.own, "cookie", flat(c))
    def tag(s, a, b, *c): return s.mac(s.k.own if a == b else s.k.pair(a, b), "tag", (a, b) * s.forms("ends in a tag"), flat(c))
    def content(s, kind, name, g): return (kind * s.forms("kind in a cookie"), name * s.forms("step in a cookie"), g * s.forms("digest in a cookie"))
    def fact(s, kind, mu, at, digest): return ("fact", kind * s.forms("kind in a fact"), mu * s.forms("mu in a fact"), at * s.forms("number in a fact"), digest if s.forms("digest in a fact") else None)
    def proved(s, c, proof):
        fields(proof, "", "cookie tags")
        if "cookie" in proof and (proof["cookie"] == s.cookie(c) or not s.keeps("test of a cookie")): return True
        good = [a for a, t in proof.get("tags", ()) if a in s.k.all and (a != s.j or not s.keeps("tags of others")) and t == s.tag(a, s.j, "know", c)]
        return len(set(good) if s.keeps("distinct tags") else good) >= (s.k.f + 1 if s.keeps("f + 1 tags") else 1)
    def slot(s, m): return (s.content("pass" if m.name.startswith("check") else "accept", m.name, m.g), (m.name, s.g0))
    def learn(s, c, loose): s.m["known"].add(c if s.forms("memory under digests") else loose)
    def knows(s, c, loose, name):
        if (c if s.forms("memory under digests") else loose) not in s.m["known"] and not any(x == name and s.proved(c, pr) for x, pr in s.body.get("know", ())): return False
        s.learn(c, loose)
        if name not in s.body.get("held", ()): s.cookies[name] = s.cookie(c)
        return True
    def mark(s, x):
        """The check or test of this name, at the round that the version fixes."""
        at = s.body.get("stands", {}).get(x); s.need(round_of_a_check=at is None)
        if at is None: return s.node.marks.get(x)
        n = next(n for n in [s.node, *s.trail()] if n.r == at); return Box(name=x, g=n.g, rows=n.rows, sent=n.sent, dealer=n.dealer, need=[y for y in n.marks if y != x])
    def above(s, names, rule=None):
        for x in sorted(names):
            if s.keeps(rule or x + " before a round") and not s.knows(*s.slot(s.mark(x)), x): raise Lack
    def facts(s, mu):
        """The facts on mu that it knows, by kind and number."""
        for x in s.body.get("facts", ()):
            fields(x, "kind mu at proof", "values digest"); kind, at, val = x["kind"], x["at"], x.get("values")
            if kind not in ("refused", "passed", "gate", "count") or type(at) is not tuple or len(at) != 1 + (kind == "gate") or not all(map(num, at)): raise Refused("fact")
            if val is not None:
                n = (s.ver["lines"], s.k.pub.nw) if kind == "passed" else (len(val[0]),) * 2; top = (8, 16) if kind == "passed" else (s.ver["page"], 2**13)
                s.need(form_of_values=all(SE.fits(v, P, a, b) for v, a, b in zip(val, n, top, strict=True)))
            d = x.get("digest") if val is None else flat(val)
            if s.proved(c := s.fact(kind, x["mu"], at, d), x["proof"]):
                s.m["facts"][kind, x["mu"], at] = (d, val if val is not None else s.m["facts"].get((kind, x["mu"], at), (0, None))[1])
                if (kind, x["mu"], at) not in s.body.get("held", ()): s.cookies[kind, x["mu"], at] = s.cookie(c)
        return {(k, at): v for (k, m, at), v in s.m["facts"].items() if m == mu}
    def out(s, mu, below): f = s.facts(mu); return all(("refused", (a,)) in f or ("count", (a,)) in f for a in range(below))
    def made(s, kind, mu, at, val): d = val and flat(val); s.m["facts"][kind, mu, at] = (d, val); s.cookies[kind, mu, at] = s.cookie(s.fact(kind, mu, at, d))
    def message(s, M):
        if type(M) is not bytes or len(M) < 2 or len(M) < 2 + M[1]: raise Refused("message")
        s.need(first_byte=M[0] == 0, context=M[2:2 + M[1]] in s.k.profile["contexts"])
        return s.k.pub.mu(M)
    def approves(s, M, release=False):
        return any(m == M and (k == s.k.kid or not s.keeps("kid in an approval")) and (v == s.version or not s.keeps("version in an approval")) and (r or not release or not s.keeps("approval covers step 8")) for (k, v, m), r in s.approved.items())
    def allowed(s):
        """The approvals and (O1)."""
        ms = s.head["msgs"]; s.need(approval=any(s.approves(x[0]) for x in ms), each_message_approved=all(s.approves(x[0]) for x in ms) or not any(s.approves(x[0]) for x in ms))
        if s.keeps("O1") and not all(s.out(mu, max(x[1]) - s.ver["window"] + 1) for x, mu in zip(ms, s.mus)): raise Lack
        if "session" not in s.body.get("held", ()): s.cookies["session"] = s.cookie(("session", s.g0))

    # ---- Table B
    def session(s, head):
        fields(head, "msgs list kappa number", "mus"); ms, k = head["msgs"], s.k
        if not ms or any(len(x) != 3 or type(x[1]) is not tuple or not x[1] or x[2] is not None and len(x[2]) != 2 for x in ms): raise Refused("session")
        mus = [s.message(x[0]) for x in ms]; mus = mus if s.forms("mu formed") else head.get("mus", mus)
        s.need(each_mu_once=distinct(mus), attempts_under_256=all(num(a) for x in ms for a in x[1]), attempts_once=all(distinct(x[1]) for x in ms), cap=sum(len(x[1]) for x in ms) <= s.ver["cap"],
               gate_under_256=all(num(a) for x in ms for a in x[2] or ()), kappa=num(head["kappa"]) and head["kappa"] == 1,
               width_of_the_free_number=type(head["number"]) is bytes and len(head["number"]) == 8)
        if len(head["list"]) != k.f or not set(head["list"]) <= set(k.all): raise Refused("list")
        if head["kappa"] == 2: raise Refused("one slot")
        part = lambda rule, x: x if s.forms(rule + " in g0") else None
        g0 = H("session", k.kid, s.version, flat([[part("messages", x[0]), part("attempts", x[1]), part("gate", x[2])] for x in ms]), flat([part("list", head["list"]), head["kappa"], part("number", head["number"])]))
        atts, gates = [(mu, a) for x, mu in zip(ms, mus) for a in x[1]], [(mu, *x[2]) for x, mu in zip(ms, mus) if x[2]]
        def start(k=k, ver=s.ver, drop=s.drop): r = Run(k, ver, drop, g0, "session"); r.run = program(r, atts, gates); r.go(); return r
        root = Node.root((k.name, s.version, s.drop, flat([head, mus])), g0, start); root.head = (head, g0, mus); return root
    def walk(s, node, view, head):
        for e in view:
            if node.step == "deal":
                fields(e, "dealing")
                if len(e["dealing"]) != len(head[0]["list"]): raise Refused("dealing")
                try: node = node.next((head[0]["list"][0], e["dealing"][0]))
                except (Stop, AttributeError): raise Refused("dealing")
            else:
                if node.step != "round" or not isinstance(e, dict): raise Refused("view")
                if set(e) != {b.name for b in node.places} or any(np.shape(e[b.name]) != (b.n,) + b.ring.vtail for b in node.places): raise Refused("places")
                good = all(SE.fits(e[b.name], b.ring, b.n) for b in node.places)
                if head: s.need(form_of_replies=good)
                elif not good: raise Refused("form in a chain")
                node = node.next({b.name: e[b.name] for b in node.places})
            node.head = head; s.m["views"][node.g] = node
        return node
    def view(s):
        b = s.body
        if "at" in b and getattr(s.m["views"].get(b["at"]), "head", None) is None: raise Lack
        node = s.m["views"][b["at"]] if "at" in b else s.session(b.get("head")); s.m["views"][node.g] = node
        s.node = s.walk(node, b.get("view", ()), node.head); s.head, s.g0, s.mus = node.head
    def chain(s, c):
        """The node at the end of the chain of a check."""
        fields(c, "name n kind view", "at"); m = s.mark(c["name"])
        if m is None or not hasattr(m, "rows"): raise Refused("check")
        s.need(kind_of_a_check=c["kind"] in ("all", "folds"), width_of_n=type(c["n"]) is bytes and len(c["n"]) == 8)
        gn = H("check", m.g, c["n"][:8] * s.forms("n in g(n)"), c["kind"] * s.forms("kind in g(n)"))
        def start(k=s.k, ver=s.ver, drop=s.drop): r = Run(k, ver, drop, gn, "chain"); r.under, r.rows, r.dealer, r.run = m.g, m.rows, m.dealer, r.folds() if c["kind"] == "folds" else iter(()); r.step = "end"; c["kind"] == "folds" and r.go(); return r
        if "at" not in c: node = s.m["views"][gn] = Node.root((s.node.key, m.name, c["kind"]), gn, start)
        elif (node := s.m["views"].get(c["at"])) is None or getattr(node, "head", None): raise Lack
        top = node
        while top.up: top = top.up
        s.need(tie_of_a_chain=top.g == gn); return m, s.walk(node, c["view"], None)

    @step("kid", "version", "sender", "tag", "body")
    def ask(s, kid, version, sender, tag, body):
        if kid not in s.stores or version not in s.stores[kid].profile["versions"]: raise Refused("store")
        s.k, s.version, s.body, s.cookies, s.words = s.stores[kid], version, body, {}, []; s.ver, s.drop = s.k.profile["versions"][version] | dict(name=version), frozenset(s.net.drop & FORMING)
        s.need(sender=sender in s.k.all); known = sender in s.k.all; digest = asked(kid, version, sender, body)
        s.need(tag_of_a_request=lambda: known and tag == s.tag(sender, s.j, "request", digest))
        fields(body, "step", "head at view check tests know facts held session args stands")
        s.m = s.mem.setdefault((kid * s.forms("memory apart for each kid"), version * s.forms("memory apart for each version")), dict(views={}, known=set(), facts={}))
        if (todo := getattr(s, "do_" + body["step"], None)) is None: raise Refused("step")
        try:
            if "head" in body or "at" in body: s.view()
            elif s.forms("no view from an earlier request"):
                s.node = s.head = s.g0 = s.mus = None
                if body["step"] not in NO_SESSION or any(t.get("kind") != "last" for t in body.get("tests", ())): raise Refused("view")
            for t in body.get("tests", ()): s.test(**t)
            ans = dict(out=todo(**body.get("args", {})))
        except Lack: ans = dict(out=None); s.words.append("lack")
        except (TypeError, AttributeError, KeyError, IndexError, ValueError):
            if s.net.drop or s.corrupt: raise Refused("crash")
            raise
        ans = s.cheat("answer", ans | dict(words=s.words, cookies=s.cookies))
        if s.lazy: s.forget()
        return dict(ans=ans, tag=s.tag(s.j, sender, "answer", digest, ans) if known else b"")

    # ---- Table C
    def mine(s, node): return node.once("msgs", lambda: {b.name: b.msg() for b in node.places})
    def do_none(s): return True
    def do_deal(s):
        s.allowed(); return s.dealing()
    def dealing(s):
        n = s.node
        if n.step != "deal": raise Refused("view")
        s.need(dealer_in_the_list=s.j in s.head["list"])
        def make(): r = n.tool(); r.cheat = s.cheat; return r.deal(s.j, n.start().specs)
        return make() if s.corrupt else n.once("dealing", make)
    def do_round(s, kappa=1):
        s.allowed(); s.need(kappa_of_a_round=num(kappa, s.head["kappa"] + 1) and kappa > 0)
        if s.node.step != "round": raise Refused(s.node.out or "view")
        s.above(s.node.need); return {x: s.cheat(x, m) for x, m in s.mine(s.node).items()}
    def pad(s, W, g, a, v): return values(W, 1, None, s.k.pair(a, v), s.k.kid, s.version, "end", g * s.forms("pads read the last digest"), (a, v) * s.forms("pads read their ends")) if s.forms("pads") else W.zero(1)
    def sums(s, c, kind="all"):
        """The values of a check by all. On a kind that row 27 does not list, the toy sends its points of the weighted sum, as in a tested opening."""
        def make():
            r = c.start()
            if kind == "all": return r.by_all()
            r.g = r.V; return {W.name: W.sub(W.total(np.concatenate([dot(W, x, y) for x, y in zip(*cl[:2])] + [W.zero(1)])), cl[2]) for W in RINGS if (cl := r.claim(W))}
        return c.once("sums", make)
    def tagged(s, kind, g, out): out = s.cheat(kind, dict(out)); return dict(values=out, tags={v: s.tag(s.j, v, kind, g, out) for v in s.k.all if v != s.j})
    def do_check(s):
        s.allowed(); m, c = s.chain(s.body["check"]); s.above(m.need, "earlier checks before a check"); kind = s.body["check"]["kind"]
        if kind != "folds": return s.tagged("all", c.g * s.forms("g(n) in a tag"), s.sums(c, kind))
        if c.step == "round": return {x: s.cheat(x, y) for x, y in s.mine(c).items()}
        return s.cheat("ends", {v: {W.name: W.add(x[v - 1:v], s.pad(W, c.g, s.j, v)) for W, x in c.out.items()} for v in s.k.all if v != s.j})
    def vector(s, name, vector):
        s.need(step_of_a_test=name in ("test 2", "test 6")); m = s.node.marks.get(name)
        if vector is not None and not s.keeps("vector of a test"): m = Box(name=name, g=s.node.g, need=[], boxes=[b for b in s.node.up.places if b.name == vector] or [x for n in s.trail() for x in n.places if x.name == vector])
        if m is None or not hasattr(m, "boxes") or vector is not None and s.keeps("vector of a test"): raise Refused("vector of a test")
        return m
    def trail(s):
        n = s.node
        while n := n.up: yield n
    def weighed(s, m):
        out, g = {}, m.g if s.forms("reply in the weights of a test") else b""
        for i, b in enumerate(m.boxes): W = SF.CHECK[b.ring.fam]; out[W.name] = W.add(out.get(W.name, W.zero(1)), W.total(W.sc(b.ring.sub(b.x, b.e), tensor(W, b.n, H(g, "test", i)))))
        return out
    def replied(s, m):      # the boxes with the replies of this view
        e = next((n.e for n in [s.node, *s.trail()] if n.e and m.boxes[0].name in n.e), {}); return Box(**vars(m) | dict(boxes=[Box(**vars(b) | dict(e=e[b.name])) for b in m.boxes]))
    def do_point(s, name, vector=None):
        s.allowed(); m = s.vector(name, vector); s.above(m.need, "passes before a test"); return s.tagged("test", (name * s.forms("step in the tag of a test"), m.g * s.forms("digest in the tag of a test")), s.weighed(s.replied(m)))
    def fit(s, mine, got, tagged, need):
        """Own points and those of a set of others: True at the value 0, False at another value, None with no fit."""
        who = [a for a, *_ in got]; s.need(senders_of_a_test=distinct(who) and set(who) <= set(s.k.all) - {s.j})
        good = [(a, x) for a, x, *t in got if (whole(x, mine) or not s.keeps("form of points")) and (not tagged or t[0] == s.tag(a, s.j, *tagged, x) or not s.keeps("tags in a test"))]
        if len(good) < need: return None
        out = []
        for name in list(mine)[:None if s.keeps("each ring") else 1]:
            W, pts = RING[name], {a: x[name] for a, x in good}; own = {s.j: mine[name]} if s.keeps("own point") else {}
            sets = [dict(T) | own for T in combinations(pts.items(), min(need, len(pts)))]; deg = 2 * s.k.f - 1 if tagged and tagged[0] == "all" else s.k.f
            if tagged and tagged[0] == "all": out.append(any(fit(W, T, deg) for T in sets) or not s.keeps("degree by all") or None); continue
            val = [through(W, dict(list(T.items())[:deg + 1]), 0) for T in sets if fit(W, T, deg)]
            out.append(None if not val else not val[0].any() or not s.keeps("value 0"))
        return False if False in out else None if None in out else True
    def test(s, kind, got, name=None, check=None, vector=None, **fin):
        f = s.k.f
        if kind == "last": return s.test_last(got, name, **fin)
        s.allowed()
        if kind == "open": m = s.vector(name, vector); s.above(m.need, "passes before a test"); ok = s.fit(s.weighed(s.replied(m)), got, ("test", (name * s.forms("step in the tag of a test"), m.g * s.forms("digest in the tag of a test"))), 2 * f if s.keeps("2f points in a test") else f)
        else: m, ok = s.verdict(check, got)
        if ok: c, loose = s.slot(m) if vector is None else (s.content("accept", name, m.g), (name, s.g0)); s.learn(c, loose); s.cookies[m.name] = s.cookie(c)
        s.words.append({True: "pass", False: "report" if kind == "check" and check["kind"] == "folds" else "no pass", None: "no pass"}[ok])
    def verdict(s, check, got):
        m, c = s.chain(check); s.above(m.need, "earlier checks before a check"); f = s.k.f
        if check["kind"] != "folds": return m, s.fit(s.sums(c), got, ("all", c.g * s.forms("g(n) in a tag")), s.k.N - 1 if s.keeps("all N - 1 tags") else 2 * f)
        if c.step != "end": raise Refused("chain")
        mine = {W.name: x[s.j - 1:s.j] for W, x in c.out.items()}; clear = lambda a, x: {n: RING[n].sub(v, s.pad(RING[n], c.g, a, s.j)) for n, v in x.items()} if whole(x, mine) and a in s.k.pairs else x
        return m, s.fit(mine, [(a, clear(a, x)) for a, x in got], None, 2 * f if s.keeps("2f entries") else f)
    def do_facts(s):
        s.allowed()
        for (kind, mu, *at), val, need in s.node.facts:
            try: s.above(need, "facts on known tests"); s.made(kind, mu, tuple(at), val)
            except Lack: pass
        return True
    def do_tags(s, name, to):
        if (m := s.mark(name)) is None or not set(to) <= set(s.k.all): raise Refused("name")
        s.above([name], "tags on what it knows")
        if not s.keeps("cookie on g0 under approvals only"): s.cookies["session"] = s.cookie(("session", s.g0))
        return {v: s.tag(s.j, v, "know", s.slot(m)[0]) for v in to if v != s.j or not s.keeps("receivers are others")}
    def owes(s):
        if s.keeps("cookie on g0 for an account") and s.body.get("session") != s.cookie(("session", s.g0)): s.allowed()
    def elements(s, names):
        m, c = s.chain(s.body["check"])
        if c.step != "end" or s.body["check"]["kind"] != "folds": raise Refused("chain")
        have = {r.name: r for r in m.sent + c.sent}; wide = {r.name: r for x in s.node.marks.values() for r in getattr(x, "sent", ())} | {r.name: r for r in s.node.sent} | have
        if not names or any(x not in wide for x in names): raise Refused("elements")
        s.need(elements_under_this_check=all(x in have for x in names), elements_once=distinct(names))
        for r in c.sent: r.need = set(m.need)
        return c, [wide[x] for x in names]
    def sm(s, c, summary): return H("sm", c.g * s.forms("own last digest in sm"), flat(summary))
    def do_prove(s, names):
        s.owes(); c, recs = s.elements(names); s.above(set().union(*[r.need for r in recs]), "passes that an element needs")
        msgs = {r.name: s.cheat("element", (r.name, r.msg()))[1] for r in recs}; st = statement(s.j, s.g0, c.g, names, msgs); parts = s.cheat("parts", c.tool().prove(recs, st))
        sm = s.sm(c, summary(s.j, s.g0, c.g, st, names, recs, msgs, parts)); out = dict(parts=parts, tags={v: s.tag(s.j, v, "account", sm) for v in s.k.all if v != s.j})
        return out if s.forms("elements that were used") else out | dict(elements=msgs)      # with the rule left out, the coordinator takes the elements from the prover
    def do_hold(s, summary, tag):
        fields(summary, "j g0 last st names rings"); h = summary["j"]; c, recs = s.elements(summary["names"]); r = c.tool()
        if h not in s.k.all: raise Refused("prover")
        s.need(another_holder=h != s.j, last_digest_of_an_account=(summary["g0"], summary["last"]) == (s.g0, c.g))
        count, t = r.levels(h, recs, summary["st"]), summary["rings"]
        s.need(form_of_a_summary=set(t) == set(count) and all(set(t[a]) == ({"coins", "x", "S"} if n else {"coins", "S"}) and len(t[a]["coins"]) == n and all(SE.fits(x, RING[a], 1) for x in t[a]["coins"] + [t[a]["S"], t[a].get("x", t[a]["S"])]) for a, n in count.items()))
        sm = s.sm(c, summary)
        if s.keeps("tag of the prover") and tag != s.tag(h, s.j, "account", sm): s.words.append("report"); return None
        return s.cheat("held", {a: RING[a].add(x, r.draw(RING[a], ("vanish", h, sm, a), 1, has=(h,))) for a, x in r.delta(h, recs, summary["st"], t).items()})
    def before(s, message): return (s.node.g * s.forms("digest in the tag of a dealer"), flat(message if s.forms("whole message in the tag of a dealer") else message["tree"]))
    def row(s, d, message): return s.cheat("held", {W.name: x for W, x in s.walk(s.node, [dict(dealing=[message])], s.node.head).dealer.R.items()}) if d == s.head["list"][0] else {W.name: x for W, x in s.node.next((d, message)).dealer.R.items()}
    def do_own(s):
        s.owes(); x = s.dealing(); return dict(tags={v: s.tag(s.j, v, "dealing", s.before(x)) for v in s.k.all if v != s.j}, points=s.row(s.j, x) if s.forms("own points of a dealer") else None)
    def do_row(s, d, message, tag):
        if s.node.step != "deal" or d == s.j or d not in s.k.all: raise Refused("dealer")
        s.need(dealer_of_an_account=d in s.head["list"])
        if s.keeps("tag of the dealer") and tag != s.tag(d, s.j, "dealing", s.before(message)): s.words.append("report"); return None
        return s.row(d, message)

    # ---- Table D
    def do_vouch(s, kind, mu, at, to, digest=None):
        if not set(to) <= set(s.k.all): raise Refused("name")
        f = s.facts(mu)
        if (kind, at) not in f and s.keeps("tags on known facts"): raise Lack
        return {v: s.tag(s.j, v, "know", s.fact(kind, mu, at, f.get((kind, at), (digest,))[0])) for v in to if v != s.j}
    def last(s, M, a, release=False, mu=None, n=None, pages=None, order=1):
        """Rows 60 to 63. Gives the wires that steps 7 and 8 read."""
        mu = s.message(M) if mu is None or s.forms("mu formed in steps 7 and 8") else mu
        if not num(a): raise Refused("attempt")
        s.need(approval_in_steps_7_and_8=s.approves(M, release)); f, u, v = s.facts(mu), s.k.pub, s.ver
        if f.get(("passed", (a,)), (0, None))[1] is None and (s.keeps("O2 passed") or "top" not in s.body.get("args", {})): raise Lack
        if s.keeps("O2 earlier attempts") and not s.out(mu, a): raise Lack
        n = sum(("count", (b,)) in f for b in range(a)) if n is None or s.forms("O3 number of the gate") else n
        h, w1 = f["passed", (a,)][1] if ("passed", (a,)) in f else s.body["args"]["top"]; r = Run(s.k, v, s.drop, b"", "last"); order = 1 if r.forms("order of lines") else order; key = (s.k.name, s.version, s.drop, mu, order)
        def wires():
            keep = np.nonzero(h)[0][::order][:u.ny]; y = ((r.draw(P, fixed(r, mu, "nonce", a), v["lines"])[keep] + 8191 - (h[keep] << 20) - G1 + 1) % Q).reshape(u.z.l, -1); ct = challenge(mu, w1); c = u.ball(ct)
            return Box(ct=ct, c=c, z=(y + turn(c, s.k.point.q1, Q)).ravel() % Q, u=((((Q - 1) // 2 - 16 * u.mv(y)).ravel() - w1) * pow(16, -1, Q) + turn(c, s.k.point.q2, Q).ravel()) % Q)
        t = Box(**vars(WIRES.setdefault(key + (a, flat([h, w1])), None) or WIRES.__setitem__(key + (a, flat([h, w1])), wires()) or WIRES[key + (a, flat([h, w1]))])); t.mu, t.a, t.n, t.w1 = mu, a, n, w1
        if release: return t
        pages, got = pages if pages is not None and not s.keeps("O3 pages in order") else range(256), []
        for g in pages:
            if sum(map(len, got)) >= u.nw: break
            if f.get(("gate", (n, g)), (0, None))[1] is None: raise Lack
            at, top = f["gate", (n, g)][1]; got.append((r.draw(P, fixed(r, mu, "gate", n % 256, g % 256), v["page"])[at] + 8191 - (top << 10)) % Q)
        t.m = np.concatenate(got)[:u.nw]; t.V = (t.u + t.m) % Q; return t
    def digest(s, t, name, e): return H("last", s.k.kid, s.version, t.mu * s.forms("mu in the digest of a test"), t.a * s.forms("a in the digest of a test"), t.n * s.forms("n in the digest of a test"), name, e)
    def accepted(s, t, name, e, rule):
        if s.keeps(rule) and not s.knows(s.content("accept", name, s.digest(t, name, e)), (name, t.mu, t.a), name): raise Lack
    def reply(s, e, n):
        if np.shape(e) != (n,): raise Refused("places")
        s.need(form_of_V=n == 0 or SE.fits(e, P, n)); return e
    def doubt(s, t, V, places=None):
        s.accepted(t, "low", s.reply(V, s.k.pub.nw), "Band on an accepted V"); s.need(ranges_of_the_count=ranged(V)); sure, doubt, _ = s.k.pub.count(V, t.c, t.w1)
        s.need(Band_if_undecided=sure.sum() <= s.ver["omega"] < (sure | doubt).sum()); mine = np.nonzero(doubt)[0]
        s.need(places_in_doubt=places is None or set(places) <= set(mine.tolist())); return mine if places is None else np.array(places, int)
    def do_low(s, **a): a.pop("top", 0); return s.cheat("low", s.last(**a).V)
    def do_band(s, V, places=None, **a): t = s.last(**a); return s.cheat("band", t.m[s.doubt(t, V, places)])
    def sum_last(s, name, e, V, a):
        places = a.pop("places", None); s.need(test_on_all_places_in_doubt=places is None); t = s.last(**a); x = t.V if name == "low" else t.m[s.doubt(t, V, places)]; g = s.digest(t, name, s.reply(e, len(x)))
        return t, g, {"F": F.total(F.sc((x - e) % Q, tensor(F, len(x), H(g if s.forms("reply in the weights of a test") else b"", "test"))))}
    def do_end(s, name, e, V=None, **a):
        if name not in ("low", "band"): raise Refused("step")
        t, g, x = s.sum_last(name, e, V, a); return s.tagged("test", (name * s.forms("step in the tag of a test"), g * s.forms("digest in the tag of a test")), x)
    def test_last(s, got, name, e, V=None, **a):
        t, g, x = s.sum_last(name, e, V, a); ok = s.fit(x, got, ("test", (name * s.forms("step in the tag of a test"), g * s.forms("digest in the tag of a test"))), 2 * s.k.f if s.keeps("2f points in a test") else s.k.f)
        if ok: c = s.content("accept", name, g); s.learn(c, (name, t.mu, t.a)); s.cookies[name] = s.cookie(c)
        s.words.append("pass" if ok else "no pass")
    def counted(s, t, V, band, rule, w1=None, omega=None, places=None):
        """Whether the count passes the bound."""
        s.accepted(t, "low", s.reply(V, s.k.pub.nw), rule); w1 = t.w1 if w1 is None or s.forms("w1 under the digest") else w1; omega = s.ver["omega"] if omega is None or s.forms("bound from the version") else omega
        s.need(test_on_all_places_in_doubt=places is None, ranges_of_the_count=ranged(V) and (band is None or 0 <= band.min(initial=0) and band.max(initial=0) <= 1023))
        sure, doubt, e = s.k.pub.count(V, t.c if w1 is t.w1 else s.k.pub.ball(challenge(t.mu, w1)), w1)
        if sure.sum() > omega or (sure | doubt).sum() <= omega:
            if band is not None: raise Refused("fields")
            return sure.sum() > omega
        if band is None: raise Lack
        at = np.nonzero(doubt)[0] if places is None else np.array(places, int); s.accepted(t, "band", s.reply(band, len(at)), rule); return sure.sum() + hints(V[at] - band, e[at], w1[at]).sum() > omega
    def do_count(s, V, band=None, w1=None, omega=None, places=None, **a):
        t = s.last(**a); over = s.counted(t, V, band, "counted out on accepted values", w1, omega, places); s.need(counted_out_over_the_bound=over); s.made("count", t.mu, (t.a,), None); return True
    def do_release(s, V, band=None, places=None, **a):
        a.pop("top", 0); t = s.last(release=True, **a); over = s.counted(t, V, band, "Release on accepted values", places=places); s.need(Release_under_the_bound=not over); return s.cheat("z", t.z)


def statement(j, g0, last, names, msgs): return H("st", j, g0, last, flat(names), flat([msgs[x] for x in names]))
def summary(j, g0, last, st, names, recs, msgs, parts):
    return dict(j=j, g0=g0, last=last, st=st, names=names, rings={W.name: sent_part(W, st, summed(W, m, st, msgs), parts[W.name]) for W in RINGS if (m := [r for r in recs if r.ring.fam == W.fam])})
