"""The dealer, the network, the coordinator and the outsiders of Yedoma with no state (Tables A and E of proofs/exact-stateless.md)."""
from _yedoma_stateless_holder import *

MET = set()
def net_of(seed, drop): n = Net(seed, drop); n.met = MET; return n
Run.met = MET
def profile(size="small", N=4, f=1, form="no state", **more):
    v = VERSION[size]; short = dict(page=v["page"] // 2)
    return dict(form=form, size=size, N=N, f=f, contexts=(b"", b"seed"), versions={"one": v, "two": v, "pages": v | short, "void": v | dict(digits=(v["digits"][0] - 1, 1))} | {"omega %d" % x: v | dict(omega=x) for x in more.get("bounds", ())})


class World:
    """Holders on one deal. bad names the corrupt holders. Keys and bytes are the same in all plays, so that nodes serve again."""
    def __init__(w, net, size="small", bad=(1,), cheat=None, take=True, **more):
        w.net, w.p, w.bad, w.silent, w.tamper, w.count = net, profile(size, **more), bad, lambda j, body: False, None, 0
        w.all = tuple(range(1, w.p["N"] + 1)); w.good = [j for j in w.all if j not in bad]; w.sk, w.dealer = net.pair("sig"); keys = {j: net.pair("sig") for j in w.all}; w.vk = {j: x[1] for j, x in keys.items()}
        net.sks[flow(32, "sig", b"dealer")] = b"dealer"; w.sk, w.dealer = b"dealer", flow(32, "sig", b"dealer")
        w.h = {j: Holder(net, j, j in bad, w.p, {w.dealer}, keys[j][0], cheat if j in bad else None) for j in w.all}
        w.deals = w.deal(0); w.kid = w.hand(w.deals) if take else None; w.pub = Public(size, w.deals[1]["rho"], w.deals[1]["t"])
    def deal(w, seed, key=None, pr=None):
        """The strings of one deal. key copies a public key, with false points."""
        pr = pr or w.p; rng, z, f, hs = np.random.default_rng(seed), SIZES[pr["size"]], pr["f"], tuple(range(1, pr["N"] + 1))
        s1, s2, rho = rng.integers(-4, 5, (z.l, z.n)), rng.integers(-4, 5, (z.k, z.n)), rng.bytes(32); t = (Public(pr["size"], rho, s2 % Q).mv(s1) + s2) % Q
        if seed == 0: w.s1, w.s2 = s1, s2
        w.net.met.add("each sharing apart"); one = "each sharing apart" in w.net.drop; co = {x.shape: [rng.integers(0, Q, x.shape) for _ in range(f)] for x in (s1, s2)}
        def share(m, x): c = co[x.shape] if one else [rng.integers(0, m, x.shape) for _ in range(f)]; return {j: (x + sum(a % m * j**(i + 1) for i, a in enumerate(c))) % m for j in (0,) + hs}
        parts = dict(q1=share(Q, s1), q2=share(Q, s2), p1=share(p, s1), p2=share(p, s2)); seeds = {V: rng.bytes(32) for V in combinations(hs, f)}; pairs = {x: rng.bytes(32) for x in combinations(hs, 2)}; salt = rng.bytes(64)
        rho, t = key or (rho, t)
        return {j: dict(profile=pr, number=j, salt=salt, rho=rho, t=t, seed={V: k for V, k in seeds.items() if j not in V}, pairs={a + b - j: k for (a, b), k in pairs.items() if j in (a, b)}, key={a: x[j] for a, x in parts.items()}) for j in (0,) + hs}
    def hand(w, deals, sk=None, to=None, tag=b"", **more):
        sk = sk or w.sk; got = {j: w.h[j].take(link=flow(32, "sig", sk), sig=w.net.sign(sk, "deal", j, flat(deals[j] | more)), deal=deals[j] | more, bytes=H("bytes", j, deals[j]["salt"], tag)) for j in to or w.all}
        return None if None in [got[j] for j in got if j in w.good] else next(iter(got.values()))
    def approve(w, M, to=None, version="one", release=True, kid=None): [w.h[j].approve(kid=kid or w.kid, version=version, M=M, release=release) for j in (w.all if to is None else to)]; return w
    def send(w, j, **req):
        w.count += 1
        if w.count > w.__dict__.get("limit", 10**9): raise TimeoutError
        if w.silent(j, req["body"]): return "late"
        out = w.h[j].ask(**req); return w.tamper(j, req, out) if w.tamper else out
    def truth(w, version="one", deals=None, kid=None):
        """A process at the point 0, which reads true values."""
        d = (deals or w.deals)[0]; k = Store(0, kid or w.kid, d["profile"], w.pub, d["seed"], {}, Box(**d["key"]), b""); return Run(k, d["profile"]["versions"][version] | dict(name=version), frozenset(w.net.drop & FORMING), b"", "truth")
    def nonce(w, M, a, version="one"):
        r, u = w.truth(version), w.pub; x = r.draw(P, fixed(r, u.mu(M), "nonce", a), r.ver["lines"]) + 8191; x = x[x >> 20 > 0][:u.ny]
        return (x % 2**20 - G1 + 1).reshape(u.z.l, -1) if len(x) == u.ny else None
    def attempt(w, M, a, version="one"):
        """The standard's pass on values."""
        u, y = w.pub, w.nonce(M, a, version)
        if y is None: return Box(end="lines")
        v = u.mv(y); w1 = high_bits(v); ct = challenge(u.mu(M), w1); c = u.ball(ct); z, r = y + centre(turn(c, w.s1, Q)), (v - turn(c, w.s2, Q)) % Q; h = high_bits(r + turn(c, u.t0, Q)) != high_bits(r)
        x, U_ = ((Q - 1) // 2 - 16 * v).ravel() % Q, y.ravel() + G1 - 1; near = np.nonzero((x <= 8191) | (x >= Q - 8193))[0], np.nonzero((U_ < 512) | (U_ >= 2**20 - 512))[0]
        end = ("slots" if len(near[0]) > u.z.J["w"] or len(near[1]) > u.z.J["y"] or (x == Q - 1).any() else "low" if abs(centre(r - G * high_bits(r))).max() >= G2 - BETA else "z" if abs(z).max() >= G1 - BETA
               else "count" if h.sum() > w.p["versions"][version]["omega"] else "sign")
        return Box(end=end, y=y, c=c, w1=w1.ravel(), z=z, hints=int(h.sum()), near=near, u=((x - w1.ravel()) * pow(16, -1, Q) + turn(c, w.s2, Q).ravel()) % Q, sig=u.encode(ct, z, h) if end in ("sign", "count") and h.sum() <= u.z.room else None)
    def ends(w, M, version="one"):
        out = []
        while not out or out[-1] != "sign": out.append(w.attempt(M, len(out), version).end)
        return out
    def stock(w, M, version="one"): return w.attempt(M, len(w.ends(M, version)) - 1, version).sig
    def second(w, sig, M, version="one"): return bool(sig) and w.pub.verify(sig, M) and sig != w.stock(M, version)


class Taker(Party):
    """Whoever uses or publishes a key (row 10), and a reader of the seed (row 87)."""
    def __init__(s, w): super().__init__(w.net, "taker"); s.vk, s.p, s.dealer, s.question = w.vk, w.p, w.dealer, s.fresh()
    @step("pk", "reports")
    def take(s, pk, reports):
        good = [x["report"] for x in reports if s.net.valid(s.vk.get(x["report"]["number"]), x["sig"], "report", flat(x["report"])) or not s.keeps("authentic reports")]; who = [r["number"] for r in good]
        s.need(all_N_reports=len(set(who) if s.keeps("each report once") else who) >= s.p["N"], fresh_question=all(r["question"] == s.question for r in good), one_kid_in_reports=len({r["kid"] for r in good}) == 1,
               tr_in_reports=all(r["tr"] == hashlib.shake_256(pk).digest(64) for r in good), profile_in_reports=all(r["profile"] == s.p for r in good), dealer_in_reports=all(r["dealer"] == s.dealer for r in good))
        return True
    def seed(s, pub, r, sig, M=None):
        M = formatted(r, b"seed") if M is None or s.keeps("context of the seed") and M[0] == 0 or s.keeps("pure form of the seed") and M[0] else M
        return H("seed", sig) if pub.verify(sig, M, s.keeps("strict decoder")) else None


class Chief(Party):
    """A member that coordinates. It reads its own store and the answers. A play may change replies (move) and stop (until)."""
    def __init__(o, w, me=1, version="one", kid=None, seed=0, order=None, calm=False, move=None):
        super().__init__(w.net, "chief", False); o.w, o.me, o.version, o.kid, o.order, o.calm, o.move, o.seed = w, me, version, kid or w.kid, order or w.all, calm, move, seed
        o.h, o.f, o.named, o.owes, o.debts, o.facts, o.told, o.log, o.seen, o.numbers, o.stops, o.extra, o.cook, o.open = w.h[me], w.p["f"], set(), set(), {}, {}, {}, [], {}, {}, 0, {}, {}, {}
    def own(o, body={}):
        """Its own holder, for values that it forms."""
        h = o.h; h.k, h.version, h.body, h.cookies, h.words = h.stores[o.kid], o.version, body, {}, []; h.ver, h.drop = h.k.profile["versions"][o.version] | dict(name=o.version), frozenset(o.net.drop & FORMING)
        h.m = dict(views={}, known=set(), facts={}); return h
    def number(o, rule): o.numbers[rule] = o.numbers.get(rule, 0) + o.keeps(rule); return H("fresh", o.seed, rule, max(o.numbers[rule], 1), size=8)
    def blame(o, j, why): o.named.add(j); o.log.append((j, why))
    def free(o, lists=None): return [j for j in o.order if j not in o.named and (j not in o.owes or not o.keeps("free parties in lists" if lists else "free parties in replies")) and j not in o.debts.get(lists, ())]
    def able(o, lists=None): return len([j for j in o.free(lists) if o.keeps("a debt counts for its set only") or not any(j in d for d in o.debts.values())]) > 2 * o.f
    def leave(o, key, who):
        """Leaves or drops the sessions on this set whose leaders owe their dealing."""
        for d in [d for d in o.debts.get(key, ()) if d in who]: o.debts[key].pop(d) if o.keeps("a debt ends with its session") else o.debts[key].update({d: None})
    def formed(o, j, good):
        """A value of another form is passed over, and its sender is named."""
        if not good and o.keeps("a name for another form"): o.blame(j, "form")
        return good
    def raw(o, j, body):
        h = o.own(); d = asked(o.kid, o.version, o.me, body); a = o.w.send(j, kid=o.kid, version=o.version, sender=o.me, tag=h.tag(o.me, j, "request", d), body=body)
        if a in (None, "late"): return a
        if o.keeps("tag of an answer") and a["tag"] != o.own().tag(j, o.me, "answer", d, a["ans"]): return "late"
        return a["ans"]
    def ask(o, j, S, step_, n=None, **more):
        """One request on the first n entries of the view, with what the party needs. Gives the answer, or None."""
        if j in o.__dict__.setdefault("shut", set()): return None
        body = dict(step=step_, **more) | o.extra
        if S: n = len(S.view) if n is None else n; gs = [x.g for x in S.nodes[:n + 1]]; body["know"] = [(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g in gs] + body.get("know", [])
        if mine := [dict(kind=k, mu=mu, at=at, proof=dict(cookie=c[j]) if j in c else dict(tags=o.vouch(k, mu, at, j)), **({"values": o.told[k, mu, at]} if (k, mu, at) in o.told else {})) for (k, mu, at), c in list(o.facts.items()) if step_ != "vouch" and mu in (S.mus if S else [o.mu])]: body["facts"] = mine + body.get("facts", [])
        if S and (j, S.g0) in o.open: body.setdefault("session", o.open[j, S.g0])
        i = min(S.at.get(j, -1), n) if S else -1; a = o.raw(j, body | ({} if not S else dict(at=gs[i], view=S.view[i:n]) if i >= 0 else dict(head=S.head, view=S.view[:n])))
        if a not in (None, "late") and "lack" in a["words"] and i >= 0: a = o.raw(j, body | dict(head=S.head, view=S.view[:n]))
        if a == "late": return None
        if (a is None or "lack" in a["words"]) and not o.keeps("words name nobody"): o.blame(j, "word")
        if a is None and not o.keeps("asks again after a word"): o.shut.add(j)
        if a is None: return None
        if S: S.at[j] = n
        for x, c in a["cookies"].items():
            if x == "session": o.open[j, S.g0] = c
            elif type(x) is tuple: o.facts.setdefault(x, {})[j] = c
            elif S and (m := S.nodes[n].marks.get(x)): o.cook[j, x, m.g] = c
            elif not S: o.cook[j, x, None] = c
        return a
    def vouch(o, kind, mu, at, j):
        out = []
        for v, c in list(o.facts[kind, mu, at].items()):
            if v not in o.named and (a := o.raw(v, dict(step="vouch", args=dict(kind=kind, mu=mu, at=at, to=[j]), facts=[dict(kind=kind, mu=mu, at=at, proof=dict(cookie=c), **({"values": o.told[kind, mu, at]} if (kind, mu, at) in o.told else {}))]))) not in (None, "late") and a["out"]: out.append((v, a["out"].get(j)))
        return out
    def teach(o, S, name, n):
        """Relays tags of those that know a pass or an acceptance."""
        g = S.nodes[n].marks[name].g; know = [v for v in o.w.all if (v, name, g) in o.cook and v not in o.named]
        for j in set(o.w.all) - set(know) - o.named:
            tags = [(v, a["out"][j]) for v in know if (a := o.ask(v, S, "tags", n, args=dict(name=name, to=[j]))) and a["out"] and j in a["out"]]
            o.ask(j, S, "tags", n, args=dict(name=name, to=[]), know=[(name, dict(tags=tags))])
    def start(o, msgs, lead=None, **more):
        key = frozenset(x[0] for x in msgs); head = dict(msgs=msgs, list=(lead or o.free(key)[0],), kappa=1, number=o.number("a new free number")) | more; h = o.own(); root = h.session(head)
        return Box(head=head, key=key, view=[], nodes=[root], g0=root.head[1], mus=root.head[2], at={}, used={}, done=set(), mark=0, points=False)
    def push(o, S, e): S.nodes.append(o.own().walk(S.nodes[-1], [e], S.nodes[0].head)); S.view.append(e)
    def back(o, S, n): S.view, S.nodes = S.view[:n], S.nodes[:n + 1]; S.at = {j: min(i, n) for j, i in S.at.items()}; S.done = {x for x in S.done if x in S.nodes[-1].marks}
    def decode(o, ring, got, at=0, extra={}):
        """The value that 2f + 1 points fit, and the senders that are off."""
        pts, size = got | extra, 2 * o.f + 1 if o.keeps("decoding on 2f + 1") else o.f + 1
        for T in combinations(pts, size):
            if set(extra) <= set(T) and fit(ring, sub := {j: pts[j] for j in T}, o.f): first = dict(list(sub.items())[:o.f + 1]); return through(ring, first, at), [j for j in got if not (through(ring, first, j) == got[j]).all()]
        return None, []
    def least(o, node): return 2 * o.f + 1
    def collect(o, node, asks, used, points=False):
        """The reply to a round, or None if too few have answered."""
        got, reply = {}, {}
        for j in [v for v in o.order if v not in o.named] if points else o.free():
            if not (a := asks(j)) or a["out"] is None: continue
            m = a["out"]; size = lambda b: (B, -(-b.n // 5), 32) if b.ring is B else (b.ring, b.n)
            if Chief.formed(o, j, isinstance(m, dict) and set(m) == {b.name for b in node.places} and all(SE.fits(m[b.name], *size(b)) for b in node.places)): got[j] = m
        for b in node.places:
            use = list(got)[:o.f + 1 if b.kind == "bare" else 2 * o.f + 1]
            if len(got) < o.least(node): return None
            if points and b.kind == "bare":
                e, off = o.decode(b.ring, {j: m[b.name] for j, m in got.items()}); [o.blame(j, "point") for j in off]
                if e is None: return None
            else: e = through(b.ring, {j: got[j][b.name] for j in use}, 0)
            reply[b.name] = unbundle(e, b.n) if b.ring is B else e; o.seen[b.name] = reply[b.name].copy()
            for j in use: used.setdefault(j, {})[node.run.tag, node.r + 1, b.name] = got[j][b.name]
        if o.move: o.move(reply)
        return reply
    def tested(o, sent, test):
        """Sends points with their tags to all. Gives those that pass."""
        sent = {j: x for j, x in sent.items() if o.formed(j, good := isinstance(x, dict) and set(x) == {"values", "tags"} and isinstance(x["values"], dict) and whole(x["values"], set(x["values"]) & set(RING))) and good}
        return [v for v in o.w.all if v not in o.named and (a := test(v, [(j, x["values"], x["tags"].get(v)) for j, x in sent.items() if j != v])) and "pass" in a["words"]]
    def outs(o, ask): return {j: a["out"] for j in o.w.all if j not in o.named and (a := ask(j)) and a["out"] is not None}
    def folds(o, S, name, n, num_=None):
        """A check by folds on the first n entries. Gives its request and the entries of (E4), or None."""
        c = dict(name=name, n=num_ or o.number("a new number for a check"), kind="folds", view=[]); h = o.own(o.extra); h.node, h.g0 = S.nodes[n], S.g0; node = h.chain(c)[1]
        while node.step == "round":
            if (e := o.collect(node, lambda j: o.ask(j, S, "check", n, check=c), S.used)) is None: return None
            c = c | dict(view=c["view"] + [e]); node = o.own().walk(node, [e], None)
        return c, node, o.outs(lambda j: o.ask(j, S, "check", n, check=c))
    def check(o, S, name):
        """True if the check may be relied on, False after a stop, None if it waits or the session is left."""
        n = len(S.view)
        if o.calm:
            c = dict(name=name, n=o.number("a new number for a check"), kind="all", view=[]); sent = o.outs(lambda j: o.ask(j, S, "check", check=c))
            return len(o.tested(sent, lambda v, got: o.ask(v, S, "none", tests=[dict(kind="check", check=c, got=got)]))) == len(o.w.all) or None
        if (x := o.folds(S, name, n)) is None: return None
        c, node, ends = x; to = lambda v: [(j, e[v]) for j, e in ends.items() if j != v and isinstance(e, dict) and v in e]
        h = o.own(dict(know=[(x, dict(cookie=k)) for (v, x, g), k in o.cook.items() if v == o.me]) | o.extra); h.node, h.g0 = S.nodes[n], S.g0
        try: mine = h.verdict(c, to(o.me))[1] if o.keeps("own Wv") else True
        except Lack: mine = True
        words = {v: a["words"] for v in o.w.all if v not in o.named and (a := o.ask(v, S, "none", tests=[dict(kind="check", check=c, got=to(v))]))}; o.words = words
        if not o.keeps("reports on the open check"): words = o.__dict__.setdefault("old", {}) | {v: x for v, x in words.items() if "report" in x}; o.old = words
        reports = sum("report" in x for v, x in words.items() if v != o.me or o.keeps("own Wv"))
        if (mine is False or reports >= (o.f + 1 if o.keeps("f + 1 reports") else 1)) and not o.move:
            if node.g in o.__dict__.setdefault("stopped", set()): return None
            o.stopped.add(node.g); o.stop(S, c, node); return False
        o.teach(S, name, n); return sum((v, name, S.nodes[n].marks[name].g) in o.cook for v in o.w.all) > 2 * o.f or None
    def stop(o, S, c, node):
        o.stops += 1
        if o.stops > o.__dict__.get("cap", 99): raise TimeoutError
        used, n = S.used, len(S.view); o.log.append((c["name"], "stop")); recs = {r.name: r for r in S.nodes[n].marks[c["name"]].sent + node.sent}
        def judge(j, got, words, at, extra):
            got = {v: x for v, x in got.items() if "report" not in words.get(v, ())}      # a holder counts once
            reports, zero = sum("report" in x for x in words.values()), o.keeps("the value 0 in an account"); val = {a: o.decode(RING[a], {v: x[a] for v, x in got.items()}, at, extra(a) if zero else {})[0] for a in set().union(*got.values())} if got else {}
            if reports >= (o.f + 1 if o.keeps("f + 1 reports to name") else 1): o.blame(j, "reports")
            elif val and all(x is not None and not (zero and x.any()) for x in val.values()): o.owes.discard(j)
            elif any(fit(RING[a], T := {v: got[v][a] for v in U_}, o.f) and through(RING[a], dict(list(T.items())[:o.f + 1]), at).any() for a in val for U_ in combinations(got, 2 * o.f + 1 - reports * o.keeps("reports and points add up"))): o.blame(j, "account")
        for key in list(o.debts): o.leave(key, set(used) | set(S.head["list"]))
        if c["name"] == "check A" and (d := S.head["list"][0]) not in o.named and o.keeps("account of the dealer"):
            o.owes.add(d); msg = S.view[0]["dealing"][0]
            if (a := o.ask(d, S, "own", 0)) and a["out"]:
                ans = {v: x for v in o.w.all if v != d and v not in o.named and (x := o.ask(v, S, "row", 0, args=dict(d=d, message=msg, tag=a["out"]["tags"].get(v))))}
                judge(d, {v: x["out"] for v, x in ans.items() if whole(x["out"], RING)} | ({d: a["out"]["points"]} if whole(a["out"]["points"], RING) else {}), {v: x["words"] for v, x in ans.items()}, 0, lambda a: {})
                S.at = {}
        owed = set(o.owes)
        for again, (j, msgs) in [(x, y) for x in (0, 1) for y in used.items()]:      # an open account is asked once more
            if j in o.named or j in owed or again and j not in o.owes or not (names := [x for x in msgs if x in recs]): continue
            o.owes.add(j)
            if not (a := o.ask(j, S, "prove", check=c, args=dict(names=names))) or not a["out"]: continue
            if not o.keeps("elements that were used"): msgs = a["out"]["elements"]
            try: sm = summary(j, S.g0, node.g, statement(j, S.g0, node.g, names, msgs), names, [recs[x] for x in names], msgs, a["out"]["parts"])
            except (ValueError, KeyError, IndexError): Chief.formed(o, j, False); continue
            ans = {v: x for v in o.w.all if v != j and v not in o.named and (x := o.ask(v, S, "hold", check=c, args=dict(summary=sm, tag=a["out"]["tags"].get(v))))}
            judge(j, {v: x["out"] for v, x in ans.items() if whole(x["out"], sm["rings"])}, {v: x["words"] for v, x in ans.items()}, j, lambda a: {j: RING[a].zero(1)})
    def run(o, S, until=lambda S: False):
        """Drives a session. Gives end, void, list (a new list is due), left or waits."""
        while not until(S):
            node = S.nodes[-1]; due = [x for x, m in node.marks.items() if x not in S.done and (x in node.need or node.step != "round" or len(S.view) > 1 and m.g != node.g)]
            if due:
                x = due[0]
                if x.startswith("test"):
                    sent = o.outs(lambda j: o.ask(j, S, "point", args=dict(name=x))); ok = o.tested(sent, lambda v, got: o.ask(v, S, "none", tests=[dict(kind="open", name=x, got=got)]))
                    if len(ok) <= 2 * o.f:
                        if S.points or o.move or o.calm: return "left" if o.calm else "waits"
                        o.back(S, next(i for i, y in enumerate(S.nodes) if x in y.marks) - 1); S.points = True; continue
                    o.teach(S, x, len(S.view)); S.done.add(x); S.points = False; o.ask_facts(S); continue
                ok = o.check(S, x)
                if ok is None: return "left" if o.calm else "waits"
                if ok: S.done.add(x); S.mark = next(i for i, y in enumerate(S.nodes) if x in y.marks); S.used = {j: {k: m for k, m in u.items() if k[0] == "session" and k[1] > S.nodes[S.mark].r} for j, u in S.used.items()}; o.ask_facts(S); continue
                if x == "check A" or not o.able(): return "list" if o.able() else "waits"
                o.back(S, S.mark if o.keeps("back to the last check") else next(i for i, y in enumerate(S.nodes) if x in y.marks)); S.used = {}; S.done = {y for y in S.done if S.nodes[-1].marks[y].g in [z.g for z in S.nodes[:S.mark + 1]]}; continue
            if node.step != "round" and node.step != "deal": return node.out or ("end" if all(o.has(*x[0]) for x in node.facts) else "left" if o.calm else "waits")
            if node.step == "deal":
                d = S.head["list"][0]; a = o.ask(d, S, "deal")
                if not a or a["out"] is None: o.debts.setdefault(S.key, {})[d] = S; return "left" if o.calm else "list"
                e = dict(dealing=[a["out"]]); o.seen["dealing"] = a["out"]
                if o.move: o.move(e)
                try: o.push(S, e)
                except Refused: Chief.formed(o, d, False); return "list"
            else:
                if (e := o.collect(node, lambda j: o.ask(j, S, "round"), S.used, S.points)) is None: return "left" if o.calm else "waits"
                o.push(S, e)
        return "until"
    def ask_facts(o, S):
        if not S.nodes[-1].facts: return
        for (kind, mu, *at), val, _ in S.nodes[-1].facts:
            if val: o.told[kind, mu, tuple(at)] = val
        for j in o.w.all:
            if j not in o.named: o.ask(j, S, "facts")
    def opened(o, name, args, size=None):
        """A tested opening of step 7."""
        for points in (False, True):
            got = {j: x for j, x in o.outs(lambda j: o.ask(j, None, name, args=args)).items() if (points or j in o.free()) and o.formed(j, SE.fits(x, P, size or o.w.pub.nw))}
            if len(got) <= (2 if points else 1) * o.f or len({np.shape(x) for x in got.values()}) > 1: return None
            e, off = o.decode(P, got) if points else (through(P, dict(list(got.items())[:o.f + 1]), 0), []); [o.blame(j, "point") for j in off]
            if e is None: return None
            o.seen[name] = e.copy(); r = {name: e}; o.move and o.move(r); e = r[name]; a = args | dict(name=name, e=e); a.pop("places", 0); know = lambda j: [(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None]
            sent = o.outs(lambda j: o.ask(j, None, "end", args=a, know=know(j)))
            if len(o.tested(sent, lambda v, got: o.ask(v, None, "none", tests=[dict(kind="last", got=got, **a)], know=know(v)))) > 2 * o.f: return e
    def last(o, M, a, **more):
        """Steps 7 and 8. Gives the signature, count, or None."""
        o.mu, u = more.get("mu") or o.w.pub.mu(M), o.w.pub; args = dict(M=M, a=a) | more; o.cook = {k: c for k, c in o.cook.items() if k[2] is not None}; ask = o.ask
        o.ask = lambda j, S, s_, n=None, **m: ask(j, S, s_, n, **(m | dict(know=[(x, dict(cookie=c)) for (v, x, g), c in o.cook.items() if v == j and g is None])))
        try:
            if (V := o.opened("low", args)) is None: return None
            w1 = o.told["passed", o.mu, (a,)][1]; ct = challenge(o.mu, w1); sure, doubt, e = u.count(V, u.ball(ct), w1); args = args | dict(V=V); omega, count = o.own().ver["omega"], sure.sum()
            if count <= omega < (sure | doubt).sum():
                if (band := o.opened("band", args, int(doubt.sum()))) is None: return None
                at = np.nonzero(doubt)[0]; args["band"] = band; count += hints(V[at] - band, e[at], w1[at]).sum()
            if count > omega: o.outs(lambda j: o.ask(j, None, "count", args=args)); return "count" if o.has("count", o.mu, a) else None
            return o.release(M, ct, w1, args)
        finally: del o.ask
    def release(o, M, ct, w1, args):
        got = {j: x for j, x in o.outs(lambda j: o.ask(j, None, "release", args=args)).items() if o.formed(j, good := SE.fits(x, P, o.w.pub.ny)) and good}; first = [j for j in o.free() if j in got][:o.f + 1]
        if len(first) <= o.f: return None
        sig = o.w.pub.combine(ct, w1, through(P, {j: got[j] for j in first}, 0))
        if not o.keeps("Verify") or o.w.pub.verify(sig, M): return sig
        z, off = o.decode(P, got); [o.blame(j, "point") for j in off]; return z is not None and o.w.pub.combine(ct, w1, z)
    def stands(o): return 2 * o.f if o.keeps("a fact stands at 2f + 1 cookies") else o.f
    def has(o, kind, mu, *at): return len(o.facts.get((kind, mu, at), ())) > o.stands()
    def wants(o, M, k):
        """The signature, or the part of a session that M needs, or None."""
        mu, u = o.w.pub.mu(M), o.w.pub; has = lambda kind, *at: o.has(kind, mu, *at)
        while True:
            a = next(a for a in range(256) if not has("refused", a) and not has("count", a)); n = sum(has("count", b) for b in range(a)); g = next(g for g in range(256) if not has("gate", n, g))
            full = sum(len(o.told["gate", mu, (n, i)][0]) for i in range(g)) >= u.nw
            if not (has("passed", a) and full): return (M, tuple(range(a, a + k)), None if full else (n, g))
            if (out := o.last(M, a)) != "count": return out
    def sign(o, msgs, k=1, tries=12):
        """Serves messages together, and one by one after a timer. Gives their signatures."""
        out, groups = {}, [list(msgs)]
        while groups and tries:
            group = groups.pop(0); want = {M: o.wants(M, k) for M in group}; out |= {M: x for M, x in want.items() if type(x) is bytes}; todo = [x for x in want.values() if type(x) is tuple]; tries -= 1
            if lost := [M for M, x in want.items() if type(x) not in (bytes, tuple)]: groups.append(lost)      # steps 7 and 8 are asked again
            if not todo: continue
            key = frozenset(x[0] for x in todo)
            for d, S in list(o.debts.get(key, {}).items()) if not o.able(key) else ():      # a timer fires, and it asks again
                if S and (a := o.ask(d, S, "deal", 0)) and a["out"] is not None: del o.debts[key][d]
            if not o.able(key) and (len(todo) == 1 or not o.keeps("one by one after a timer")): groups.insert(len(groups) * o.keeps("no message waits for another"), [x[0] for x in todo]); continue
            end = "waits" if not o.able(key) else o.run(o.start(todo)); o.log.append(("session", end)); left = [x[0] for x in todo]
            if end == "left": o.calm = False; o.leave(key, o.w.all)
            if end == "waits" and len(left) > 1 and o.keeps("one by one after a timer"): groups += [[M] for M in left]; o.leave(key, o.w.all)
            elif end == "waits" and o.keeps("no message waits for another"): groups.append(left)
            else: groups.insert(0, left)
        return out
