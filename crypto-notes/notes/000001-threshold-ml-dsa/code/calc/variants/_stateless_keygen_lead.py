"""Committees, the steps of a lying coordinator and the honest coordinator for stateless_keygen_toy.py."""
from _stateless_keygen_place import *


def ask(p, what, **m): return p.net.show(getattr(p, what)(**m))      # the network sees each reply
def sigs(d): return [(("new", k), v) for k, v in d.items() if v]
def bare(h): return {k: v for k, v in h.items() if k != "keys"}


class Com:
    """The places of one purpose, with calls that a coordinator may make in any order."""

    def __init__(K, net, N, f, C=(), old=None, ver=1, pts=None, machines={}, twin={}, change={}, named=2):
        K.net, K.N, K.f, K.C, K.old, K.all = net, N, f, set(C), old, list(range(1, N + 1))
        K.good = [k for k in K.all if k not in K.C]
        K.P = {k: Place(net, k in K.C, machines.get(k)) for k in K.all}
        for k, l in twin.items():      # place k carries the identity key of place l
            K.P[k].vk, K.P[k].disk["sk"] = K.P[l].vk, K.P[l].disk["sk"]
        K.leads = [net.pair("sig") for _ in range(2)]
        K.p = dict(task=net.rng.bytes(8), new=[((pts or K.all)[k - 1], K.P[k].vk) for k in K.all], f=f, ver=ver)
        if old:
            fin = old.P[old.good[0]].disk["final"]
            K.p.update(old=old.p["new"], fo=old.p["f"], kd=fin["kd"], rho=fin["rho"], t=fin["t"])
        K.p.update(change)
        K.pid = H(K.p)
        net.purposes[K.pid] = K.p
        joined = [k for k in K.all if K.P[k].join(p=K.p, k=k)]
        K.ok = joined == K.all
        [K.P[k].appoint(lead=vk) for k in joined for _, vk in K.leads[:named]]
        K.h, K.items, K.head, K.moves = {}, {k: [] for k in K.all}, {}, {k: [] for k in K.all}

    def x(K, k): return K.p["new"][k - 1][0]
    def lst(K, who): return [K.head[i] for i in sorted(who)]
    def hash(K, lst): return digest(K.pid, lst)
    def approve(K, who=None): return all([K.old.P[i].approve(p=K.p, leads=[vk for _, vk in K.leads]) for i in who or K.old.all])

    def greet(K, who=None):
        """Hellos of these places, and deals of all places to them and from them."""
        for j in who or K.all:
            K.h[j] = ask(K.P[j], "hello")
        for i in K.h:
            for j in K.h:
                if i != j and (who is None or i in who or j in who):
                    m = ask(K.P[i], "deal", hello=bare(K.h[j]), ek=K.h[j]["keys"]["new", i])
                    K.head[i] = K.head.get(i) or m["head"]
                    K.items[j].append(m)
        return K

    def each(K, what, who, **m): return {k: ask(K.P[k], what, items=K.items[k], **m) for k in who}
    def accepts(K, lst, who): return {k: (v or {}).get("sig") for k, v in K.each("accept", who, lst=lst).items()}
    def cert(K, lst, acc, lead=0): return dict(accepts=sigs(acc), lead=K.leads[lead][1], sig=K.net.sign(K.leads[lead][0], K.pid, "certificate", K.hash(lst)))
    def commits(K, lst, who, lead=0): return sigs(K.each("commit", who, lst=lst, cert=K.cert(lst, K.accepts(lst, K.all), lead)))

    def forward(K, lst, j, who):
        K.items[j] += [m for i in who if i != j for m in [ask(K.P[i], "forward", lst=lst, items=K.items[i], hello=bare(K.h[j]), ek=K.h[j]["keys"]["new", i])] if m]

    def call(K, what, who, r, extra={}): return {k: v for k in who for v in [ask(K.P[k], what, r=dict(r, items=K.items[k], **extra.get(k, {})))] if v is not None}
    def pts(K, d): return [(K.x(k), v) for k, v in d.items()]

    def opening(K, got, f=None):
        """For each place, f vectors of other places and all tags for it, and the value that the first f + 1 vectors give."""
        f = K.f if f is None else f
        return {k: dict(vectors=[(("new", i), m["v"]) for i, m in got.items() if i != k][:f], tags=[(("new", i), m["tags"]["new", k]) for i, m in got.items() if ("new", k) in m["tags"]]) for k in K.all}, \
            K.net.read(K.pts({i: m["v"] for i, m in got.items()})[:f + 1], 0) if len(got) > f else None

    def products(K, lst, x, who, extra={}, shift=0):
        """Step 7 and its check. Gives the request, and the fields for each place."""
        r, w = dict(lst=lst, x=x), 2 * K.f + 1
        for what, o in (("one", "o1"), ("two", "o2")):
            got = K.call(what, who, r, extra)
            if len(got) < w:
                return None, None
            r[o] = (K.net.read(K.pts(got)[:w], 0) + (shift if o == "o1" else 0)) % Q
        ends = K.call("ends", who, r, extra)
        return r, {k: dict(extra.get(k, {}), ends={("new", i): m["new", k] for i, m in ends.items() if ("new", k) in m}) for k in K.all}

    def make(K, lst, commits, x=0, who=None, extra={}, upto="final", shift=0):
        """Part B at one index. Gives what opened, cookies and final signatures."""
        who, out = who or K.all, dict(x=x)
        r, e = K.products(lst, x, who, extra, shift)
        if r is None:
            return out
        r["commits"] = commits
        o, out["o3"] = K.opening(K.call("cubes", who, r, e))
        out.update(r=r, e=e)
        if out["o3"] is None or upto == "cubes":
            return out
        e = {k: dict(e[k], o3=o[k]) for k in K.all}
        got = K.call("key", who, r, e)
        out["cookies"] = {k: dict(cookie=m["cookie"]) for k, m in got.items() if "cookie" in m}
        o, out["t"] = K.opening({k: m for k, m in got.items() if "v" in m})
        if out["t"] is None or upto == "key":
            return out
        out.update(finals=K.call("final", who, r, {k: dict(e[k], o4=o[k]) for k in K.all}), o=[r["o1"], r["o2"], out["o3"], out["t"]])
        return out

    def send(K, to=None, who=None):
        for j in to or K.all:
            K.moves[j] += [m for i in who or K.old.all for m in [ask(K.old.P[i], "send", pid=K.pid, hello=bare(K.h[j]), ek=K.h[j]["keys"]["old", i])] if m]

    def move(K, lst, commits, who=None, settle=None):
        """R2 and R3. Gives the vectors, the opened value and final signatures."""
        r, e = dict(lst=lst, commits=commits), {k: dict(moves=K.moves[k]) for k in K.all}
        got = K.call("offset", who or K.all, r, e)
        o, d = K.opening(got)
        return got, d, K.call("settle", who or K.all if settle is None else settle, r, {k: dict(e[k], o=o[k]) for k in K.all}) if d is not None else {}

    def finals(K, kd, who=None): return [(("new", k), kd, K.P[k].sign("final", kd)) for k in who or K.C]      # signatures of cheaters
    def stored(K): return {k: K.P[k].disk["final"] for k in K.good if "final" in K.P[k].disk}
    def gives(K): return [same(K.net.read([(K.x(k), v["share"]) for k, v in S], 0), K.net.key) for S in combinations(K.stored().items(), K.f + 1) if len({K.x(k) for k, _ in S}) > K.f]
    def true(K): return bool(K.gives()) and all(K.gives())      # each f + 1 stored shares of honest places give the key
    def retire(K, kd, finals): return [i for i in K.old.good if K.old.P[i].erase(pid=K.pid, kd=kd, finals=finals)]


def born(net, N, f, C=(), **kw):
    """A committee with a key. Where values are forms, part B is ideal: the key is a sharing from the seeds plus a public value."""
    K = Com(net, N, f, C, **kw).greet()
    K.list = K.lst(K.all[:f + 1])
    K.sigs = K.commits(K.list, K.all)
    if not net.forms_on:
        x, extra = 0, {}
        while "finals" not in (run := K.make(K.list, K.sigs, x, extra=extra)):
            x, extra = x + 1, run["cookies"]
        K.run, net.key = run, net.read([(K.x(k), v["share"]) for k, v in K.stored().items()][:f + 1], 0)
        return K
    net.key, kd0 = net.secret(net.width), H("kd0", K.pid, K.hash(K.list))
    gap = net.show(net.key - net.rand(K.p, net.truth(K.p, K.list), 0, net.width, "key", kd0))
    for k, p in K.P.items():
        L, _, held, seeds = p.holds(K.list, K.items[k])
        p.bind(L, K.list, held, K.sigs, True)
        p.disk["final"] = dict(kd=H(kd0, gap), rho=H("rho", kd0), t=H("t", kd0), share=net.rand(K.p, seeds, K.x(k), net.width, "key", kd0) + gap)
    return K


def falls(*Ks, part=False):
    """The cheaters are read, and the view fixes the key, or one sum on it."""
    [K.P[c].read() for K in Ks for c in K.C]
    n = Ks[0].net
    n.sums.append(n.fixes())
    return n.sums[-1] >= (1 if part else n.width)


class Lead(Party):
    """An honest coordinator. A request with no reply stays open. A place may be mute or late at some steps, or restart once when a step reaches it.
    A round is one pass over all steps. Its requests carry cookies, and no transcript of a lower index. It asks for a signature on a proof only after a complaint on this proof,
    and it reads complaints on proofs and vectors of openings only from replies to its present request."""

    def __init__(s, K, lead=0, takeover=False):
        super().__init__(K.net, "lead")
        s.K, s.lead, s.sent, s.open, s.liars, s.bad, s.named = K, lead, {}, {}, set(), set(), []
        s.lst, s.cert, s.sigs, s.x, s.cookies, s.ask, s.out = None, None, {}, 0, {}, takeover, None
        s.Q, s.shown, s.args, s.lacks, s.seen, s.told, s.due = quorum(K.N, K.f), None, {}, {}, set(), {}, {}
        s.checks, s.kept, s.last = {}, {}, {}      # each check that it started; those that passed, by index; the last request of each void index
        s.round, s.took = 0, []      # the round in which it first ended
        K.net.leads.append((s.took, s.named, K.good))

    def call(s, p, what, at=None, **m):
        key, r = (id(p), what, H(m, at)), m.get("r", {})
        x = r.get("x")
        late = key not in s.sent and p.lie.get("late", lambda *a: False)(what, x)      # a late request arrives in a later round
        if key not in s.sent and not late:
            s.args[key] = (p, what, at, m)
            if p.lie.get("crash at", [None])[0] == what:
                p.lie["crash at"] = p.lie["crash at"][1:] or [None]
                p.restart()
                if s.K.old and p in s.K.old.P.values():      # its caller gives the purpose again
                    p.approve(p=s.K.p, leads=[vk for _, vk in s.K.leads])
                s.sent[key] = None
            elif p.lie.get("mute", lambda *a: False)(what, x):
                s.sent[key] = None
            else:
                s.sent[key] = ask(p, what, **m)
                s.lacks[id(p), what, x] = s.sent[key] is None
        if what in ("one", "two", "prove", "ends", "cubes", "key"):      # one entry for each view and window
            s.open[id(p), x, what, H(at, r.get("o1"), r.get("o2"), r.get("W"))] = s.sent.get(key) is None and (p, what, at, r)
        if isinstance(s.sent.get(key), dict) and what == "marks":
            s.heard(s.sent[key])
        return s.sent.get(key)

    def valid(s, lst): return len(lst) > s.K.f and rising([h["i"] for h in lst]) and all(s.net.signed(s.K.p, h["i"], h["sig"], "table", H(h["T"])) for h in lst)
    def certified(s, L, c): return c["lead"] in [vk for _, vk in s.K.leads] and s.net.valid(c["lead"], c["sig"], s.K.pid, "certificate", L) and len({i for i, v in c["accepts"] if s.net.signed(s.K.p, i, v, "accept", L)}) > 2 * s.K.f
    def held(s): return s.shown or (sigs(s.sigs) if len(s.sigs) >= s.Q else None)

    def heard(s, m):
        K, c, k = s.K, m.get("commits"), m.get("mark")
        if c and not s.held():
            good = [i for i, v in c["sigs"] if s.net.signed(K.p, i, v, "commit", K.hash(c["lst"]))]
            if s.valid(c["lst"]) and len(set(good) if s.keeps("lead commits") else good) >= s.Q:
                s.lst, s.shown, s.x, s.open, s.cookies, s.checks, s.kept = c["lst"], c["sigs"], 0, {}, {}, {}, {}
        if k and not s.cert and not s.held() and s.valid(k["lst"]) and s.certified(K.hash(k["lst"]), k["cert"]):
            s.lst, s.cert = k["lst"], k["cert"]

    def reports(s):
        for k, p in list(s.K.P.items()) + [(None, p) for p in (s.K.old.P.values() if s.K.old else ())]:
            mine, p.out = [m for c, m in p.out if c == s.K.leads[s.lead][1]], [(c, m) for c, m in p.out if c != s.K.leads[s.lead][1]]
            for m in mine + ([dict(restart=True)] if p.lie.get("restarts") else []):
                if (id(p), H(m)) in s.seen and not s.keeps("report again"):
                    continue
                s.seen.add((id(p), H(m)))
                s.heard(m)
                h = m.get("hello")
                if h and s.net.signed(s.K.p, ("new", k), h["sig"], "hello", h["d"], h["pairs"]):
                    s.K.h[k] = h if h["d"] > (s.K.h.get(k) or dict(d=0))["d"] else s.K.h[k]
                    s.due[k] = s.due.get(k, 0) + s.keeps("hello repairs")
                if m.get("given"):
                    s.told[k] = m["given"]
                if m.get("restart"):
                    if s.keeps("resend"):
                        for key in [key for key, v in s.sent.items() if key[0] == id(p) and v is None]:
                            del s.sent[key]
                            s.call(*s.args[key][:3], **s.args[key][3])
                    if not s.keeps("stays open"):
                        s.open = {key: v for key, v in s.open.items() if key[0] != id(p)}
                        s.sent = {key: v for key, v in s.sent.items() if key[0] != id(p)}
                    if not s.keeps("liar stays"):
                        s.liars.discard(k)

    def seeds(s):
        """Part A and step 8. Gives True once Q commits stand."""
        K = s.K
        if s.ask:
            [s.call(p, "marks") for p in K.P.values()]
        for j, p in K.P.items():
            h = s.call(p, "hello")
            K.h[j] = h if h and h["d"] >= (K.h.get(j) or h)["d"] else K.h.get(j)
        for i in K.all:
            for j in K.all:
                m = i != j and K.h[j] and s.call(K.P[i], "deal", at=(K.h[i] or {}).get("d"), hello=bare(K.h[j]), ek=K.h[j]["keys"]["new", i])
                if m and not any(same(m, y) for y in K.items[j]):
                    K.items[j].append(m)
                    K.head.setdefault(i, m["head"])
        if s.lst is None:      # dealers from each of which some N - f parties have an item under their kept hello and the listed table
            has = lambda j, i: i == j or any(m["kind"] == "deal" and m["i"] == ("new", i) and K.h[j] and m["item"]["hk"] == K.h[j]["pairs"]["new", i] and same(m["T"], K.head[i]["T"]) for m in K.items[j])
            who = next((S for S in combinations([i for i in K.all if i in K.head and i not in s.bad], K.f + 1) if not s.keeps("listing") or sum(all(has(j, i) for i in S) for j in K.all) >= K.N - K.f), None)
            s.lst = who and K.lst(who)
        if s.lst is None:
            return False
        acc = {k: s.call(p, "accept", lst=s.lst, items=K.items[k]) for k, p in K.P.items()}
        good = {k: m["sig"] for k, m in acc.items() if m and "sig" in m}
        for k, m in acc.items():
            i = m and "complaint" in m and judge(s.net, K.p, s.lst, K.h[k], m["complaint"])
            if i:
                s.bad.add(i[1]), s.named.append(i[1])
                if not s.cert and not s.held() and len(good) <= 2 * K.f and any(h["i"] == i for h in s.lst):
                    s.lst = None
                    return False
        for j in K.all:
            for i in K.all:
                m = j not in good and i != j and K.h[j] and s.call(K.P[i], "forward", lst=s.lst, items=K.items[i], hello=bare(K.h[j]), ek=K.h[j]["keys"]["new", i])
                K.items[j] += [m] if m and not any(same(m, y) for y in K.items[j]) else []
        if not s.cert and not s.held() and len(good) > 2 * K.f:
            s.cert = K.cert(s.lst, good, s.lead)
        if s.cert and not s.held():
            s.sigs.update({k: v for k, p in K.P.items() for v in [s.call(p, "commit", lst=s.lst, items=K.items[k], cert=s.cert)] if v and s.net.signed(K.p, ("new", k), v, "commit", K.hash(s.lst))})
        return bool(s.held())

    def all(s, what, r, e={}, at=None, who=None): return {k: v for k, p in s.K.P.items() if k not in s.liars and (who is None or k in who) for v in [s.call(p, what, at=at, r=dict(r, items=s.K.items[k], **e.get(k, {})))] if v is not None}

    def decode(s, got):
        """The fields of a robust opening for each place, and the value. A vector off the polynomial names its sender."""
        K = s.K
        S = s.net.fit(K.pts({k: m["v"] for k, m in got.items()}), 2 * K.f + 1 if s.keeps("lead fit") else K.f + 1, K.f)
        if S is None:
            return None, None
        off = [k for k, m in got.items() if not same(s.net.read(S[:K.f + 1], K.x(k)), m["v"])]
        s.named += off
        s.liars |= set(off)
        return K.opening({k: m for k, m in got.items() if k not in off})

    def make(s):
        """The present index, and each lower one for which some place has no cookie."""
        for p, what, at, r in filter(None, list(s.open.values())):      # open requests go again when it holds more items or a cookie, and late ones arrive
            k, c = p.name[1], s.cookies.get((p.name[1], r["x"] - 1))
            v = s.call(p, what, at, r=dict(r, items=s.K.items[k], **(dict(cookie=c) if c and s.keeps("cookie again") else {})))
            if what == "key" and v:
                s.jar(r["x"], {k: v})
        [s.vouch(c) for c in s.checks.values()]
        for y in range(s.x + 1):
            lacking = [k for k in s.K.all if k not in s.liars and (k, y) not in s.cookies]
            if y < s.x and lacking and s.keeps("replay") and not s.keeps("lower live"):      # the kept transcript, with its old tags
                s.jar(y, s.all("key", *s.last[y]))
            elif (y == s.x or lacking and s.keeps("replay")) and s.index(y):
                return True

    def jar(s, y, got): s.cookies.update({(k, y): m["cookie"] for k, m in got.items() if "cookie" in m})
    def jars(s, y): return {k: dict(cookie=s.cookies[k, y - 1]) for k in s.K.all if (k, y - 1) in s.cookies}

    def draw(s, y, e, one):
        """A window and its proofs, on replies through this window until a check has passed, and then on those that passed."""
        K, n, r, view = s.K, s.net, dict(lst=s.lst, x=y), s.kept.get(y) and s.kept[y][0]["r"]
        if view:
            s.all("two", dict(r, o1=view["o1"]), e)
        out = [(v[0].name[1], x) for (_, x, *_), v in s.open.items() if v and (v[1] in ("one", "two") or v[1] == "prove" and v[2])]      # open requests for points of step 7 and for a proof
        out += [(k, c["r"]["x"]) for c in s.checks.values() for k in c["owed"]]      # and for a signature on a proof
        W = [k for k in one if not any(i == k and (x == y or not s.keeps("index closes")) for i, x in out)][:2 * K.f + 1]
        if len(W) <= 2 * K.f:
            return
        r["o1"] = view["o1"] if view else n.read(K.pts({k: one[k] for k in W}), 0)
        two = s.all("two", r, e)
        if not set(W) <= set(two):
            return
        r.update(o2=view["o2"] if view else n.read(K.pts({k: two[k] for k in W}), 0), W=[("new", k) for k in W])
        tags = s.all("prove", r, e, "first", W)
        if len(tags) < len(W):
            return
        kd0, true = H("kd0", K.pid, K.hash(s.lst)), n.truth(K.p, s.lst)
        off = [k for k in W for w in [shares(n, K.p, true, kd0, y, K.x(k), r["o1"])] if not (same(w["one"], one[k]) and same(w["two"], two[k]))]
        s.liars |= set(off)
        s.named += off
        V = H(start(n, kd0, y), r["o1"])
        return None if off else s.checks.setdefault(H(r), dict(r=r, W=W, on=("proof", kd0, H(V, r["o2"]), r["W"]), tags=tags, signed={}, owed=set(), ends={}))

    def check(s, c, e):
        """It asks again, with all items, for the tags on proofs and on ends. A complaint on a proof makes its signature owed."""
        K, r = s.K, c["r"]
        for k, m in s.all("prove", r, e, who=c["W"]).items():
            c["tags"][k] = c["tags"][k] | m
        for _ in range(2):
            got = s.all("ends", r, {k: dict(e.get(k, {}), signed=c["signed"], proofs={("new", i): m.get(("new", k)) for i, m in c["tags"].items()}) for k in K.all})
            for k, m in got.items():
                if "complain" not in m:
                    c["ends"][k] = c["ends"].get(k, {}) | m
                elif set(m["complain"]) <= set(r["W"]) - set(c["signed"]):
                    c["owed"] |= {i for _, i in m["complain"]}
            s.vouch(c)

    def vouch(s, c):
        got = s.all("vouch", c["r"], s.jars(c["r"]["x"]), who=c["owed"])
        c["signed"] = c["signed"] | {("new", k): v for k, v in got.items() if s.net.signed(s.K.p, ("new", k), v, *c["on"])}
        c["owed"] -= {i for _, i in c["signed"]}

    def index(s, y):
        K, n, kept = s.K, s.net, s.kept.setdefault(y, [])
        e = s.jars(y)
        one = s.all("one", dict(lst=s.lst, x=y), e)
        for k in e:
            if k not in one and s.lacks.get((id(K.P[k]), "one", y)):      # it refuses its cookie
                s.cookies.pop((k, y - 1))
        free = lambda rule: next((c for c in kept if not c["owed"] or not s.keeps(rule)), None)      # the first kept check on which no signature is owed, or without the rule the first of all
        [s.check(c, e) for c in kept]
        if not free("owed draw") and (c := s.draw(y, e, one)):
            s.check(c, e)
            kept += [c] if len(c["ends"]) > 2 * K.f and not any(c is x for x in kept) else []
        if not (c := free("owed carry")):
            return
        kd0, true, r = H("kd0", K.pid, K.hash(s.lst)), n.truth(K.p, s.lst), dict(c["r"], commits=s.held())
        ends = lambda c, k: {("new", i): m["new", k] for i, m in c["ends"].items() if ("new", k) in m}
        best = lambda k: max(kept, key=lambda b: len(ends(b, k))) if n.form == "all checks" and not s.keeps("owed carry") else c      # of all kept checks, a place uses the one with most tags for it
        e = {k: dict(e.get(k, {}), W=best(k)["r"]["W"], ends=ends(best(k), k)) for k in K.all}
        o, o3 = s.decode(s.all("cubes", r, e))
        if o3 is None:
            return
        e = {k: dict(e[k], o3=o[k]) for k in K.all}
        got = s.all("key", r, e)
        if factors(n, o3) is None:
            s.jar(y, got)
            s.x, s.last[y] = max(s.x, y + 1), (r, e)
            return
        o, t = s.decode({k: m for k, m in got.items() if "v" in m})
        if t is not None:
            kd, rho, _ = ending(n, K.p, true, kd0, y, 0, [r["o1"], r["o2"], o3, t])      # kd and rho read public values only
            return s.close(s.all("final", r, {k: dict(e[k], o4=o[k]) for k in K.all}), (kd, H(rho, t)), dict(x=y, o=[r["o1"], r["o2"], o3, t]))

    def move(s):
        K, kd0 = s.K, H("kd0", s.K.pid, s.K.hash(s.lst))
        told = dict(sorted((s.told | {k: m for k, p in K.P.items() for m in [s.call(p, "given")] if m}).items()))
        for m in told.values():      # finished places give the value, and the others are repaired
            fin = {k: v["sig"] for k, v in told.items() if s.net.signed(K.p, ("new", k), v["sig"], "final", moved(kd0, m["delta"], K.p))}
            if s.net.ranged(m["delta"], s.net.width) and len(fin) > (K.f if s.keeps("lead delta") else 0):
                fin.update({k: s.call(p, "repair", lst=s.lst, items=K.items[k], commits=s.held(), finals=sigs(fin), delta=m["delta"]) for k, p in K.P.items() if k not in fin})
                done = s.close(fin, (moved(kd0, m["delta"], K.p),), dict(delta=m["delta"]))
                if done or s.net.form != "next value":      # it keeps the first value that passes
                    return done
        for j in K.all:
            for i in K.old.all if s.keeps("all old") else K.old.all[:2 * K.old.f + 1]:
                m = K.h[j] and s.call(K.old.P[i], "send", pid=K.pid, hello=bare(K.h[j]), ek=K.h[j]["keys"]["old", i])
                K.moves[j] += [m] if m and not any(same(m, y) for y in K.moves[j]) else []
        r, e = dict(lst=s.lst, commits=s.held()), {k: dict(moves=K.moves[k]) for k in K.all}
        o, d = s.decode(s.all("offset", r, e))
        if d is not None:
            return s.close(s.all("settle", r, {k: dict(e[k], o=o[k]) for k in K.all}), (moved(H("kd0", K.pid, K.hash(s.lst)), d, K.p),), dict(delta=d))

    def close(s, got, on, fields):
        K = s.K
        fin = sigs({k: v for k, v in got.items() if s.net.signed(K.p, ("new", k), v, "final", *on)})
        if len(fin) > 2 * K.f:
            s.out, s.fields, s.due = dict(fields, kd=on[0], finals=fin), fields, s.due | {k: s.due.get(k, 0) + 1 for k in K.all if ("new", k) not in dict(fin)}
            return s.mend()

    def mend(s):
        """It repairs each place that has not signed, or whose hello came in a report."""
        [s.call(s.K.P[k], "repair", at=c, lst=s.lst, items=s.K.items[k], commits=s.held(), finals=s.out["finals"], **s.fields) for k, c in s.due.items() if c]
        return True

    def run(s, rounds=12):
        for _ in range(rounds):
            s.round += 1
            s.reports()
            if s.seeds() and (s.mend() if s.out else s.move() if s.K.old else s.make()):
                s.took += [s.round] * (not s.took)
                return True
        return False
