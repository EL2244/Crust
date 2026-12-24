"""The network of sealed_layer_inputs.py: committees, a coordinator that relays, opens and judges, and the judge of the game (Table C)."""
from _sealed_layer_hosts import *

SET = dict(form="sealed", period=10, life=20, word=30, named=False)


class Group:
    """A committee, with one running process for each party."""

    def __init__(g, n, label, N=3, T=3, f=1, C=(1,), known=False, odd={}, early=None, at=(), gap=0, **setting):
        g.n, g.label, g.C, g.p, said = n, label, set(C), {}, {}
        for i in range(1, N + 1):
            p = g.p[i] = Host(n, (label, i), dict(keys={}, shares={}, marks={}), i in g.C)
            early and p.setting(**SET | early)
            old = copy.deepcopy(p.store)
            p.setting(**SET | setting | odd.get(i, {})) or p.setting(**SET)
            said[i] = p.store["set"]
            p.store = old if i in at else p.store      # the store of a first word, which the operators have corrected
            p.supply = [n.show(n.rng.bytes(64))] if known else []
        g.d = dict(T=T, f=f, label=label, eks=[p.keys(**said[i]) for i, p in g.p.items()])
        g.told = dict(lives=[x["life"] for x in said.values()], gap=gap)      # the set-up of an honest coordinator
        g.dh, g.empty = H(g.d), g.stores()
        for p in g.p.values():
            p.supply = []
        n.show(g.d)
        n.groups = getattr(n, "groups", {}) | {g.dh: g}

    def stores(g): return {i: copy.deepcopy(p.store) for i, p in g.p.items()}
    def rec(g, i=2): return g.p[i].store["shares"][g.dh]
    def key(g): return g.rec()["pk"]

    def restart(g, stores):
        for i, x in stores.items():
            g.p[i] = Host(g.n, (g.label, i), copy.deepcopy(x), i in g.C)

    def fall(g, *I):
        for i in I:
            g.C.add(i), g.p[i].fall()

    def form(g): return g.p[2].store["set"]["form"]

    def keygen(g, rounds=6, **k):
        [p.make(g.d) for p in g.p.values()]
        S = tuple(g.p)
        return Run(g.n, dict(kind="make", desc=g.dh, S=S, W=S, form=g.form()), g.p, **k).steps(rounds)

    def task(g, S=None, W=None, form=None):
        r = g.rec()
        return dict(kind="batch", desc=g.dh, S=tuple(S or g.p), W=tuple(W or S or g.p), name=r["name"], kh=tr(r["pk"]), form=form or g.form())

    def batch(g, rounds=6, P=None, S=None, W=None, form=None, **k): return Run(g.n, g.task(S, W, form), P or {i: g.p[i] for i in S or g.p}, **k).steps(rounds)

    def move(g, to, rounds=6):
        r = g.rec()
        [p.give(g.dh, tr(r["pk"]), to.d) for p in g.p.values()], [p.take(g.d, r["name"], r["pk"], to.d) for p in to.p.values()]
        t = g.task() | dict(kind="move", new=to.dh)
        return Run(g.n, t, g.p | {NEW + i: p for i, p in to.p.items()}).steps(rounds)

    def approve(g, msg, P=None, key=None): [p.approve(g.dh, key or tr(g.key()), msg) for p in (P or g.p).values()]


def wait(n, dt, *running):
    """True time goes on. Only these processes run meanwhile, and all others are frozen."""
    n.now += dt
    for P in running:
        for p in P.values():
            p.local += dt


class Run:
    """One run as the coordinator holds it. It relays messages and forms no tags."""

    def __init__(r, n, t, P, nonces=None, **extra):
        r.n, r.t, r.P, r.round, r.found, r.nonces = n, t, dict(P), 1, [], nonces
        r.ch = dict.fromkeys(r.P, next(n.ids))      # the channel on which each party is reached
        r.m = {j: n.see(p.start(chan=r.ch[j], task=t, **extra)) for j, p in r.P.items()}
        r.h = {j: m["run"] for j, m in r.m.items() if m}
        r.all, r.pid = sorted(r.P), {j: p.pid for j, p in r.P.items()}
        r.judge = Party(n, "coordinator")

    def fork(r, *I):
        """Copies of these processes and of the corrupt ones."""
        t = copy.copy(r)
        t.P, t.m, t.found, t.ch, t.h = {j: p.twin() for j, p in r.P.items() if j in I or p.corrupt}, dict(r.m), [], dict(r.ch), dict(r.h)
        return t

    def unseal(r, m, among, mark, on, stream=None):
        """Inner messages and sums. A message that stays shut is None."""
        n, inner, sums = r.n, {}, {}
        for i in among:
            if r.t["form"] == "plain":
                inner[i] = m[i] and m[i]["box"]
                continue
            sums[i] = n.show(xors([(m.get(j) or {}).get("tags", {}).get(i) or n.rng.bytes(48) for j in among if j != i]))
            key = H("seal", on, stream, i) if stream and "sum in the stream" in n.drop else flow(32, "F", sums[i], ("seal", mark, on, stream, i))
            body = m.get(i) and "box" in m[i] and n.seal(key, m[i]["box"], sign=-1)
            inner[i] = body if body and body["zero"] == ZEROS else None
        return inner, sums

    def step(r, shift=0, other=False, only=None, change=None, honest=False):
        """One reply. shift moves a sum, other changes the hash of party 1 in the list, only names the receivers, and change edits inner messages of cheaters, or in round 1 of any sender. An honest coordinator sends no reply after a failed check."""
        n, t, k, sums = r.n, r.t, r.round, {}
        among = taggers(t, r.all, k)
        inner = {j: r.m.get(j) for j in among}
        if k >= 3:
            inner, sums = r.unseal(r.m, among, "view", r.th)
        if None in inner.values():
            return False
        if change:
            change(r, inner)
        common, private = {}, {j: {} for j in r.all}
        if k == 1:
            common["nonces"] = r.nonces = r.nonces or {j: x["nonce"] for j, x in inner.items()}
            r.rid = r.th = H("rid", t, r.nonces)
        if k == 2:
            r.bound = {j: x["hashes"] for j, x in inner.items()}
        for j, x in inner.items():
            for part in ("img", "entry"):
                if part in x:
                    common.setdefault(part, {})[j] = x[part]
            for part in ("z", "u", "d"):
                if part in x:
                    common[part] = common.get(part, shift) + x[part]
            for part in ("cts", "deal", "tags"):
                for i, v in x.get(part, {}).items():
                    private[i].setdefault(part, {})[j] = v
        if (t["kind"], k) == ("batch", 3):
            r.z = common["z"]
        r.passed = (t["kind"], k) != ("batch", 4) or repr(fit(common["img"], n.groups[t["desc"]].d["f"])) == repr(r.z)
        if honest and not r.passed:
            return False
        extra = {}
        if t["form"] != "plain":
            hashes = {j: flow(64, "private", private[j], sums.get(j, b"")) for j in r.all}
            if other:
                hashes[1] = n.rng.bytes(64)
            extra = dict(hashes=hashes)
        r.th, r.round, r.common = H("view", r.th, common, extra.get("hashes")), k + 1, common
        n.see(common)
        to = [j for j in r.P if j in r.h and (only is None or j in only) and j in taggers(t, r.all, k + 1 if k + 1 <= 6 else 6)]
        r.m = {j: n.see(r.P[j].reply(chan=r.ch[j], run=r.h[j], common=common, private=private[j], total=sums.get(j, b""), **extra)) for j in to}
        return all(r.m.values())

    def steps(r, count, **k):
        r.ok = all(r.step(**k) for _ in range(count))
        return r

    def end(r, *I):
        r.told = getattr(r, "told", {}) | {j: r.n.see(r.P[j].end(chan=r.ch[j], run=r.h[j])) for j in I or r.P if j in r.h}
        return r.told

    # phases

    def begin(r, a, msg, kind="echoes", I=None):
        m = {j: r.n.see(r.P[j].request(chan=r.ch[j], run=r.h[j], attempt=a, msg=msg, kind=kind)) for j in I or r.t["W"] if j in r.P}
        return dict(ph=H("phase", r.th, a, msg, kind), m=m, kind=kind, W=None)

    def go(r, P, shift=0):
        m, part = P["m"], "entry" if P["W"] is None and P["kind"] == "echoes" and not P.get("one") else "img"
        if set(m) != set(r.t["W"]) or not all(m.values()):
            return False
        common = dict(img=sum(x["img"] for x in m.values()) + shift) if P["kind"] == "pads" else {part: {j: x[part] for j, x in m.items()}}
        if part == "img":
            P["W"] = common["img"] if P["kind"] == "pads" else fit(common["img"], len(m) // 2)
        P["one"] = True
        P["m"] = {j: r.n.see(r.P[j].phase(chan=r.ch[j], run=r.h[j], ph=P["ph"], common=common, private=dict(tags={i: x["tags"][j] for i, x in m.items() if i != j and "tags" in x}))) for j in m if j in r.P}
        return True

    def sign(r, a, msg, kind="echoes"):
        """A whole phase. True if the view holds a valid signature on msg for the commitment of this phase."""
        P = r.begin(a, msg, kind)
        for _ in range(1 if kind == "pads" else 2):
            r.go(P)
        return signs(r.n, r.n.pks[r.t["name"]], msg, P["W"])

    # findings of an honest coordinator

    def take(r, j, other):
        """A message for the place of party j, from the run that another coordinator holds. If it counts, that coordinator relays the later replies."""
        if (other.P[j].pid, other.h[j]) == (r.pid[j], r.h[j]) or not r.judge.keeps("one run of one process"):
            r.P[j], r.m[j], r.h[j], r.ch[j] = other.P[j], other.m[j] or r.m[j], other.h[j], r.ch[j] if other.h[j] == r.h[j] else other.ch[j]

    def room(r, start):
        """True if a phase can end before the earliest expiry."""
        told = r.n.groups[r.t["desc"]].told
        life, spread = (min if r.judge.keeps("least lifetime") else max)(told["lives"]), told["gap"] * (1 + r.judge.keeps("spread is a gain"))
        return r.n.now + 3 * WAIT <= start + life - spread or not r.judge.keeps("retire in time")

    def hand(r):
        among = taggers(r.t, r.all, r.round)
        inner, _ = r.unseal(r.m, among, "view", r.th)
        for i in [i for i in among if inner[i] is None]:
            a = r.P[i].handed(chan=r.ch[i], run=r.h[i], tags={j: r.m[j]["tags"][i] for j in among if j != i})
            r.found += [("pair", i, a["complaint"])] if a and a["complaint"] else []
        return r.found

    def identify(r):
        told = r.end()
        if None in told.values() or set(told) != set(r.all):
            return [("silent",)]
        inner, _ = r.unseal(told, r.all, "failed", r.rid, r.th if r.t["form"] == "th" else None)
        for i in [i for i in r.all if inner[i] is None]:
            off = [("pair", i, j) for j in r.all if j != i and told[i]["hashes"][j] != flow(64, "tag hash", r.rid, j, i, told[j]["tags"][i])]
            r.found += off or [("cheater", i)]
        return r.found or [("pair", i, j) for i in r.all for j in r.all if i < j and inner[i]["rk"][j] != inner[j]["rk"][i]]


def signs(n, pk, msg, W): return W is not None and n.spans(W + chal(H(tr(pk), msg), W) * pk)


class Judge(Party):
    """The words of the game. It reads the log, which no party sees."""

    def __init__(s, n): super().__init__(n, "judge")

    def origin(s, rid):
        t = s.net.tasks[rid]
        return rid if t["kind"] == "make" else s.origin(s.net.stored[t["name"]])

    def apart(s, steps):
        """Pairs of steps that lie on no line."""
        up = {x["id"]: x["up"] for x in s.net.steps}

        def above(a, b):
            while b is not None and b != a:
                b = up[b]
            return b == a
        return [(x, y) for x, y in itertools.combinations(steps, 2) if not above(x["id"], y["id"])]

    def sessions(s, name):
        by, key, out = "rid" if s.keeps("hit by identifier") else "node", s.origin(s.net.stored[name]), {}
        for x in s.net.steps:
            if s.origin(x["rid"]) == key:
                out.setdefault(x[by], []).append(x)
        return out.values()

    def eligible(s, t):
        G = s.net.groups
        S = t["W"] if t["kind"] == "batch" and s.keeps("signers are eligible") else t["S"]
        return [(G[t["desc"]], j) for j in S] + ([(G[t["new"]], j) for j in G[t["new"]].p] if t["kind"] == "move" else [])

    def covered(s, name, fell_after=()):
        """fell_after names parties that fell after the last step."""
        n, key = s.net, s.origin(s.net.stored[name])
        out = lambda g, j: j in g.C and (s.keeps("never falls") or (g.label, j) not in fell_after)
        good = all(any(not out(g, j) and not s.apart([x for x in steps if x["who"] == (g.label, j)]) for g, j in s.eligible(n.tasks[steps[0]["rid"]])) for steps in s.sessions(name))
        moved = {w[3] for w in n.words if w[1] == "give" and s.origin(n.stored[w[2]]) == key} if s.keeps("targets count") else {dh for dh, x in n.reports if s.origin(n.stored[x]) == key}
        return good and all(len(n.groups[dh].C) <= n.groups[dh].d["f"] for dh in moved | ({n.tasks[key]["desc"]} if s.keeps("the maker counts") else set()))

    def clocked(s, g, tau):
        """The premise of Corollary D on hits: f + e < T in each interval of length tau."""
        by = {}
        for x in s.net.steps:
            by.setdefault((x["who"], x["rid"]), []).append(x)
        pairs = [(who, x["at"], y["at"]) for (who, _), steps in by.items() for x, y in s.apart(steps) if who[0] == g.label]
        return all(g.d["f"] + len({w for w, a, b in pairs if t <= a and b <= t + tau}) < g.d["T"] for _, t, _ in pairs)

    def signed(s, name, msg, claims=()):
        """claims holds starting hashes that the adversary writes, at which no honest process began."""
        n, key = s.net, s.origin(s.net.stored[name])
        rows = [b for b in n.began if b["msg"] == msg and b["honest"]]
        rows = [b for b in rows if s.origin(n.stored[b["name"]]) == key] if s.keeps("a sharing of the key") else [b for b in rows + list(claims) if b["pk"] == n.pks[name]]
        return any(not s.keeps("each signer began") or all(j in n.groups[dh].C or any(c["h"] == b["h"] and c["who"] == (n.groups[dh].label, j) for c in n.began) for dh, j in b["signers"]) for b in rows)

    def forged(s, g, name, msg):
        """Some honest party of the committee gave no word for this key and message."""
        return not all(((g.label, j), tr(s.net.pks[name]), msg) in s.net.words for j in set(g.p) - g.C)

    def exposed(s, reads):
        """reads holds, for each read of a part of the state of a place, whether its running process had erased before."""
        return sum(s.keeps("life of a place") or not erased for erased in reads)

    def room(s, d): return len(d["eks"]) - (max(d["T"], 2 * d["f"] + 1) if s.keeps("room in helped Moulin") else d["T"])
