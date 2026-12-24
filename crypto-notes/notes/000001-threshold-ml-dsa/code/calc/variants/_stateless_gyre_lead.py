"""The dealer and the honest coordinator (Tables A and C of proofs/stateless.md), for stateless_gyre_inputs.py."""
import copy

from _stateless_gyre_party import *

# A version holds a name, the digits of the number of values by which its parts of m are narrower, and the context that needs a word for the last step.
ONE, TWO, NEXT, GATED = ("rules", b"", None), ("rules with narrower parts of m", b"9", None), ("the next version", b"", None), ("rules of a beacon", b"", b"beacon")
M, M2 = b"message", b"another message"
PAIRS = ((1, 2), (3, 4), (5, 6))      # blocks for N = 6, f = 1, d = 2
def cycle(who, k, n): return tuple(sorted(who[(k + i) % len(who)] for i in range(n)))


def windows(who, wide, n, d, base=0):
    """The windows of calm for n values, of which the first wide are products."""
    out = [(cycle(who, k, 2 * d + 1), np.arange(k, wide, len(who))) for k in range(len(who))] + [(cycle(who, k, d + 1), np.arange(wide + k, n, len(who))) for k in range(len(who))]
    return [(w, i + base) for w, i in out if len(i)]


def through(pts, W, n):
    o = zeros(n)
    for win, i in W:
        o[i] = mix(lag(win, 0), [pts[h][i] for h in win])
    return o


def best(vecs, d, need):
    """The senders of the vectors on a polynomial of degree d that need of them fit."""
    for first in combinations(vecs, d + 1):
        on = [i for i in vecs if i in first or np.array_equal(at({k: vecs[k] for k in first}, i), vecs[i])]
        if len(on) >= need:
            return on


def shaped(o, kind):
    """The fields and kinds of an answer."""
    fields = dict(points=["cookie points"], prove=["cookie proof sig tags"], ends=["cookie ends tags", "complain cookie"], open=["cookie tags vec"], end=["rejected", "m"])[kind] + ["lacks"]
    return ("tag" in o and " ".join(sorted(set(o) - {"tag"})) in fields and all(isinstance(o[k], tuple) and len(o[k]) == n for k, n in (("cookie", 3), ("rejected", 3), ("proof", 2)) if k in o)
            and isinstance(o.get("tags", {}), dict) and isinstance(o.get("complain", []), list))


class World(Net):
    def __init__(n, seed=0, drop=(), full=False):
        super().__init__(seed, drop)
        n.full, n.code, n.plant, n.spare, n.late, n.evil, n.wire, n.hold, n.clock = full, ONE, 1, None, {}, None, None, None, lambda t: None
        n.size = cache(lambda k: Size(n.full, k, n.spare))

    def born(n, N=4, f=1, C=None, d=None, blocks=None, yes=(M, M2), **more):
        n.all, n.f, n.d = tuple(range(1, N + 1)), f, d or f
        n.C = tuple(n.all[-f:] if C is None else C)
        n.P = {j: Holder(n, j, j in n.C) for j in n.all}
        n.good = [j for j in n.all if j not in n.C]
        n.set = dict(parties=tuple(x.vk for x in n.P.values()), f=f, d=n.d, blocks=tuple(blocks or combinations(n.all, f)))
        n.p = n.size(len(n.set["blocks"]))
        n.key = n.deal(b"dealer", **more)
        [x.approve(n.key["kd"], b"", m) for x in n.P.values() for m in yes]
        return n

    def deal(n, link, to=None, like=None, keep=(), expect=True, told=None, hashes=None, **more):
        """One deal. like is an earlier deal, of which it keeps the named parts. told is a setting of the dealer's own."""
        p, rnd, dealer, S = n.p, lambda k: n.rng.integers(0, Q, k), Party(n, "dealer"), told or n.set
        d = dict(s1=n.rng.integers(-4, 5, p.nl) % Q, s2=n.rng.integers(-4, 5, p.nk) % Q, rho=n.rng.bytes(32), poly=[rnd(p.nl) for _ in range(S["d"] if dealer.keeps("key degree") else S["f"])],
                 seeds={B: n.rng.bytes(32) for B in S["blocks"]}, pairs={x: n.rng.bytes(32) for x in combinations(n.all, 2)})
        d.update({k: like[k] for k in keep if k != "t"})
        d["t"] = like["t"] if "t" in keep else (p.A(d["rho"], d["s1"]) + d["s2"]) % Q
        pub = dict(S, rho=d["rho"], t=d["t"], hashes=hashes or {B: G("seed", k) for B, k in d["seeds"].items()})
        d.update(pub=pub, kd=None)
        for j, x in (to or n.P).items():
            if expect:
                x.expect(link, n.set)
            d["kd"] = x.take(link=link, pub=pub, share=(d["s1"] + sum(c * j ** (k + 1) for k, c in enumerate(d["poly"]))) % Q, seeds={B: s for B, s in d["seeds"].items() if j not in B},
                             pairs={i: d["pairs"][min(i, j), max(i, j)] for i in n.all if i != j}, **more) or d["kd"]
        return d

    def carry(n, s, q, req):
        """The network. It gives an answer, None for a refusal, or False if nothing comes in this tick."""
        j = q["j"]
        if n.late.get(j, lambda *a: False)(s.t, req["do"][0], q["A"]) or n.hold and s.t < q["t"] + 20 and n.hold(s, q, req):
            return False
        if n.rng.random() < s.forget:
            n.P[j].restart()
        ask = lambda: n.P[j].ask(**req)
        if j in n.C and n.evil:
            seen = []
            o = n.evil(s, j, req, lambda: seen.append(ask()) or seen[0])
            s.moved += not seen or plain(o) != plain(seen[0])
            return o
        return n.wire(s, j, req, ask()) if n.wire and (j != s.me.j or not s.keeps("own answers")) else ask()

    def valid_sig(n, c, x, h, V, W, proof, sig): return n.valid(c["parties"][h - 1], sig, x.item(c, h, V, W, proof))
    def falls(n, s1): return s1 is not None and np.array_equal(s1 % Q, n.key["s1"])
    def signed(n, msg, sig, ctx=b""): return n.p.valid(n.key["rho"], n.key["t"], ctx, msg, sig)


class Lead(Party):
    """The honest coordinator. Its steps are generators that yield once for each tick of the network."""

    def __init__(s, n, me=1, forget=0):
        super().__init__(n, "coordinator")
        s.n, s.me, s.kd, s.named, s.open, s.side, s.t, s.signs, s.calm, s.forget, s.lists, s.old, s.moved = n, n.P[me], n.key["kd"], set(), [], [], 0, set(), True, forget, 0, [], 0
        s.self = copy.copy(s.me)      # it forms public values with the code of its party
        s.self.corrupt, s.self.mem, s.self.passed = True, {}, set()
        s.need_ = n.d + n.f + 1

    def live(s): return [j for j in s.n.all if j not in s.named]
    def name_(s, j): s.named.add(j); s.calm = False

    def entry(s, b, j):
        if "W" in b:
            return dict(W=b["W"], proofs=b["proofs"], ends={i: (v, t.get(j)) for i, (v, t) in b["got"].items() if i in b["on"]() and i != j})
        if "v" in b:
            on = [i for i in b["on"]() if i != j]
            return dict(v=b["v"], vecs={i: b["got"][i][0] for i in on[:s.n.d]}, tags={i: b["got"][i][1].get(j) for i in on})
        return b

    def send(s, A, j, do, take, T=None, views=None): s.open.append(dict(A=A, j=j, do=do, take=take, T=A["T"] if T is None else T, views=views or A["views"], whole=False, dead=False, t=s.t))
    def newest(s, A, j, views): return max([x for x in A["cook"].get(j, ()) if views[x[0]:x[0] + 1] == [x[1]]], default=None, key=lambda x: x[0])

    def request(s, q):
        A, j, T = q["A"], q["j"], q["T"]
        ck = s.newest(A, j, q["views"][:len(T) + 1])
        k = 0 if q["whole"] or not ck else ck[0]
        told = lambda b: dict(start=None, rounds=[s.entry(x, j) for x in b["T"]], cookie=s.newest(b, j, b["views"]))
        rej = {b["a"]: not q["whole"] and b["rej"].get(j) or told(b) for b in A["below"]} if q["do"]()[0] == "end" else {}
        return dict(kd=s.kd, ctx=A["ctx"], msg=A["msg"], a=A["a"], lead=s.me.j, start=ck[:2] if k else None, rounds=[s.entry(x, j) for x in T[k:]], cookie=ck if q["whole"] else None, rejections=rej, do=q["do"]())

    def tick(s):
        s.t, n = s.t + 1, s.n
        n.clock(s.t)
        for q in list(s.open):
            j = q["j"]
            if q["dead"] or not any(q is x for x in s.open):
                continue
            req = s.request(q)
            o = n.carry(s, q, req)
            if o is False:      # nothing came
                continue
            if o is None:      # a refusal
                q["dead"], q["whole"] = not s.keeps("ask again"), q["whole"] or s.keeps("go whole")
                continue
            if not shaped(o, req["do"][0]):
                continue
            body = {k: v for k, v in o.items() if k != "tag"}
            mark = s.me.form("answer request", G(*[req[k] for k in ("kd", "ctx", "msg", "a", "start", "rounds", "cookie", "rejections", "do")]))
            if j != s.me.j and s.keeps("answer tag") and not s.me.holds(q["A"]["c"], o["tag"], "answer", j, None, mark, body):
                continue
            s.old.append((j, req, o))
            if "cookie" in o:
                q["A"]["cook"].setdefault(j, []).append((len(q["T"]), q["views"][len(q["T"])], o["cookie"][2]))
            done = q["whole"] and not s.keeps("lacks once") if "lacks" in o else q["take"](j, o, req)
            q["whole"] = q["whole"] or "lacks" in o
            if done:
                s.open = [x for x in s.open if x is not q]
        ended = [g for g in list(s.side) if next(g, 0) == 0]
        s.side = [g for g in s.side if g not in ended]

    def points(s, A, views, r): return A["pts"].setdefault(views[r] if s.keeps("same view") else r, {})

    def fetch(s, A, r, who, places, T, views):
        """Asks for points of the round at step r."""
        P, n = s.points(A, views, r), A["size"][r][1]

        def take(j, o, req):
            if good(o.get("points"), len(req["do"][1])):
                v, have = P.setdefault(j, (zeros(n), np.zeros(n, bool)))
                new = ~have[req["do"][1]]
                v[req["do"][1][new]], have[req["do"][1]] = o["points"][new], True
                return True
        for j in who:
            s.send(A, j, lambda i=places(j): ("points", i), take, T[:r], views)

    def everyone(s, A, rs, T, views):
        for r in rs:
            if (r, views[r]) not in A["all"]:
                A["all"].add((r, views[r]))
                P = s.points(A, views, r)
                s.fetch(A, r, [j for j in s.live() if j not in P or not P[j][1].all()], lambda j: np.arange(A["size"][r][1]), T, views)

    def product(s, A, st):
        r, d, (m, b, pl) = st["r"], s.n.d, shape(s.n.p, st["plan"][0][1])
        A["size"][r] = (m + b, m + b + pl)
        W, t0, calm, P = windows(s.live(), *A["size"][r], d), s.t, s.calm, s.points(A, A["views"], r)
        if calm:
            s.fetch(A, r, s.live(), lambda j: np.sort(np.concatenate([i for w, i in W if j in w] + [zeros(0)])), A["T"], A["views"])
        while True:
            if not calm:
                s.everyone(A, [r], A["T"], A["views"])
                full = [j for j in s.live() if j in P and P[j][1].all()][:2 * d + 1]
                W = windows(full, *A["size"][r], d) if len(full) > 2 * d else None
            if W and all(h in P and P[h][1][i].all() for w, i in W for h in w):
                A["wins"][r] = W
                return dict(o=through({j: x[0] for j, x in P.items()}, W, m + b + pl))
            yield
            if s.t > t0 + 1:
                s.calm = calm = False

    def check(s, A, st):
        """Gives the transcript and the views after a pass, or after it went back."""
        d, k = s.n.d, st["r"]
        rs, T, views = list(range(k - len(st["phase"]), k)), A["T"], A["views"]
        base = np.cumsum([0] + [A["size"][r][1] for r in rs])
        P = lambda r: s.points(A, views, r)
        which = lambda r: "AAABBCCCCCCC"[r] if s.keeps("void check") or r != 1 else "void"      # the check that covers step r; a check on a void is check A or B
        mine = lambda q: q["A"] is A and q["do"]()[0] in ("prove", "points") and which(len(q["T"])) == which(k)

        def draw():
            s.everyone(A, rs if s.keeps("ask all") else [], T, views)
            busy = {q["j"] for q in s.open if mine(q) or not s.keeps("open scope")}
            who = [j for j in s.live() if j not in busy and all(j in P(r) and P(r)[j][1].all() for r in rs)][:2 * d + 1]
            if len(who) > 2 * d and (views[k], tuple(who)) not in A["drawn"]:
                return who, {r: windows(who, *A["size"][r], d) for r in rs}

        def leave():
            if not s.keeps("keep list"):
                s.side, A["drawn"] = [g for g in s.side if g not in A["lists"]], set()

        def start(wins, who=()):
            leave()
            A["drawn"].add((views[k], tuple(who)))
            A["lists"].append(s.on_list(A, st, T, views, [(w, i + base[x]) for x, r in enumerate(rs) for w, i in wins[r]], rs, P, took))
            s.side.append(A["lists"][-1])

        def took(b):
            passed.append(b)
            A["done"].setdefault(which(k), (T, views, dict(b), again))

        def again(b):
            while A["msg"] not in s.out:
                free = [x for x in (passed if s.keeps("hand on") else passed[-1:]) if not any(q["do"]()[0] == "prove" and q["do"]()[1] is x["W"] for q in s.open)]
                b.update((free or passed[-1:])[0])
                if not free and s.keeps("after a pass") and (x := draw()):
                    start(x[1], x[0])
                yield
        t0, passed = s.t, A["passed"].setdefault((k, views[k]), [])
        if s.calm:
            start(A["wins"])
        while which(k) not in A["done"]:
            s.calm = s.calm and s.t <= t0 + 3
            if not s.calm and (x := draw()):
                for r in rs:
                    o = through({j: y[0] for j, y in P(r).items()}, x[1][r], A["size"][r][1])
                    if not np.array_equal(o, T[r]["o"]) and (s.keeps("go back") or s.named != A.get("named", set())):
                        A["named"] = set(s.named)
                        A["drawn"] |= set() if s.keeps("back is no draw") else {(views[k], tuple(x[0]))}
                        leave()
                        yield
                        s.open = [q for q in s.open if s.keeps("stay open") or q["A"] is not A or len(q["T"]) <= r]
                        return T[:r] + [dict(o=o)], views[:r + 1]
                start(x[1], x[0])
            yield
        T2, views2, b, more = A["done"][which(k)]
        s.side.append(more(b))
        return T2 + [b], views2

    def on_list(s, A, st, T, views, W, rs, P, done):
        """The check on one list of windows, up to a name or a pass."""
        n, d, V, pr, sigs, files, wait = s.n, s.n.d, st["V"], {}, {}, {}, []
        g, who, s.lists = s.self.lists(A["c"], st, W), provers(W), s.lists + 1
        send = lambda j, do, take: s.send(A, j, do, take, T, views)

        def proof(j, o, req):
            if "proof" not in o or not good(o["proof"][0], n.p.e) or s.keeps("proof length") and not good(o["proof"][1], 2 * s.self.levels(st, W, j) + 2, n.p.e):
                return False
            w = zeros(len(g))
            for win, i in W:
                w[i] = lag(win, 0)[win.index(j)] if j in win else 0
            other = j in pr and plain(pr[j]["proof"]) != plain(o["proof"])
            if not np.array_equal(o["proof"][0], (g * (w * np.concatenate([P(r)[j][0] if j in P(r) else zeros(A["size"][r][1]) for r in rs]) % Q)[:, None] % Q).sum(0) % Q) or other and s.keeps("second proof"):
                s.name_(j)
            if req["do"][2] and s.keeps("lead signature") and not n.valid_sig(A["c"], s.me, j, V, W, pr.get(j, o)["proof"] if s.keeps("first proof") else o["proof"], o["sig"]):
                return False
            pr[j] = pr.get(j, o) if s.keeps("first proof") else dict(o, tags=pr.get(j, o)["tags"])
            sigs.update({j: o["sig"]} if req["do"][2] else {})
            for i, hs in list(wait):
                if set(hs) <= set(sigs):
                    wait.remove((i, hs))
                    send(i, lambda i=i: ask(i), ends)
            return True

        def ends(j, o, req):
            if "complain" in o:
                hs = o["complain"]
                if s.keeps("complaint list") and not set(hs) <= set(who) or s.keeps("complaint signed") and (not hs or set(hs) & set(req["do"][4])):
                    return False
                for h in set(hs) - {h for _, x in wait for h in x}:
                    s.signs.add(h)
                    send(h, lambda: ("prove", W, True), proof)
                wait.append((j, hs)) if set(hs) - set(sigs) else send(j, lambda: ask(j), ends)
                return True
            if good(o.get("ends"), len(who), 3, n.p.e):
                files.setdefault(s.keeps("ends filed") and G(req["do"][2]), (req["do"][2], {}))[1].setdefault(j, (o["ends"], o["tags"]))      # under the proofs of the request
                return True
        for h in who:
            send(h, lambda h=h: ("prove", W, h in s.signs), proof)
        while len(pr) < len(who):
            yield
        proofs = lambda: [(h, *pr[h]["proof"]) for h in who]
        ask = lambda j: ("ends", W, proofs(), {h: pr[h]["tags"].get(j) for h in who}, dict(sigs))
        on = lambda got: best({i: x[0] for i, x in got.items() if i not in s.named}, d, s.need_)
        for j in s.live():
            send(j, lambda j=j: ask(j), ends)
        while not (full := [x for x in files.values() if on(x[1]) or len(x[1]) >= s.need_ and not s.keeps("name on fit")]):
            yield
        used, got = full[0]
        fit = on(got) or list(got)
        [s.name_(i) for i in got if i not in fit]
        for k, h in enumerate(who):
            x = {i: got[i][0][k] for i in fit}
            y = at(dict(list(x.items())[:d + 1]), h)
            if not fits(x, d) or not np.array_equal(by_k(y[0], y[1]), y[2]):
                s.name_(h)
        if not set(who) & s.named:
            done(dict(W=W, proofs=used if s.keeps("ends filed") else proofs(), got=got, on=lambda: on(got) or []))

    def opening(s, A, st, key, do, size):
        got = {}
        take = lambda j, o, req: good(o.get(key), size) and bool(got.setdefault(j, (o[key], o.get("tags"))))
        on = lambda: best({i: x[0] for i, x in got.items()}, s.n.d, s.need_) if key == "vec" or s.keeps("assemble fit") else len(got) >= s.need_ and list(got)
        for j in s.live():
            s.send(A, j, lambda: do, take)
        while not on():
            yield
        [s.name_(i) for i in got if i not in on()]
        return dict(v=at({i: got[i][0] for i in on()[:s.n.d + 1]}, 0), got=got, on=on)

    def attempt(s, ctx, msg, a, below):
        c = s.self.setting(s.kd, ctx, msg, {})
        A = dict(ctx=ctx, msg=msg, a=a, c=c, T=[], cook={}, pts={}, size={}, wins={}, rej={}, all=set(), below=below, views=[], done={}, passed={}, drawn=set(), lists=[])
        while True:
            k = len(A["views"]) - 1
            st = s.self.replay(c, a, (k, A["views"][k]) if k > 0 else None, [dict(v=x["v"]) if "v" in x else None if "W" in x else x for x in A["T"][max(k, 0):]], None)
            A["views"] = A["views"][:st["r"]] + [st["V"]]
            now = st["plan"][0]
            if now[0] == "round":
                A["T"] = A["T"] + [(yield from s.product(A, st))]
            elif now[0] == "check":
                A["T"], A["views"] = yield from s.check(A, st)
            elif now[0] == "open":
                A["T"] = A["T"] + [(yield from s.opening(A, st, "vec", ("open",), s.n.p.digits() if now[1] == "E" else s.n.p.nl + s.n.p.nk))]
            elif s.self.failed(c, st):
                for j in s.live():
                    s.send(A, j, lambda: ("end",), lambda j, o, req: "rejected" in o and bool(A["rej"].setdefault(j, o["rejected"])))
                yield
                return A, None
            else:
                m = (yield from s.opening(A, st, "m", ("end",), -(-s.n.p.nl // 2)))["v"]
                sig = c["p"].sign(c["rho"], c["t"], challenge(c["mu"], st["w1"]), st["w1"], st["psi"], m, s.me.form("offset", c["p"].off, 288))
                return A, sig if not s.keeps("verify") or s.n.signed(msg, sig, ctx) else False

    def sign(s, msg, ctx, out):
        below = []
        for a in range(60):
            A, sig = yield from s.attempt(ctx, msg, a, list(below))
            below.append(A)
            if s.n.full:
                for x in list(s.n.P.values()) + [s.self]:
                    x.mem = {k: v for k, v in x.mem.items() if v["plan"][0] == ("end",)}
            if sig is not None:
                out[msg] = (sig or None, a, below)
                return

    def run(s, *msgs, ctx=b"", ticks=700):
        """Signatures on the messages, by message. A message that is still open after the last tick has none."""
        out = s.out = {}
        jobs = [s.sign(m, ctx, out) for m in msgs]
        while jobs and s.t < ticks and len(s.live()) > 2 * s.n.d:
            for job in list(jobs if s.keeps("side by side") else jobs[:1]):
                if next(job, 0) == 0:
                    jobs.remove(job)
            s.tick()
        return out


def sign(n, msg=M, ctx=b"", **kw): return Lead(n, **kw).run(msg, ctx=ctx).get(msg, (None, None, None))
