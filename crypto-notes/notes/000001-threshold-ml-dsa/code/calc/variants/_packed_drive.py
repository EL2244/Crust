"""The coordinator of packed_responses_inputs.py. It reads replies, the stores of cheaters and keys that the view holds (have), and plays change its requests."""
from _packed_pingo import *


class Group:
    def __init__(g, n, r, C=(), ring=Forms, up=None, listed=True, origin="own run"):
        n.C, g.n, g.r, g.ring, g.all = frozenset(C), n, r, ring, tuple(range(1, r["N"] + 1))
        rows = {1: r} if listed and Lister(n, "list").admit(r=r) else {}
        g.p = {i: (Signer if r["base"] == "pingo" else Holder)(n, i, rows) for i in g.all}
        name = None
        if r["seeds"] == "set-up":
            name = up(g) if up else setup(n, g.p.values(), g.all, r["f"])
            [p.admit(origin=origin, name=name, N=r["N"]) for p in g.p.values()]
        g.desc = dict(version=3, number=1, digest=H(r), setup=name, row=r)
        g.good, g.gid = [i for i in g.all if i not in C], g.born()

    def born(g):
        gid = generate(g.n, g.p, g.desc, g.r, g.ring)
        return gid if gid and all(p.load(gid=gid) for p in g.p.values()) else None

    def ask(g, i, name, **msg): return g.n.show(getattr(g.p[i], name)(**msg))
    def approve(g, who, *msgs, S=None, gid=None): [g.p[i].ok.update((gid or g.gid, S, m) for m in msgs) for i in who]      # for S, or for all sets
    def k(g, gid=None): return g.p[1].keys[gid or g.gid]      # read for public values only
    def lasting(g, W, gid=None, **more): return (lambda x: None if any(v is None for v in x) else sum(x))([g.ask(i, "open", gid=gid or g.gid, W=W, **more) for i in W])

    def join(g, O, points, highs, shat, pick, msg, call):
        """Lanes, the lasting mask, public terms, and the test of the result."""
        k = g.k()
        ring, lanes = k["ring"], g.r["lanes"]
        at = [sum(points[l] % ring.p1 * basis(O, t, s, ring.p1) % ring.p1 for t, l in enumerate(O)) for s in lanes]
        low = np.array([at[a % len(lanes)][a // len(lanes)] for a in range(ring.d)])
        more = [pick[2] - (ring.times(pick[1], x) if np.ndim(x) else 0) for x in k["pub"]["frac"]]
        want = isinstance(ring, Forms) and np.split(sum(g.n.nonces[y] + shift for _, y, shift in g.n.sent[call]["by"].values()), 2)
        return ring.finish(k["pub"], msg, pick, low + ring.times(pick[1], shat % ring.p1) + more[0], sum(highs) + more[1], want)

    def packed(g, W, O, parts, carried, shat, pick, msg, call):
        ring = g.k()["ring"]
        points = {l: parts[l]["point"] if l in W else carried[l] for l in O}
        bare = {l: x - sum(ring.stream(parts[i]["seeds"][l], ring.p1, len(x), "cover", l, i) for i in W if i != l) for l, x in points.items()}
        return g.join(O, bare, [parts[i]["high"] for i in W], shat, pick, msg, call)


class Opened:
    """Commitments of a worker set, for a session or a stock."""

    def __init__(x, g, S, W, K, gid=None, file=b"", at=None):
        x.g, x.S, x.W, x.K, x.gid, x.file, x.sd = g, S, W, K, gid or g.gid, file, {}
        at = at or (dict(S=S, W=W) if g.r["lists"] else dict(S=S) if g.r["universe"] != "all" else {})
        x.c = {i: g.ask(i, "commit", gid=x.gid, K=K, **(at(i) if callable(at) else at)) for i in W}
        x.ok = all(x.c.values())
        if x.ok:
            x.cms, x.draws, x.total = tuple(x.c[i]["cm"] for i in W), tuple(x.c[i]["draws"] for i in W), sum(x.c[i]["sw"] for i in W) % g.k(x.gid)["ring"].mod

    def sums(x): return x.total - sum(pad(x.g.k(x.gid), i, x.sd[i], x.K) for i in x.W)

    def bind(x, who=None):
        x.sd |= {i: x.g.ask(i, "bind", hd=x.c[i]["hd"], cms=x.cms, draws=x.draws, total=x.total, file=x.file) for i in who or x.W}
        x.inputs = dict(cms=x.cms, draws=x.draws, digest=H(x.total), file=H(x.file))
        x.sk = stock_name(x.gid, x.S, x.W, *x.inputs.values())
        return x


class Session(Opened):
    def reveal(x, msg, O, approvers=None, told={}):
        """told changes the request for single workers."""
        g, k = x.g, x.g.k(x.gid)
        x.msg, x.O, x.mu, x.f, x.parts = msg, O, k["ring"].mu(k["pub"], msg), {}, {}
        [g.ask(p, "approve", gid=x.gid, W=x.W, msg=msg) for p in (set(x.S) - set(x.W) if approvers is None else approvers)]
        for i in x.W:
            req = dict(S=x.S, W=x.W, O=O, cms=x.cms, draws=x.draws, total=x.total, msg=msg, file=x.file) | told.get(i, {})
            got = g.ask(i, "reveal", hd=x.c[i]["hd"], **req)
            if got and g.r["gates"] == "gates" and g.r["base"] == "turns":
                aks = [g.n.have(g.p[i].ak(g.p[i].keys[x.gid], p, i, x.mu)) for p in req["S"] if p not in x.W]
                got = xor(got, flow(48, "gate", x.label(**{a: req[a] for a in ("S", "O", "draws")})["ssid"], i, req["S"], aks))
            x.sd[i] = got or NONE
        return x

    def label(x, **change):
        """The request of Carry, with the names that it gives."""
        req = dict(mu=x.mu, S=x.S, W=x.W, O=x.O, cms=x.cms, draws=x.draws, digest=H(x.total), file=H(x.file)) | change
        named = req | dict(file=req["file"] if x.g.p[1].uses("ssid names the file") else 0)
        return req | dict(ssid=x.g.p[1].ssid(x.g.k(x.gid), *named.values()))

    def sign(x, **more):
        g, k = x.g, x.g.k(x.gid)
        x.picks = [k["ring"].pick(k["pub"], x.mu, w, len(x.W), None, more.get("file", x.file)) for w in x.sums()]
        x.tildes = [p[0] if p else NONE for p in x.picks]
        for i in x.W:
            tags = {p: g.n.have(g.p[i].ak(g.p[i].keys[x.gid], p, i, x.mu)) for p in x.S if p not in x.W} if g.r["gates"] == "tags" else {}
            got = g.ask(i, "sign", hd=x.c[i]["hd"], sds=[x.sd[l] for l in x.W], tags=tags, **more) or dict(flags=[False] * x.K, parts={})
            x.f[i], x.parts[i] = got["flags"], got["parts"]
        x.passed = [j for j in range(x.K) if all(x.f[i][j] for i in x.W)]
        return x

    def respond(x, want, who=None):
        for i in who or x.W:
            x.parts[i] |= x.g.ask(i, "respond", hd=x.c[i]["hd"], want=want) or {}
        return x

    def carry(x, want, who=None, **change):
        req = {a: b for a, b in x.label().items() if a != "ssid"} | dict(tildes=x.tildes, want=want) | change
        return {l: x.g.ask(l, "carry", gid=x.gid, **req) for l in (set(x.O) - set(x.W) if who is None else who)}

    def run(x, msg, O, shat=None, most=4, **how):
        """All steps after Commit. Gives the number of signatures, or of releases if shat is left out."""
        if not x.ok:
            return 0
        x.reveal(msg, O, **how).sign()
        want = x.passed[:min(most, 2 if x.g.r["base"] == "ramp" else 4)] if x.g.r["rounds"] == 3 else [j for j, p in enumerate(x.picks) if p]
        if x.g.r["rounds"] == 3 and want:
            x.respond(want)
        got, lb = x.carry(want), H("challenges", x.label()["ssid"], x.tildes)
        done = [j for j in x.passed if all(j in x.parts[i] for i in x.W) and all(got.values())]
        return len(done) if shat is None else sum(x.g.packed(x.W, O, {i: x.parts[i][j] for i in x.W}, {l: got[l][j] for l in got}, shat, x.picks[j], msg, (lb, j)) for j in done)


class Listing:
    def __init__(y, g, at, msg, V, O, label=None, who=None, told={}):
        """at holds pairs of a stock and an index. The coin is the sum of the terms, if all of S send."""
        x, k = at[0][0], g.k()
        y.g, y.at, y.msg, y.V, y.O, y.S, y.W, y.label, y.mu = g, at, msg, V, O, x.S, x.W, label or g.n.rng.bytes(8), k["ring"].mu(k["pub"], msg)
        y.names = tuple((x.sk, j) for x, j in at)
        y.d1, y.tags, y.calls, y.picks, y.f, y.parts = g.p[1].d1(k, y.S, y.W, V, y.mu, y.label, y.names), {}, {}, {}, {}, {}
        req = dict(gid=g.gid, msg=msg, label=y.label, attempts=y.names, V=V, sds={x.sk: [x.sd[i] or NONE for i in x.W] for x, _ in at}, S=y.S, W=y.W)
        y.terms = {i: g.ask(i, "list", **req | told.get(i, {})) for i in who or y.S}
        y.coin = [sum(t) % P for t in zip(*y.terms.values())] if all(y.terms.values()) and set(y.terms) == set(y.S) else None

    def true(y):
        """The true coin, for the game only."""
        g, among = y.g, y.g.all if y.g.r["universe"] == "all" else y.S
        return [sum(t) % P for t in zip(*[[a * g.p[i].own(g.p[i].keys[g.gid], y.S, y.d1) for a in terms(among, t, g.r["f"] + 1)] for t, i in enumerate(among)])]

    def pick(y, a, coin):
        k, (x, j) = y.g.k(), y.at[a]
        return k["ring"].pick(k["pub"], y.mu, x.sums()[j], len(y.W), (y.d1, coin if y.g.p[1].uses("shift reads the coin") else 0, a), x.file)

    def vouch(y, coin, who=None, **change):
        for p in (set(y.S) - set(y.W) if who is None else who):
            got = y.g.ask(p, "vouch", **dict(gid=y.g.gid, coin=coin, mu=y.mu, label=y.label, attempts=y.names, V=y.V, S=y.S, W=y.W) | change) or {}
            y.tags |= {(p, i): t for i, t in got.items()}

    def stage(y, places, coin=None, first=True):
        coin = coin or y.coin
        if first and y.g.r["n"] <= 2 * y.g.r["f"]:
            y.vouch(coin)
        y.picks |= {a: y.pick(a, coin) for a in places}
        y.last = dict(coin=coin, places=places, tildes=[y.picks[a][0] if y.picks[a] else NONE for a in places])
        lb = y.g.p[1].stage_label(y.d1, coin, y.O, places, y.last["tildes"])
        y.calls |= {a: y.g.p[1].call(lb, a, y.at[a][1]) for a in places}
        got = [y.g.ask(i, "stage", gid=y.g.gid, d1=y.d1, O=y.O, places=places, coin=coin) or [False] * len(places) for i in y.W]
        return [a for a, *b in zip(places, *got) if all(b)]

    def answer(y, want):
        for i in y.W:
            y.parts.setdefault(i, {}).update(y.g.ask(i, "answer", gid=y.g.gid, d1=y.d1, want=want, tags={p: t for (p, l), t in y.tags.items() if l == i}) or {})
        return y.carry(want)

    def carry(y, want, who=None, **change):
        xs = list(dict.fromkeys(x for x, _ in y.at))
        req = dict(gid=y.g.gid, mu=y.mu, label=y.label, V=y.V, S=y.S, W=y.W, O=y.O, stocks=[x.inputs for x in xs], attempts=[(xs.index(x), j) for x, j in y.at], want=want) | y.last | change
        return {l: y.g.ask(l, "carry_list", **req) for l in (set(y.O) - set(y.W) if who is None else who)}

    def close(y): [y.g.ask(i, "close", gid=y.g.gid, d1=y.d1) for i in y.W]

    def run(y, places, shat=None, first=True, coin=None):
        want = y.stage(places, coin, first)[:4] if coin or y.coin else []
        got = y.answer(want) if want else {}
        done = [a for a in want if all(a in y.parts[i] for i in y.W) and all(got.values())]
        return len(done) if shat is None else sum(y.g.packed(y.W, y.O, {i: y.parts[i][a] for i in y.W}, {l: got[l][a] for l in got}, shat, y.picks[a], y.msg, y.calls[a]) for a in done)


class Pool:
    def __init__(z, g, S, workers, K=3, file=b"", told={}, first={}):
        salts = [g.ask(i, "salt", gid=g.gid) for i in S]
        names = {i: g.ask(i, "start", **dict(gid=g.gid, S=S, K=K, salts=salts, workers=workers if g.r["teams"] else (), file=file) | told.get(i, {})) for i in S}
        z.g, z.S, z.K, z.workers, z.file, z.pid = g, S, K, workers, file, names[min(set(S) - g.n.C)]
        z.ok = all(names.values()) and len({names[i] for i in S if i not in g.n.C}) == 1      # the ideal engine starts on one name
        if z.ok:
            got = [g.ask(i, "roots", pid=z.pid, **first) for i in S]
            z.shat = sum(v for v in got if v is not True and v is not None)

    def block(z, b, msg, V, lie=False, told={}, search=None):
        """One block. Gives True on a signature."""
        g, k, A = z.g, z.g.k(), z.workers[b % 2]
        ring, keepers = k["ring"], A[:g.r["f"] + 1]
        c = {i: g.ask(i, "commit", pid=z.pid, b=b) for i in A}
        if not all(c.values()):
            return False
        mu, cms, draws, total = ring.mu(k["pub"], msg), [c[i]["cm"] for i in A], [c[i]["draws"] for i in A], sum(c[i]["sw"] for i in A) % ring.mod
        got = {i: g.ask(i, "reveal", **dict(pid=z.pid, b=b, msg=msg, V=V, cms=cms, draws=draws, total=total) | told.get(i, {})) for i in z.S if i in A or i in V}
        sds = []
        for i in A:
            ct = g.p[i].lists[z.pid]["ct"].get(b, (b"",))[0]      # a public name, which the request gives
            cover = flow(48, "cover", ct, i, [g.n.have(g.p[i].gate(g.p[i].keys[g.gid], j, i, ct)) for j in V if j not in A])
            sds.append(xor(got[i] or NONE, cover) if i in keepers else got[i] or NONE)
        sums = total - sum(pad(k, i, sd, z.K) for i, sd in zip(A, sds))
        file = next(x for t in range(10**6) for x in [t.to_bytes(8, "big")] if (p := ring.pick(k["pub"], mu, sums[0], len(A), None, x)) and search(p[0])) if search else z.file
        [g.ask(i, "score", pid=z.pid, b=b, sds=sds, **(dict(file=file) if search else {})) for i in A]
        picks = [ring.pick(k["pub"], mu, w, len(A), None, file) for w in sums]
        j = next((j for j, p in enumerate(picks) if p and window(g.r, z.pid, b, j) != lie), None)
        if j is None:
            return False
        helper = dict(mu=mu, V=V, cms=cms, draws=draws, digest=H(total))
        out = {i: g.ask(i, "answer", pid=z.pid, b=b, j=j, tilde=picks[j][0], lie=lie, **({} if i in got else dict(helper=helper | told.get(i, {})))) for i in z.S}
        if not all(out.values()) or g.n.C:
            return False
        vw = H("view", ct, j, picks[j][0], lie)
        xi = {i: g.n.have(g.n.memo[vw, i]) for i in keepers}
        cover = lambda l, size: ring.stream(xi[l], ring.p1, size, "cover") if l in keepers else sum(ring.stream(xor(out[i]["seeds"][l], flow(32, "pad", xi[i], l)), ring.p1, size, "cover", l, i) for i in keepers)
        highs = [out[i]["high"] - (ring.stream(xi[i], ring.p2, ring.d, "lock") if i in keepers else 0) for i in A]
        return g.join(z.S, {l: out[l]["point"] - cover(l, len(out[l]["point"])) for l in z.S}, highs, z.shat, picks[j], msg, (vw, 0))
