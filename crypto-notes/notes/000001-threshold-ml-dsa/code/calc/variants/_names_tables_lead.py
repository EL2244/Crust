"""The honest coordinator of robust Frazil. It holds what was sent and public values, and no key."""
from _names_tables_party import *


class Event(Exception):
    pass


blob = lambda x, n: type(x) is bytes and len(x) == n
array = lambda x, shape, m: type(x) is np.ndarray and x.dtype == np.int64 and x.shape == shape and 0 <= x.min() and x.max() < m


class Lead:
    def __init__(c, W, size=4, audit=1, seed=0):
        c.W, c.size, c.audit, c.rng, c.plainly = W, size, audit, np.random.default_rng(seed), 0
        c.named, c.late, c.held, c.pool, c.kits, c.coins, c.why, c.hook, c.spent, c.misses, c.opened = set(), set(), {}, [], [], [], [], {}, 0, [], []

    def free(c): return tuple(j for j in c.W.all if j not in c.named | c.late)

    def blame(c, named, late, why):
        if set(named) | set(late):
            c.named |= set(named)
            c.late = (c.late | set(late)) - c.named
            c.why.append(why)
            raise Event

    def ask(c, among, f, why):
        got = {j: f(j) for j in among}
        c.blame((), [j for j, x in got.items() if x is None], why + ", silent")
        return got

    def malformed(c, got, ok):
        """The senders whose message has another form than its step asks."""
        def fits(j):
            try:
                return bool(ok(j, got[j]))
            except (AttributeError, IndexError, KeyError, TypeError, ValueError):
                return False
        return {j for j in got if not fits(j)} if "form of messages" not in c.W.drop else set()

    def read(c, got, ok, why):
        c.blame(c.malformed(got, ok), (), why + ", malformed")
        return got

    def accounts(c, kind, rows, proofs, why):
        W, late = c.W, {j for j in rows if proofs[j] is None}
        part = lambda R, X, ins, x: all(len(y) == 2 and all(map(R.form, y)) for y in ins) and (R.form(x) if X else ins == [] and x is None)
        named = c.malformed({j: proofs[j] for j in rows if j not in late}, lambda j, p: p.keys() == rows[j].keys() and all(part(RINGS[n], rows[j][n][0], *p[n]) for n in p))
        for j in [j for j in rows if j not in named | late]:
            sm = summary(W.kid, j, kind, rows[j], proofs[j])
            if sm is None or H(j, "summary", H(sm)) not in W.signed:
                late.add(j)
                continue
            vals = {l: v for l in W.all if l not in c.named for v in [W.p[l].values(sm)] if v is not None}
            off = c.malformed(vals, lambda l, v: v.keys() == rows[j].keys() and all(RINGS[n].form(x) for n, x in v.items()))
            named, vals = named | off, {l: v for l, v in vals.items() if l not in off}
            for ring in rows[j]:
                pts, off = decode(RINGS[ring], {l: v[ring] for l, v in vals.items()}, W.f)
                named |= set(off) | ({j} if RINGS[ring].at(pts, j) != RINGS[ring].zero else set())
        c.blame(named, late, why)

    def fit(c, R, pts, wire, why):
        """Points that all send: true if they fit, else accounts."""
        c.read(pts, lambda j, v: R.form(v), why)
        part = dict(list(pts.items())[:c.W.f + 1])
        if any(R.at(part, j) != v for j, v in pts.items()):
            rows = {j: {R.name: ([], [], (wire[0], R.sub(wire[1], v)))} for j, v in pts.items()}
            c.accounts("point", rows, {j: c.W.p[j].account("point", rows[j]) for j in rows}, why)
            raise AssertionError("a misfit with no name")
        return part

    def batch(c, P=None, K=None):
        W, P = c.W, P or c.free()
        rid = H("rid", c.rng.bytes(32))
        names = W.batch(P, rid, c.size, 3 * c.size, c.size)
        A = [x for x in names if x[1] == "attempt"]
        c.kits += [x for x in names if x[1] == "kit"]
        c.coins += [x for x in names if x[1] == "coin"]
        roots = c.read(c.ask(P, lambda j: W.p[j].root(A), "root"), lambda j, x: blob(x, 64), "root")
        K = tuple(A[i] for i in sorted(c.rng.choice(len(A), c.audit, replace=False))) if K is None else K(A)
        hs = c.read(c.ask(P, lambda j: W.p[j].tally_commit(rid, K), "tally"), lambda j, x: blob(x, 64), "tally")
        root, g = H("troot", [hs[j] for j in sorted(P)]), tally_digest(W, rid, K)
        ent = c.read(c.ask(P, lambda j: W.p[j].reveal(rid, root), "reveal"), lambda j, x: RK.form(x[0]) and blob(x[1], 32) and H("commit", rid, g, j, *x) == hs[j], "reveal")
        for j in P:
            W.p[j].verdict(rid, ent)
        if not passes(P, rid, g, root, ent):      # the coordinator reads the verdict from the list
            rows = {j: {"K": ([], [], (word_wire(rid, g, P, j)[0], ent[j][0]))} for j in P}
            c.accounts("tally", rows, {j: W.p[j].account("tally", rows[j]) for j in P}, "tally")
            raise AssertionError("a failed tally with no name")
        got = c.read(c.ask(P, lambda j: W.p[j].after(rid, A), "commit"), lambda j, m: set(m) == {a for a in A if j in W.members(a)} and all(c.formed(a, j, x, a in K) for a, x in m.items()), "commit")
        leaves = {a: {j: W.leaf(a, j, *got[j][a]) for j in W.members(a)} for a in A if a not in K}
        for a in K:
            leaves[a] = c.replay(a, P, {j: got[j][a] for j in W.members(a)})
        if "root" not in W.drop:
            c.blame([j for j in P if roots[j] != H("root", j, [leaves[a][j] for a in A if j in W.members(a)], "")], (), "root differs")
        for a in A:
            if a not in K:
                c.sum_up(a, {j: got[j][a][1] for j in W.members(a)})
                for j in P:
                    W.p[j].take(a, c.held[a]["w"])
                c.pool.append(a)
        return A, K

    def formed(c, a, j, m, audit):
        """The form of Commit and of (A1)."""
        W = c.W
        parts = {part: x for part, size, x in (("x1", W.C.T1, ((1280,), Q, 2 ** 17)), ("x2", W.C.T2, ((1536,), 2 ** W.C.r, 2 ** 16))) if j in W.panel(a, size)}
        if not audit:
            return len(m) == 2 and blob(m[0], 32) and m[1].keys() == parts.keys() and all(array(m[1][x], n, top) for x, (n, top, _) in parts.items())
        return (blob(m["salt"], 32) and RK.form(m["eta"]) and set(m["keys"]) == set(W.members(a)) - {j} and all(map(RK.form, m["keys"].values()))
                and m["cen"].keys() == parts.keys() and all(array(m["cen"][x], n, top) for x, (n, _, top) in parts.items()) and array(m["mu"], (1280,), Q))

    def sum_up(c, a, sent):
        W, C = c.W, c.W.C
        e, J = sum(m.get("x1", 0) for m in sent.values()) % Q, sum(m["x2"] for m in sent.values()) % 2 ** C.r
        c.held[a] = dict(e=e, J=J, w=rd(((Q * (2 * J + C.T2) + 2 ** C.r >> C.r + 1) + W.K.A.times(e)) % Q))

    def replay(c, a, P, op):
        W, C, seed, bad = c.W, c.W.C, c.rng.bytes(32), set()
        s = c.read(c.ask(P, lambda j: W.p[j].sums(a, seed), "sums"), lambda j, m: array(m["x1"], (64, 3), 2 ** 17) and array(m["x2"], (64, 3), 2 ** 16)
                   and len(m["mu"]) == 3 and all(map(RQ.form, m["mu"])) and RK.form(m["keys"]), "sums")
        for part, n, count, k, size in (("x1", 17, 1280, C.k1, C.T1), ("x2", 16, 1536, C.k2, C.T2)):
            chi, R, Pn = weights(seed, 64, count, 2 ** n), RG[n], W.panel(a, size)
            base = P[:W.f + 1]
            for j in P[W.f + 1:]:
                guess = sum(gmul(s[u][part], np.array(gwt(tuple(v for v in base if v != u), j, u, n)), n) for u in base) % 2 ** n
                for t in np.flatnonzero((guess != s[j][part]).any(1))[:1]:
                    c.fit(R, {u: tuple(int(x) for x in s[u][part][t]) for u in P}, x_wires(W, a, part, n, count, seed)[t], "sum on x")
            for j in Pn:
                want = gmul(s[j][part] * k % 2 ** n, np.array(gwt(tuple(u for u in Pn if u != j), 0, j, n)), n)[:, 0]
                if (chi @ op[j]["cen"][part] % 2 ** n != want).any():
                    bad.add(j)
        for t in range(3):
            c.fit(RQ, {j: s[j]["mu"][t] for j in P}, ([(1, ("musum", a, seed, t))], 0), "sum on mu")
            bad |= {j for j in op if int((weights(seed, 3, 1280, Q)[t] * op[j]["mu"] % Q).sum() % Q) != s[j]["mu"][t]}
        c.blame(bad, (), "centres or points of mu")
        total = RK.at(c.fit(RK, {j: s[j]["keys"] for j in P}, (key_sum(W, a, seed), 0), "sum on keys"), 0)
        claims = {label: [op[j]["eta"] if len(ex) == 1 else op[j]["keys"][sum(ex) - j] for j in ex] for label, ex in key_list(W, a)}
        if any(len(set(v)) > 1 for v in claims.values()) or RK.sum(kmul(kval(seed, label), v[0]) for label, v in claims.items()) != total:
            for label, ex in key_list(W, a):
                pts = c.ask(P, lambda j: W.p[j].single(a, label, ex), "single key")
                true = RK.at(c.fit(RK, pts, ([(1, ("w", "K", label, ex, 0))], 0), "single key"), 0)
                bad |= {j for j, v in zip(ex, claims[label]) if v != true}
            c.blame(bad, (), "a false key")
        pads = lambda j: op[j]["pads"] if "term keys" in W.drop else {l: W.pads(a, j, l, k) for l, k in op[j]["keys"].items()}
        return {j: W.leaf(a, j, op[j]["salt"], W.form(a, j, op[j]["cen"], op[j]["mu"], op[j]["eta"], pads(j))) for j in op}

    def start(c, S_, msg, coin, pos):
        W = c.W
        R = W.view(S_, message_representative(W.K.pk, msg), coin, pos, [c.held[a]["w"] for a, _ in pos])
        R.update(msg=msg, got={j: {} for j in S_}, ch={}, bodies={}, tags={}, keys={}, locked={}, h=0, chat={})
        c.now = R
        got = c.ask(S_, lambda j: W.p[j].start(S_, msg, coin, pos), "list")
        if "list" in c.hook:
            c.hook["list"](R, got)
        c.read(got, lambda j, m: m.keys() == {("coin", 0), ("coin", 1)} and all(map(RK.form, m.values())), "list")
        for j, m in got.items():
            R["got"][j].update(m)
        R["reply"] = [RK.sum(m["coin", t] for m in got.values()) for t in (0, 1)]
        return R

    def ring(c, name): return RP if name[0] in ("xp", "mask") else RK
    def total(c, R, name): return c.ring(name).sum(R["got"][j][name] for j in R["S"])

    def stepped(c, R, st, m):
        """The form of an answer to Step."""
        W, S_, now = c.W, R["S"], st["now"]
        want = {("xi", l) for l in S_ if st["first"]} | {("xp", now[0], g, t) for g in S_[:W.f + 1] for t in range(6) if now} | {("mask", i) for i in st["new"]}
        size = 32 * W.T + 8 * -(-1280 // len(W.lanes))
        return (m["clear"].keys() == want and all(c.ring(x).form(v) for x, v in m["clear"].items())
                and m["body"].keys() == set(now) and all(blob(x, size) for x in m["body"].values())
                and m["tags"].keys() == set(now) | ({"ch"} if now else set()) and all(len(m["tags"][i]) == 2 and all(blob(x, 16) for x in m["tags"][i]) for i in now) and (not now or blob(m["tags"]["ch"], 16)))

    def step(c, R, count):
        W, reply = c.W, R["reply"]
        got = c.ask(R["S"], lambda j: W.p[j].step(R["coin"], reply, count), "step")
        if not W.advance(R, reply, count):
            c.read(got, lambda j, m: m == "none", "step")
            return False
        st = R["steps"][-1]
        c.read(got, lambda j, m: c.stepped(R, st, m), "step")
        for j, m in got.items():
            R["got"][j].update(m["clear"])
            for i in st["now"]:
                R["bodies"][i, j], R["tags"][i, j] = m["body"][i], m["tags"][i]
            R["tags"]["ch", st["now"][0] if st["now"] else None, j] = m["tags"].get("ch")
        R["reply"] = [c.total(R, ("mask", i)) for i in st["new"]]
        return True

    def open(c, R, i):
        """Opens position i: b, or a dispute."""
        W, st = c.W, next(x for x in R["steps"] if i in x["now"])
        S_, d = R["S"], st["d"]
        if i == st["now"][0]:
            if st["first"]:
                R["ch"] = {l: H("chain", R["d1"], l, c.total(R, ("xi", l))) for l in S_}
            for g in S_[:W.f + 1]:
                R["ch"][g] = H(R["ch"][g], [c.total(R, ("xp", i, g, t)) for t in range(6)])
            miss = [l for l in S_ if R["tags"]["ch", i, l] != tag(d, i, l, "ch", R["ch"][l])]
            if miss:
                c.dispute(R, miss, "chain tag")
        for j in S_:
            data = xor(R["bodies"][i, j], flow(len(R["bodies"][i, j]), "body", d, i, R["ch"][j]))
            R["got"][j].update({("seed", i, l): v for l, v in zip(S_, unser(data[:32 * W.T], [0] * W.T))})
            R["locked"][i, j] = data[32 * W.T:]
        R["h"], R["chat"] = i + 1, dict(R["ch"])
        keys = R["keys"][i] = {l: c.total(R, ("seed", i, l)) for l in S_}
        show = [{l for l in S_ if R["tags"][i, l][b] == tag(d, i, l, "k%d" % b, keys[l])} for b in (0, 1)]
        b = int(len(show[1]) > W.f)
        if len(show[b]) < W.T:
            c.dispute(R, [l for l in S_ if l not in show[b]], "seed tag")
        R["ch"] = {l: H(R["ch"][l], keys[l]) for l in S_}
        return b

    def dispute(c, R, miss, why):
        W, S_, h, dl = c.W, R["S"], R["h"], H(sorted(map(repr, R["got"].items())))
        got = c.ask(S_, lambda j: W.p[j].dispute(R["coin"], h, dl, R["chat"].get(j), R["got"][j]), "dispute")
        c.read(got, lambda j, m: m[0].keys() == {(ring, l) for ring in ("K", "P") for l in S_ if l != j} and all(RINGS[x[0]].form(v) for x, v in m[0].items()) and m[1] is not None, "dispute")
        pl = places(R, h)
        tg, stag = tags_of(W, R["d"], h, dl)
        for a, b in combinations(S_, 2):
            for ring in ("K", "P"):
                va, vb = got[a][0][ring, b], got[b][0][ring, a]
                if va != vb:
                    W.p[a].claim(R["coin"], ring, b), W.p[b].claim(R["coin"], ring, a)
                    parts = R["d"], h, dl, count_of(pl, ring)
                    if "form of messages" not in W.drop:
                        c.blame((), [x for x, v in ((a, va), (b, vb)) if H(x, "claim", pair_digest(W, a, b, ring, *parts), v) not in W.signed], "claim, silent")
                    pts = {l: v for l in W.all if l not in c.named for v in [W.p[l].key_points(a, b, ring, parts, va, vb)] if v is not None}
                    c.read(pts, lambda l, v: len(v) == 2 and RK.form(v[0]) and RINGS[ring].form(v[1]), "key points")
                    (pk, off), (pr, off2) = decode(RK, {l: v[0] for l, v in pts.items()}, W.f), decode(RINGS[ring], {l: v[1] for l, v in pts.items()}, W.f)
                    c.opened.append((a, b))
                    true = RINGS[ring].sub(sketch(H("layer", RK.at(pk, 0)), RINGS[ring], pl, tg, a, b), RINGS[ring].at(pr, 0))
                    c.blame([x for x, v in ((a, va), (b, vb)) if v != true] + off + off2, (), "sketch")
        rows = {j: statement(R, j, pl, tg, stag, R["got"][j], got[j][0]) for j in S_}
        c.accounts("dispute", rows, {j: got[j][1] for j in S_}, "account after " + why)
        c.blame(miss, (), why)

    def points(c, R, i):
        d = next(x for x in R["steps"] if i in x["now"])["d"]
        return {j: np.frombuffer(xor(R["locked"][i, j], flow(len(R["locked"][i, j]), "lock", d, i, j, R["keys"][i][j])), np.int64) % Q for j in R["S"]}

    def lanes(c, pts):
        W, n = c.W, len(c.W.lanes)
        out = np.zeros(len(next(iter(pts.values()))) * n, np.int64)
        for t, at in enumerate(W.lanes):
            out[t::n] = sum(lagrange(j, tuple(pts), Q, at) * p % Q for j, p in pts.items()) % Q
        return out[:1280]

    def plain(c, pts):
        W, n, out = c.W, len(c.W.lanes), np.zeros(1280, np.int64)
        for t, at in enumerate(W.lanes):
            out[t::n] = sum(lagrange(j, tuple(pts), Q, at) * p[t::n] % Q for j, p in pts.items()) % Q
        return out

    def finish(c, R, i, v): return c.W.K.finish(R["msg"], v + c.held[R["pos"][i][0]]["e"] + R["pick"][i][0], *R["pick"][i][1:4])

    def lane_sums(c, R, i, among, mine, why):
        """(Z1). mine(j, chi, sums) says whether the points of j meet its sums under one row of weights."""
        W, seed = c.W, c.rng.bytes(32)
        got = c.ask(among, lambda j: W.p[j].bare(R["coin"], i, R["keys"][i][j], seed), "lane sums")
        c.read(got, lambda j, m: m.keys() == {(t, u) for t in range(3) for u in range(len(W.lanes))}, "lane sums")
        for t in range(3):
            for u in range(len(W.lanes)):
                c.fit(RQ, {j: got[j][t, u] for j in among}, ([(1, ("lane", R["pos"][i][0], R["cw"][i][0], seed, t, u))], 0), "lane sums")
        chi = weights(seed, 3, 1280, Q)
        c.blame([j for j in among if not all(mine(j, chi[t], [got[j][t, u] for u in range(len(W.lanes))]) for t in range(3))], (), why)

    def tested(c, R, i, pts):
        """(Z1), and (Z2) after an event."""
        W, n = c.W, len(c.W.lanes)
        dot = lambda chi, x: int((chi[:len(x)] * x % Q).sum() % Q)
        try:
            c.lane_sums(R, i, R["S"], lambda j, chi, w: sum(lagrange(at, W.lanes, Q, j) * x for at, x in zip(W.lanes, w)) % Q == dot(chi, pts[j]), "response")
            return None
        except Event:
            pass
        got = {j: W.p[j].bare(R["coin"], i, R["keys"][i][j]) for j in R["S"] if j in c.free()}
        c.late |= {j for j, v in got.items() if v is None}
        got = {j: v for j, v in got.items() if v is not None}
        try:
            c.read(got, lambda j, v: array(v, (1280,), Q), "plain points")
        except Event:
            got = {j: v for j, v in got.items() if j not in c.named}
        if len({c.plain({j: got[j] for j in part}).tobytes() for part in combinations(got, W.f + 1)}) > 1:
            try:
                c.lane_sums(R, i, tuple(got), lambda j, chi, w: all(x == dot(chi, got[j][u::n]) for u, x in enumerate(w)), "plain points")
            except Event:
                pass
        sig = c.finish(R, i, c.plain({j: got[j] for j in [j for j in got if j in c.free()][:W.f + 1]}))
        c.plainly += bool(sig)
        return sig

    def stock(c, n):
        """Signers, and items whose lists of preparers hold them."""
        W, av = c.W, c.free()
        for S_ in map(tuple, c.rng.permutation(list(combinations(av, W.T))).tolist()):
            ok = lambda xs: [x for x in xs if set(S_) <= set(W.prep[x[0]])]
            A, Ks, Cs = ok(c.pool), ok(c.kits), ok(c.coins)
            if len(A) >= n and len(Ks) >= n and Cs:
                return S_, Cs[0], list(zip(A[:n], Ks[:n]))

    def run(c, msg, S_, coin, pos, width=2):
        """One list. Gives a signature or None."""
        W, keep = c.W, []
        try:
            R, at = c.start(S_, msg, coin, pos), 0
            ok = c.step(R, min(width, len(pos)))
            while ok and R["last"]:
                now = R["last"]
                ok = c.step(R, min(width, len(pos) - R["at"]))
                for i in now if ok else ():
                    if c.open(R, i):
                        pts = c.points(R, i)
                        assert all(W.p[j].reclaim(coin, i, R["keys"][i][j]) or W.p[j].corrupt for j in S_)
                        keep = [x for n, (a, k) in enumerate(pos) if n > i for x in ([a, k] if n >= R["at"] else [a])]
                        sig = c.finish(R, i, c.lanes(pts))
                        if not sig:
                            sig = c.tested(R, i, pts)
                            c.misses += [] if sig else [pos[i][0]]
                        return sig
            if not ok:
                c.dispute(R, [], "none")
        except Event:
            pass
        finally:
            gone = {coin} | {x for p in pos for x in p} - set(keep)
            c.spent += sum(x[1] == "attempt" for x in gone)
            c.pool, c.kits, c.coins = ([x for x in xs if x not in gone] for xs in (c.pool, c.kits, c.coins))
            for p in W.p.values():
                p.close(coin)
                for x in gone:
                    if x in p.items:
                        p.items[x] = dict(state="spent")

    def sign(c, msg, n=4):
        for _ in range(60):
            x = c.stock(n)
            if x is None:
                try:
                    c.batch()
                except Event:
                    pass
                continue
            sig = c.run(msg, *x)
            if sig:
                return sig
