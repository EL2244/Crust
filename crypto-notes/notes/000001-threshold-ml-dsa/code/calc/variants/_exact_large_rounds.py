"""Runs with locks on packed wires (proofs/exact-large-rounds.md), among seven parties with two slots and four lanes.

Ideal: key generation, batches and turns. Their circuits run on values, and a trusted party deals the points, pair keys and lock keys.
Real: each step after the message. A party keeps its own points, states and keys, and sends its terms under pads and under the keys of its lists.
A rule in 'drop' is left out by all parties. A pair (lock, place) takes this lock off the list of this place only, and ("row", place) takes rows off lock 1.
A false proof changes nothing here.
"""
from functools import lru_cache

from _exact_large import *
from _large_rings import H, Ring, solve2

M, F, KAPPA = 7, 2, 2
B, Pp, Qq = Ring("B", 2), Ring("p", p), Ring("q", Q)
ALL, BIT = tuple(range(M)), np.arange(256)[:, None] >> np.arange(8) & 1
byte = lambda v: (np.asarray(v) << np.arange(8)).sum(-1).astype(np.uint8)
MUL = byte(B.mul(BIT[:, None], BIT[None]))
OUT, INN, THETA = (BIT @ B.OUT % 2).T.astype(np.uint8), byte(B.IN), byte(B.OUT.T @ B.dual % 2)      # out of a byte by lane, in of a lane, and out as a trace
GAM = np.eye(72, dtype=np.int64).reshape(72, 9, 8)      # elements of the check field that are independent over GF(2)
PLACE = {"w": (24, 6, 5), "K": (24, 5, 5), "F": (16, 5, 4)}      # on a turned key: values of h, and bits of the two digits
BLOCKS = {"B": 8, "p": 25}
hints = lambda u, e, w: np.where(e > 0, u < e, (e < 0) & (u >= G + e + (w == 0)))
word = lambda top: (top.reshape(4, -1).astype(np.int64) << np.arange(4)[:, None]).sum(0)
xor = lambda a, axis: np.bitwise_xor.reduce(a, axis)


class Stop(Exception):
    pass


@lru_cache(None)
def wt(R, panel, s):
    """Lagrange weights of a panel at a slot. Slots stand at 0 and 1, and party j at j + 2."""
    return dict(zip(panel, R.lagrange(np.array([R.at(j + 2) for j in panel]), np.array([R.at(s)]))[0]))


@lru_cache(None)
def spread(R, k): return R.lagrange(np.array([R.at(i) for i in range(k)] + [R.at(j + 2) for j in range(F)]), np.array([R.at(j + 2) for j in ALL]))


@lru_cache(None)
def nodes(R, b):
    at = np.array([R.at(i) for i in range(2 * b + 1)])
    return at, R.lagrange(at[:b + 1], at[b + 1:])


@lru_cache(4096)
def basis(R, k, z):
    """Lagrange weights at z over the first k nodes, in the check field."""
    z, at = np.frombuffer(z, np.int64).reshape(R.e, R.w), np.array([R.at(i) for i in range(k)])
    d = (z - R.up(at)) % R.mod; pre, suf = [R.up(R.one)], [R.up(R.one)]
    for i in range(k - 1): pre.append(R.lm(pre[-1], d[i])); suf.append(R.lm(suf[-1], d[k - 1 - i]))
    return R.sl(lows(R, k), R.lm(np.array(pre), np.array(suf[::-1])))


@lru_cache(None)
def lows(R, k):
    at, out = np.array([R.at(i) for i in range(k)]), []
    for i in range(k):
        x = R.one
        for t in range(k):
            if t != i: x = R.mul(x, (at[i] - at[t]) % R.mod)
        out.append(R.inv(x))
    return np.array(out)


def inverse(x):      # in the check field for bits
    rows = B.lm(GAM, x).reshape(72, 72)
    return B.inverse(rows)[0].reshape(9, 8)


left = lambda R, z: R.wm(R.eps, z[..., None, :, :] * R.one[:, None, None])      # a whole value times epsilon
stream = lambda R, shape, g, name, j, keys: R.rnd(shape, "shut", g, name, j, *keys)
PADS = {}


def pad(R, shape, j, l, name, g, pair):
    key = (pair, name, g)
    if key not in PADS:
        if len(PADS) > 4000: PADS.clear()
        PADS[key] = R.rnd(shape, "pad", R.name, *key)
    return PADS[key] if j < l else -PADS[key]


def lock_key(R, own, kid, digest, place, j, fresh): return R.rnd((R.e, R.w), own, "lockkey", kid, digest, place, R.name, j, fresh)


def over(parts, om):
    """The sum of (weight (x) theta) times a wire, for parts (points, lane)."""
    return sum(np.einsum("ity,ir->rty", om, BIT[MUL[THETA[b], x]]) for x, b in parts) % 2


class Party:
    def __init__(s, group, j, req, drop, fresh=None):
        s.G, s.j, s.req, s.drop, s.mem, s.places, s.r, s.own, s.log, s.fresh = group, j, req, drop, group.mem[j], [], 0, {}, {}, fresh or group.rng.bytes(32)

    def put(s, kind, R, name, shape, senders, term, needs=(), public=False, pads=True, keep=None, shut=None, view=True):
        x = Box(kind=kind, R=R, name=name, shut=shut or name, view=s.g if view else b"", shape=shape, senders=senders, g=s.g, public=public or kind == "tell", msg=None, used=[], e=None)
        if s.j in senders:
            x.msg = (term() + sum(pad(R, shape, s.j, l, name, x.view, s.mem["pair"][l]) for l in senders if l != s.j and pads)) % R.mod
            if keep is None or s.j in keep: x.used = [n for n in needs if n[0] not in s.drop and (n[0], name[0]) not in s.drop and n in s.own]
            if x.used: x.msg = (x.msg + stream(R, shape, s.g, x.shut, s.j, [s.own[n] for n in x.used])) % R.mod
        s.places.append(x); return x

    def tell(s, R, name, n): return s.put("tell", R, name, (n,), (), None)

    def round(s):
        out, s.places, s.r = s.places, [], s.r + 1
        told = yield out
        for x in out:
            if x.public: x.e = np.array(told[x.name]); s.g = H(s.g, x.name, x.e, size=64)

    def coin(s, R, shape, *label): return R.rnd(shape + (R.e, R.w), "coin", R.name, s.g, *label)
    def bits(s, parts, prods, slot, panel):
        L = int(byte(wt(B, panel, slot)[s.j]))
        return sum(OUT[b][MUL[L, x]] for x, b in list(parts) + [(MUL[x, y], b) for x, y, b in prods]).astype(np.int64) % 2
    def res(s, R, x, slot, panel): return x * int(wt(R, panel, slot)[s.j][0]) % R.mod

    def lock(s, R, name, tested, blind, needs, keep):
        """tested: this party's point of the tested value, with its weights. Each keeper adds a key from its lock key to its own term."""
        place = (name[0], s.pos[name[1]] if name[0] == "joint" or "attempt of a key" in s.drop else name[1])      # a joint lock names its block
        s.log["label", name] = label = (b"" if "digest of a key" in s.drop else s.g, "" if "place of a key" in s.drop else place)
        if s.j in keep: s.own[name] = lock_key(R, s.mem["own"], s.G.kid, *label, s.j, b"" if "bytes of a key" in s.drop else s.fresh)
        terms = tested if blind is None else [(tested, blind)]      # a joint lock has a term for each attempt of its block
        for i, g in enumerate(keep):
            at = 0 if "a blind for each keeper" in s.drop else i
            s.put("key", R, (name, g), (R.e, R.w), ALL, lambda: sum(R.txy(beta[at], d) for d, beta in terms) + (s.own[name] if s.j == g else 0), needs, keep=s.shuts(keep))

    def reverse(s, name, m, keys, needs, keep):
        if s.j in keep: s.own[name] = keys.value
        for i, g in enumerate(keep): s.put("key", B, (name, g), (9, 8), ALL, lambda: B.txy(keys.points[i], m), needs, keep=s.shuts(keep))

    def shuts(s, keep): return keep if "same keepers" in s.drop else None      # under the rule all keys lie with the keepers of the run

    def join(s, R, rows, a):
        """Entries and the linear part of the rows, under weights from the newest digest."""
        X, Y, lin = [], [], np.zeros((R.w, R.e, R.w), np.int64)
        for i, (name, parts, prods) in enumerate(rows):
            if name[0] == "fetch":
                vb, e, kept = parts; al, be = s.coin(R, (len(vb),), "rows", a, i), s.coin(R, (len(e),), "columns", a, i); s.log["weights", a, name] = al
                X.append(np.einsum("jk,jtw->ktw", vb, al)[:, None] % p); Y.append(np.einsum("hk,htw->ktw", e, be)[:, None] % p)
                lin = lin - R.lm(al, np.einsum("jh,htw->jtw", kept, be) % p).sum(0)[None]; continue
            om = s.coin(R, (len(parts[0][0] if R is B else parts),), "rows", a, i); s.log["weights", a, name] = om
            if R is B:
                lin = lin + over(parts, om)
                for x, y, b in prods: X.append(BIT[MUL[THETA[b], x]][:, :, None, None] * om[:, None]); Y.append(B.right(BIT[y]))
            else:
                lin = lin + (om * parts[:, None, None] % R.mod).sum(0)[None]
                for x, y in prods: X.append((om * x[:, None, None] % R.mod)[:, None]); Y.append(R.right(y[:, None]))
        return X, Y, lin % R.mod

    def tested(s, a, rows):
        """The tested values of lock 1. Rows with products take a short check in the slot of the attempt."""
        A, run, out = s.mem[a], {}, {}
        for R in (B, Pp):
            X, Y, lin = s.join(R, rows[R], a)
            if not X: continue
            b, kit = s.req["fix"]["levels"][R.name], A.kit[R]
            X, Y = np.concatenate(X + [lin[None]]), np.concatenate(Y + [R.right(R.one)[None]]); m = -(-len(X) // b)
            fill = np.zeros((b * m - len(X),) + X.shape[1:], np.int64); x0 = kit.x0[:m] * ("block x0" not in s.drop)
            X, Y = (np.concatenate([v, fill, t]).reshape((b + 1, m) + X.shape[1:]) for v, t in ((X, x0), (Y, 0 * x0)))
            ext, L, use = nodes(R, b)[1], wt(R, ALL, A.s)[s.j], [t for t in range(1, 2 * b + 1) if t != b]
            at = lambda v, t: v[t] if t <= b else R.sl(ext[t - b - 1][:, None, None], v).sum(0) % R.mod
            term = lambda: np.array([R.txy(R.sw(L, at(X, t)), at(Y, t)).sum(0) for t in use]) - R.sl(L, kit.level[:2 * b - 1])
            run[R] = Box(X=X, Y=Y, b=b, m=m, L=L, G=s.put("kept", R, ("level", R.name, a), (2 * b - 1, R.e, R.w), ALL, term, public=True))
        if run:
            yield from s.round()
            for R, t in run.items():
                z = s.coin(R, (), "level", a)
                if (R.up(nodes(R, t.b)[0]) == z).all((1, 2)).any(): raise Stop("coin")
                z = z.tobytes(); t.wide = basis(R, 2 * t.b + 1, z); kept, zero = (A.kit[R].level[:2 * t.b - 1] + t.G.e) % R.mod, np.zeros((1, R.e, R.w), np.int64)
                t.Z = R.lm(t.wide, np.r_[-kept[:t.b - 1].sum(0)[None] % R.mod, kept[:t.b - 1], zero, kept[t.b - 1:]]).sum(0) % R.mod
                t.ell = basis(R, t.b + 1, z); t.X, t.Y = (R.lm(t.ell[:, None, None], v).sum(0) % R.mod for v in (t.X, t.Y)); s.log["fold", R.name] = t
                t.x = s.put("open", R, ("open", R.name, a), t.X.shape, ALL, lambda: R.sw(t.L, t.X), public=True)
            yield from s.round()
        for R in (B, Pp):
            if R not in run: d = s.join(R, rows[R], a)[2]
            else:
                t = run[R]; gap = (t.X - t.x.e) % R.mod
                one = R.lm(s.coin(R, (t.m, 1), "vector", a), gap) if "wide weights" in s.drop else R.wm(s.coin(R, (t.m, R.w), "vector", a), gap)
                d = (one.sum(0) + R.lm(s.coin(R, (), "last", a), (R.wm(t.x.e, t.Y).sum(0) - left(R, t.Z)) % R.mod)) % R.mod
            out[R] = R.sw(wt(R, ALL, A.s)[s.j], d)
        return out

    def go(s, omega):
        req, mem, pub = s.req, s.mem, s.G
        fix, gate, key, proof = req["fix"], mem.get(req["gate"]), mem["key"], mem["proof"]
        turn, staged, eager, chain, ride = (fix[x] for x in ("turn", "staged", "eager", "chain", "ride"))
        named, taken, links, R_ = [a for block in req["blocks"] for a in block], [], [], 2**BITS - 1
        s.pos = {a: (n, i) for n, block in enumerate(req["blocks"]) for i, a in enumerate(block)}
        def take(block, state):
            if any(mem[a].state != "ready" for a in block): raise Stop("request")
            for a in block: mem[a].state, mem[a].waits = state, s.g0
            taken.extend(block)
        loose = "same keepers" in s.drop or "same keepers, all shut" in s.drop
        if len(set(named)) < len(named) or any(a not in mem for a in named) or len({mem[a].keep for a in named}) > 1 and not loose: raise Stop("request")
        if gate is None or gate.state != "free" or len(req["S"]) != 5 or len(set(req["S"])) != 5 or not set(req["S"]) <= set(ALL) or s.j in req["S"] and req["M"] not in mem["approved"]: raise Stop("request")
        s.g = s.g0 = H("run", req["S"], req["M"], req["blocks"], req["gate"], sorted(fix.items(), key=str), [mem[a].last for a in named], size=64)
        take(req["blocks"][0], "running"); gate.state, s.closed, mu = "locked", False, message_rep(pub.pk, req["M"])
        keeper, view = s.j in mem[named[0]].keep, "digest of a hidden pad" not in s.drop
        panel = lambda a: fix["panel"] if "panel holds the keepers" in s.drop else tuple(sorted(mem[a].keep + (max(set(ALL) - set(mem[a].keep)),)))
        def tops(block, needs):
            for a in block:
                who, slot = ALL if needs else req["S"], fix["slot"] if "slot of Top" in s.drop else mem[a].s
                s.put("open", B, ("top", a), (6144,), who, lambda: s.bits([(mem[a].w1, mem[a].b)], [], slot, who), needs, keep=s.shuts(mem[a].keep))
            return [s.tell(B, ("told top", a), 6144) for a in block]
        try:
            told = tops(req["blocks"][0], []); yield from s.round()
            for n, block in enumerate(req["blocks"]):
                at = {}
                for a, t in zip(block, told):
                    A = mem[a]; K = mem[A.K]
                    if n and ride and (A.state not in ("waits", "rides") or A.waits != s.g0) or (K.state, K.att) != ("bound", a): raise Stop("the attempt no longer waits")
                    A.state = "running"; w1 = word(t.e); ct = challenge(mu, w1); c = sample_in_ball(ct)
                    parts = {"w": A.w, "K": Box(**(vars(K.slots) | ({} if staged else vars(A.Kmask)))), "F": Box(**(vars(A.F.slots) | vars(A.Fmask)))}
                    parts["K"].fetch = K.slots.fetch if "masks of Fetch" in s.drop else A.Kfetch
                    at[a] = Box(w1=w1, ct=ct, c=c, parts=parts, Y={}, v={}, rows={B: [(("top",), [(A.w1 ^ INN[A.b] * t.e.astype(np.uint8), A.b)], [])], Pp: []})
                def fetch(a, x):
                    T, S = at[a], at[a].parts[x]; b0, b1 = RAW[x][4]; h = -(-RAW[x][1] // 2**b0); e = np.zeros(h << b0, np.int64)
                    e[S.map] = times(T.c, key.p2, p).ravel() if x == "w" else times(T.c, key.p1, p).ravel()[slice(0, 768) if x == "K" else slice(768, None)]
                    hot = lambda pw, th, k: np.einsum("ji,jik->jk", pw, LAGRANGE[k][:, np.arange(2**k) ^ th[:, None]].transpose(1, 0, 2)) % p
                    S = T.parts[x] = Box(**(vars(S) | dict(va=hot(S.pa, S.ta, b1)[:, :h], vb=hot(S.pb, S.tb, b0), e=e.reshape(h, -1), fetch=S.fetch[:, :h])))
                    T.Y[x] = s.put("kept", Pp, ("fetch", x, a), S.fetch.shape, ALL, lambda: s.res(Pp, (S.vb @ S.e.T - S.fetch) % p, mem[a].s, ALL), public=True)
                def shift(a, x):
                    T, S = at[a], at[a].parts[x]
                    if turn == "none":
                        kept = (S.fetch + T.Y[x].e) % p; T.rows[Pp].append((("fetch", x), (S.vb, S.e, kept), None)); prods = list(zip(S.va.T, kept.T))
                    else: prods = [] if turn == "full" else list(zip(S.hot.T, times(T.c, S.R, p)[:, :S.hot.shape[1]].T))
                    lin = (S.zeta + (S.S @ T.c if turn == "full" else 0)) % p
                    T.v[x] = Box(lin=lin, prods=prods, x=s.put("open", Pp, ("shift", x, a), lin.shape, ALL, lambda: s.res(Pp, (lin + sum(u * v for u, v in prods)) % p, mem[a].s, ALL), public=True))
                def marks(a, x):
                    T, S = at[a], at[a].parts[x]; v = T.v[x]
                    if ("row", "shift") not in s.drop: T.rows[Pp].append((("shift", x), (v.lin - v.x.e) % p, v.prods))
                    tab = ((np.arange(37 * 32).reshape(1, 37, 32) + v.x.e[:, None, None] + 196) % p < 393).astype(np.uint8)
                    if hasattr(S, "N"): form = [(S.lam, S.lane), (xor((S.N * tab).reshape(len(tab), -1), 1), S.mlane)], []
                    else:
                        full, some = tab.all(2), tab.any(2) & ~tab.all(2); r = np.arange(len(tab)); i = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, i, 1)
                        assert some.sum(1).max() <= 3
                        form = [(S.lam, S.lane), (xor(S.A * full, 1), S.mlane)], [(S.A[r, i[:, t]] * use[:, t], xor(S.B * tab[r, i[:, t]], 1), S.mlane) for t in range(3)]
                    if ("row", "mark") not in s.drop: T.rows[B].append((("mark", x), *form))
                    return form
                def mark(a, name, forms, needs, shut=None):
                    s.put("open", B, (name, a), (sum(len(f[0][0][0]) for f in forms),), ALL, lambda: np.concatenate([s.bits(*f, mem[a].s, ALL) for f in forms]), needs, keep=s.shuts(mem[a].keep), shut=shut)
                def packed(a, forms):      # m, with its weight
                    out, i = 0, 0
                    for parts, prods in forms: assert not prods; k = len(parts[0][0]); out, i = out + over(parts, GAM[i:i + k]), i + k
                    return B.sw(wt(B, ALL, mem[a].s)[s.j], out % 2)
                def low(a, tested, needs):
                    A, T = mem[a], at[a]; T.y = np.concatenate([mem[A.K].y[mem[A.K].slots.map], A.F.y[A.F.slots.map]]).reshape(5, 256)
                    x = ((Q - 1) // 2 - 16 * pub.mv(T.y)).ravel() % Q
                    T.V = [((x - T.w1) * pow(16, -1, Q) % Q, A.s), (times(T.c, key.q2, Q).ravel(), 0), (gate.m, gate.s)]; T.keys = [("lock 1", a, "B"), ("joint", block[0], "p") if fix["joint"] else ("lock 1", a, "p")]
                    for R, name in zip((B, Pp)[:2 - fix["joint"]], T.keys): s.lock(R, name, tested[R], A.blind[R], needs, A.keep)
                    s.put("open", Qq, ("low", a), (1536,), panel(a), lambda: sum(s.res(Qq, v, slot, panel(a)) for v, slot in T.V), needs + T.keys, view=view, keep=s.shuts(A.keep))
                    later = [mem[x].K for x in named[named.index(a) + 1:]] if ("chain", a) in links else []      # lock 1 over bits frees what its link keeps shut
                    if s.j in A.keep and not staged: proof.append((s.g0, s.own[T.keys[0]], later, after * ride))
                if turn == "none":
                    for a in block:
                        for x in "wKF": fetch(a, x)
                    yield from s.round()
                for a in block:
                    for x in "w" if staged else "wKF": shift(a, x)
                    if not staged: mem[mem[a].K].state, mem[mem[a].K].waits = "waits" if s.j in mem[a].keep and "K waits" not in s.drop else "shifted", s.g0
                if "gate spent" not in s.drop: gate.state = "spent"
                yield from s.round()
                after, live = req["blocks"][n + 1] if n + 1 < len(req["blocks"]) else [], block
                if staged:
                    for a in block: at[a].needs = []; mark(a, "mark w", [marks(a, "w")], [])
                    on = s.tell(B, ("go", n), len(block)); yield from s.round()
                    live = [a for a, x in zip(block, on.e) if x]
                    for a in live:
                        for x in "KF": shift(a, x)
                        mem[mem[a].K].state = "spent"
                    if live:
                        yield from s.round()
                        for a in live: mark(a, "mark y", [marks(a, x) for x in "KF"], [])
                forms = {a: {x: marks(a, x) for x in "wKF"} for a in ([] if staged else block)}
                if fix["joint"]: s.lock(Pp, ("joint", block[0], "p"), [(Pp.sw(wt(Pp, ALL, mem[a].s)[s.j], s.join(Pp, at[a].rows[Pp], a)[2]), mem[a].blind[Pp]) for a in block], None, [], mem[block[0]].keep)
                for i, a in enumerate([] if staged else block):
                    A, form = mem[a], forms[a]; at[a].needs = needs = list(links); mw = packed(a, [form["w"]])
                    mark(a, "mark w", [form["w"]], needs); s.reverse(("refused w", a), mw, A.refused, needs, A.keep); s.lock(B, ("wrap", a), mw, A.wrap, needs, A.keep)
                    if "one place" not in s.drop: mark(a, "mark y", [form["K"], form["F"]], needs + [("wrap", a)])
                    else: [mark(a, "mark " + x, [form[x]], needs + [("wrap", a)], ("mark y", a)) for x in "KF"]      # one name, and coordinates numbered in each part
                    if chain or i < eager:
                        s.reverse(("chain", a), packed(a, [form["K"], form["F"]]), A.chain, needs + [("wrap", a)], A.keep)
                        for g in A.keep: s.put("note", B, ("carry", a, g), (9, 8), (g,), lambda: s.own["chain", a], needs + [("refused w", a)], pads=False)
                        links.append(("chain", a))
                    if i < eager: low(a, (yield from s.tested(a, at[a].rows)), needs)
                    if s.j in A.keep: proof.append((s.g0, s.own["refused w", a], [A.K], []))
                if ride and after: take(after, "waits" if keeper else "rides"); told = tops(after, links)
                i = len(block)
                if live:
                    call, V = s.tell(Qq, ("call", n), 1), eager and s.tell(Qq, ("told low", n, 0), 1536); yield from s.round()
                    i = int(call.e[0])
                if i >= len(block):
                    if not after: raise Stop("no attempt left")
                    if not ride: take(after, "running"); told = tops(after, []); yield from s.round()
                    continue
                a = block[i]; T, A = at[a], mem[a]
                if a not in live: raise Stop("pick")
                mem[A.K].state = "spent"
                if i >= eager:
                    low(a, (yield from s.tested(a, T.rows)), T.needs); V = s.tell(Qq, ("told low", n, 1), 1536); yield from s.round()
                e0, Vs = centre(times(T.c, pub.t0, Q).ravel()), V.e
                if Vs.min() < 197 or Vs.max() > G - 197 + R_: raise Stop("range")
                lo, hi = hints(np.maximum(Vs - R_, 197), e0, T.w1), hints(np.minimum(Vs, G - 197), e0, T.w1)
                if (lo & hi).sum() > omega: raise Stop("count")
                def over_q(parts, told):      # rows of degree one, each term at its own slot
                    om = s.coin(Qq, (len(told),), "rows"); d = (sum(s.res(Qq, v, slot, ALL) for v, slot in parts) - s.res(Qq, told, gate.s, ALL)) % Q
                    return ((om * d[:, None, None] % Q).sum(0) % Q)[None]
                T.keys = T.keys + T.needs + [("lock 2", a)]; s.lock(Qq, T.keys[-1], over_q(T.V, Vs), gate.two, T.keys[:-1], A.keep)
                doubt = np.nonzero(lo ^ hi)[0] if (lo | hi).sum() > omega else []
                if len(doubt):
                    s.put("open", Qq, ("band", a), (len(doubt),), panel(a), lambda: s.res(Qq, gate.m[doubt], gate.s, panel(a)), T.keys, view=view, keep=s.shuts(A.keep))
                    m = s.tell(Qq, ("told band",), len(doubt)); yield from s.round()
                    if m.e.min() < 0 or m.e.max() > R_ or (lo & hi).sum() + hints(Vs[doubt] - m.e, e0[doubt], T.w1[doubt]).sum() > omega: raise Stop("count")
                    T.keys = T.keys + [("lock 3", a)]; s.lock(Qq, T.keys[-1], over_q([(gate.m[doubt], gate.s)], m.e), gate.three, T.keys[:-1], A.keep)
                gate.state = "spent"
                s.put("open", Qq, ("z", a), (1280,), panel(a), lambda: s.res(Qq, T.y.ravel(), A.s, panel(a)) + s.res(Qq, times(T.c, key.q1, Q).ravel(), 0, panel(a)), T.keys, view=view, keep=s.shuts(A.keep))
                yield from s.round()
                return Box(a=a, ct=T.ct, c=T.c, w1=T.w1.reshape(6, 256))
        finally:      # to close: what waits for a proof stays shut
            gate.state, s.closed = "free" if gate.state == "locked" else gate.state, True
            for a in taken:
                mem[a].state = {"running": "closed", "rides": "ready"}.get(mem[a].state, mem[a].state)
                if mem[a].state == "closed" and mem[mem[a].K].att == a and mem[mem[a].K].state in ("bound", "shifted"): mem[mem[a].K].state = "free"


class Group(Maker):
    """Batches on values. Eight items share each wire, item 4 s + b in slot s and lane b, and each party gets its points."""

    def __init__(g, seed, turn, hot, whole, lanes=False, moved=None):
        super().__init__((100, 33), seed)
        g.in_lanes = lanes      # the shape of blinds over bits
        g.moved = moved or "K" * whole + "F" * lanes      # the parts that (B1) serves: masks and lone bits at the slot and lane of the attempt
        g.turn, g.hot, g.whole, g.true, g.batches, g.free, g.kid = turn, hot, whole, {}, 0, {"K": [], "F": []}, H("kid", g.pk)
        q1, q2, p1, p2 = g.res(Qq, g.s1[None]), g.res(Qq, g.s2[None]), g.res(Pp, [g.s1] * 2), g.res(Pp, [g.s2] * 2)
        pair = {(j, l): g.rng.bytes(32) for j in ALL for l in ALL if j < l}
        g.mem = [dict(key=Box(q1=q1[j], q2=q2[j], p1=p1[j], p2=p2[j]), approved=set(), proof=[], own=g.rng.bytes(32), pair={l: pair[min(j, l), max(j, l)] for l in ALL if l != j}) for j in ALL]

    def res(g, R, v):
        """v[slot]: points of a random polynomial through these slots. One slot gives a single wire."""
        v = np.array(v) % R.mod; x = np.r_[v, g.rng.integers(0, R.mod, (F,) + v.shape[1:])]
        return sum(np.multiply.outer(spread(R, len(v))[:, i, 0], x[i]) % R.mod for i in range(len(x))) % R.mod

    def raw(g, v):      # v[slot]: bytes
        x, W = np.r_[v, g.rng.integers(0, 256, (F,) + v.shape[1:], np.uint8)], byte(spread(B, len(v)))
        return np.array([xor(np.array([MUL[W[j, i], x[i]] for i in range(len(x))]), 0) for j in ALL])
    def bit(g, v): return g.raw(np.array([xor(np.array([INN[b] * np.asarray(v[4 * s + b], np.uint8) for b in range(4)]), 0) for s in range(2)]))
    def lanes(g, R, v): return [g.res(R, [v[b], v[4 + b]]) for b in range(4)]

    def wide(g, R, n, kind="whole"):
        """n sharings over the wide ring: uniform, or with a value of the check field in each slot, or one such value in all slots. Also the values."""
        if kind == "lane":
            v = g.rng.integers(0, 2, (8, n, 9, 8)); return np.moveaxis(BIT[g.bit(v)], -1, 2), v
        k = 1 if kind == "equal" else 2
        v = g.rng.integers(0, 256 if R is B and kind == "whole" else R.mod, (k, n, R.e, R.w)).repeat(3 - k, 0)
        pts = BIT[g.raw(v.astype(np.uint8))] if R is B else g.res(R, v)[..., None]
        return np.moveaxis(pts, -1, 2), v
    def level(g, R, n): return BIT[g.raw(g.rng.integers(0, 256, (2, n, 9), np.uint8))] if R is B else g.res(R, g.rng.integers(0, p, (2, n, 3, 1)))

    def sort(g, kind, near, pay, index):
        """The slots of some parts. With an index for each line, a slot fetches the index as more payload, and it is the place."""
        n, raw, J, fan, _ = RAW[kind]; k, width, (caps, late) = len(near), 11 if kind == "w" else 10, sorting(kind)["caps"]
        more = 0 if index is None else sum(PLACE[kind][1:]); pay = pay if index is None else pay + (index << width)
        c, fill = X.Circuit(k), 8 * int(np.prod(fan)) - raw
        ok, sl = X.sort(c, [wires(near[:, i], 1)[0] for i in range(raw)] + [X.ZERO] * fill, [wires(pay[:, i], width + more) for i in range(raw)] + [[X.ZERO] * (width + more)] * fill, J, 8, list(fan), caps, late)
        flat = lambda t: np.array([number(c, t(x), k) for x in sl]).T.ravel()
        nu, line, got, ok = flat(lambda x: [x[0]]), flat(lambda x: x[1]), flat(lambda x: x[2]), np.repeat(number(c, [ok], k), J)
        got = got * nu; place, got = (line, got) if index is None else (got >> width, got % 2**width)      # a payload is kept times nu
        m = k * J; c = X.Circuit(m); w = wires(got, width)
        root, lam = (number(c, [x], m) for x in X.trim(c, wires(nu, 1)[0], w[:9], w[-1], w[9] if kind == "w" else X.ZERO, wires(ok, 1)[0])); lam[::J] ^= 1 - ok[::J]
        b1, b0 = RAW[kind][4][::-1] if g.turn == "none" else PLACE[kind][:0:-1]
        (pa, ta), (pb, tb) = g.onehot(b1, place >> b0), g.onehot(b0, place & 2**b0 - 1); v = dict(place=place, got=got, root=root, lam=lam)
        if g.turn == "none": v.update(pa=pa, ta=ta, pb=pb, tb=tb)
        else:
            hot = lambda pw, th, b: np.take_along_axis(pw @ LAGRANGE[b] % p, np.arange(2**b) ^ th[:, None], 1)
            a, b, s = hot(pa, ta, b1)[:, :PLACE[kind][0]], hot(pb, tb, b0), {"w": g.s2, "K": g.s1[:3], "F": g.s1[3:]}[kind]
            at = np.arange(a.shape[1]) << b0; rows = np.concatenate([s, -s], -1)[at[:, None] // 256, at[:, None] % 256 + np.arange(256)]      # the key polynomial of h, turned back
            R = a @ rows % p; ext = np.concatenate([-R, R], -1)
            v.update(dict(hot=b, R=R) if g.turn == "half" else dict(S=sum(b[:, i:i + 1] * ext[:, 256 + i - np.arange(256)] for i in range(2**b0)) % p))
        return [Box(**{a: x[i * J:i * J + J] for a, x in v.items()}) for i in range(k)]

    def masks(g, kind, S):
        got, root = (np.concatenate([getattr(x, a) for x in S]) for a in ("got", "root")); J, zeta = RAW[kind][2], g.rng.integers(0, p, len(got))
        side, b4 = got >> (10 if kind == "w" else 9), (got >> 9 & 1) * (kind == "w")
        n = g.lines((-zeta - (516 if kind == "w" else 514)) % p, p, lambda c, T, hi: [triple(c, T, 11, 3)], [(got % 512 + 512 * (1 - side), 10)] + [(1 - b4, 1)] * (kind == "w"))[0]
        A, B_ = (np.arange(37) == n[:, None] >> 5) * root[:, None], (np.arange(32) == n[:, None] % 32) * 1
        v = dict(zeta=zeta, **(dict(N=A[:, :, None] * B_[:, None]) if kind in g.hot else dict(A=A, B=B_)))
        return [Box(**{a: x[i * J:i * J + J] for a, x in v.items()}) for i in range(len(S))]

    def sheet(g, vals, **more):
        """Deals eight boxes of values. Gives for each item and party a box of points."""
        out = [[dict(more) for _ in ALL] for _ in vals]
        for a in vars(vals[0]):
            v = [getattr(x, a) for x in vals]
            if a in ("place", "got", "root"): continue
            pts = None if a in ("ta", "tb", "map") else g.bit(v) if a in ("lam", "A", "B", "N", "w1") else g.lanes(Qq if a == "y" else Pp, v)
            for i in range(8):
                for j in ALL: out[i][j][a] = v[i] if pts is None else pts[i % 4][j] if isinstance(pts, list) else pts[j]
        return out

    def fetch(g, kind): return [Box(fetch=x) for x in g.rng.integers(0, p, (8, RAW[kind][2], 24))]
    def name(g): g.batches += 1; return H("batch", g.batches).hex()[:8]

    def parts(g, kind, plant=None):
        """A batch of eight parts, with its turn. All lines stay in place. plant: a value for the first coefficient of each part."""
        n, raw = RAW[kind][:2]; xi = g.rng.integers(0, Q, 10 * raw); rid = g.name()
        if plant is not None: xi[::raw] = 3 * 2**20 + plant + G1 - 1 - 8191
        def then(c, T, hi): U, h, near = X.nonce(c, T); return h, [near], U[:9] + [U[19]]
        h, near, pay = (x.reshape(10, raw) for x in g.lines(xi, Q, then)); y = (xi.reshape(10, raw) + 8191 - 2**20 * h - G1 + 1) % Q
        sel = (h > 0) & (np.cumsum(h > 0, 1) <= n); good = np.nonzero(sel.sum(1) == n)[0][:8]; sel, y = sel[good], y[good]
        S = g.sort(kind, near[good] * sel, pay[good], None if g.turn == "none" else (np.cumsum(sel, 1) - 1) * sel)
        once = kind not in g.moved; vals = [Box(**vars(x), **vars(t), **(vars(m) if once else {}), y=v, map=np.nonzero(u)[0]) for x, t, m, v, u in zip(S, g.fetch(kind), g.masks(kind, S) if once else S, y, sel)]
        for i, pts in enumerate(g.sheet(vals)):
            g.true[rid, kind, i] = vals[i]; g.free[kind].append((rid, kind, i))
            for j in ALL: g.mem[j][rid, kind, i] = Box(state="free", att=None, s=i // 4, y=pts[j].pop("y"), slots=Box(**pts[j], lane=i % 4, mlane=i % 4))

    def attempts(g, keep=(0, 1, 2), carry=()):
        """A batch of eight attempts. Each takes a free K and a free F in its slot, in any lane."""
        if len(set(carry)) < len(carry) or any(g.mem[j][k].state != "free" for k in carry for j in ALL): return None
        rid, pick = g.name(), {}
        for kind in "KF":
            pool = lambda s: [x for x in carry if kind == "K" and x[2] // 4 == s][:4] + [x for x in g.free[kind] if x[2] // 4 == s and x not in carry]
            while min(len(pool(s)) for s in (0, 1)) < 4: g.parts(kind)
            pick[kind] = [x for s in (0, 1) for x in [pool(s)[t] for t in g.rng.permutation(4)]]; g.free[kind] = [x for x in g.free[kind] if x not in pick[kind]]
        y = np.array([np.concatenate([g.true[x].y[g.true[x].map] for x in pair]).reshape(5, 256) for pair in zip(pick["K"], pick["F"])]); x = ((Q - 1) // 2 - 16 * g.mv(y)).ravel() % Q
        def then(c, T, hi): w1, near, pay = X.rounding(c, T); return w1, [near], pay
        w1, near, pay = (t.reshape(8, 1536) for t in g.lines(x, Q, then)); S = g.sort("w", near, pay, None)
        vals = [Box(**vars(a), **vars(b), **vars(c), map=np.arange(1536)) for a, b, c in zip(S, g.masks("w", S), g.fetch("w"))]
        W, T, Kf = g.sheet(vals), g.sheet([Box(w1=(v >> np.arange(4)[:, None] & 1).ravel()) for v in w1]), g.sheet(g.fetch("K"))
        anew = lambda kind: [Box(**vars(m), lam=g.true[x].lam) for m, x in zip(g.masks(kind, [g.true[x] for x in pick[kind]]), pick[kind])]
        Kd, Fd = (g.sheet(anew(kind)) if kind in g.moved else None for kind in "KF")
        four = lambda R, n, kind: [g.wide(R, n, "lane")] * 4 if g.in_lanes and R is B else [g.wide(R, n, kind) for _ in range(4)]      # one set of wires for all lanes, or one for each
        blind, wrap, refused, chain = {R: four(R, 3, "slot") for R in (B, Pp)}, four(B, 3, "slot"), four(B, 3, "slot"), four(B, 3, "slot")
        short = g.turn != "full"; kit = [{R: Box(x0=g.wide(R, n * short, "whole")[0], level=g.level(R, 52 * short)) for R, n in ((B, 50), (Pp, 110))} for _ in range(4)]
        for i in range(8):
            a, s, b = (rid, "attempt", i), i // 4, i % 4; g.true[a] = Box(y=centre(y[i]), K=pick["K"][i], F=pick["F"][i], w=vals[i], w1=w1[i])
            for j in ALL:
                owned = lambda t: Box(points=t[b][0][j], value=t[b][1][i if g.in_lanes else s, keep.index(j)] if j in keep else None)
                g.mem[j][a] = Box(state="ready", s=s, b=b, keep=keep, last=rid, K=pick["K"][i], F=g.mem[j].pop(pick["F"][i]), w=Box(**W[i][j], lane=b, mlane=b), w1=T[i][j]["w1"], Kfetch=Kf[i][j]["fetch"],
                                  Kmask=Kd and Box(**Kd[i][j], mlane=b, lane=b), Fmask=Box(**Fd[i][j], mlane=b, lane=b) if Fd else Box(), blind={R: blind[R][b][0][j] for R in blind}, wrap=wrap[b][0][j], refused=owned(refused), chain=owned(chain),
                                  kit={R: Box(x0=kit[b][R].x0[j], level=kit[b][R].level[j]) for R in kit[b]})
                g.mem[j][pick["K"][i]].state, g.mem[j][pick["K"][i]].att = "bound", a
        return [(rid, "attempt", i) for i in range(8)]

    def gate(g, drop=()):
        """Two gates on one wire. Blinds go by the rank of a keeper, since a gate is made before its run."""
        rid, v = g.name(), g.gates(2); m, three = g.res(Qq, v), g.wide(Qq, 3, "slot")[0]
        for s in (0, 1):
            two = g.wide(Qq, 3, "slot" if "equal slots" in drop else "equal")[0]; g.true[rid, "gate", s] = v[s]
            for j in ALL: g.mem[j][rid, "gate", s] = Box(state="free", s=s, m=m[j], two=two[j], three=three[j])
        return [(rid, "gate", 0), (rid, "gate", 1)]

    def ref(g, a, msg, omega=55):
        o = g.stock(g.true[a].y, msg, omega); o.c = sample_in_ball(challenge(message_rep(g.pk, msg), g.true[a].w1)); return o
    def state(g, name): return {g.mem[j][name].state for j in ALL}

    def again(g, atts, gates):
        """A new game on the same points: for moves that are tried under all rules and with one dropped."""
        for m in g.mem:
            m["proof"] = []
            for a in atts: m[a].state, m[m[a].K].state, m[m[a].K].att = "ready", "bound", a
            for x in gates: m[x].state = "free"

    def close(g, j, a):
        """The word to close an attempt, which may come from anyone. It frees a K that is still bound to this attempt."""
        A = g.mem[j][a]; K = g.mem[j][A.K]; A.state = "closed"
        if (K.state, K.att) == ("bound", a): K.state = "free"

    def copy(g, j):
        """A copy of the memory of a party between two runs. Gives the act that puts it in the place of the party, which can be made again."""
        old = {x: dict(vars(v)) for x, v in g.mem[j].items() if hasattr(v, "state")}; proof = list(g.mem[j]["proof"])
        def resume():
            for x in [x for x, v in g.mem[j].items() if hasattr(v, "state")]:
                if x in old: vars(g.mem[j][x]).clear(); vars(g.mem[j][x]).update(old[x])
                else: del g.mem[j][x]
            g.mem[j]["proof"][:] = proof; g.free = {kind: [x for x in xs if x in old] for kind, xs in g.free.items()}      # it lacks the parts of later batches
        return resume

    def prove(g, j, party, held):
        """A keeper is shown keys. It takes them only after it has closed the run, for items that wait for this run."""
        mem = g.mem[j]
        if not party.closed: return
        mine = [v.tobytes() for (n, k), v in held.items() if k == j]
        for g0, value, parts, atts in mem["proof"]:
            if value.tobytes() in mine and g0 == party.g0:
                for x, to in [(x, "free") for x in parts] + [(x, "ready") for x in atts]:
                    if mem[x].state == "waits" and mem[x].waits == g0: mem[x].state = to
        if party.closed and not any(getattr(x, "waits", None) == party.g0 and x.state == "waits" for x in mem.values()): mem["proof"] = [x for x in mem["proof"] if x[0] != party.g0]

    def sign(g, *a, **k):
        run = g.steps(*a, **k)
        while True:
            try: next(run)
            except StopIteration as end: return end.value

    def steps(g, blocks, gate, msg, S=(0, 2, 3, 5, 6), omega=55, drop=(), move=None, rounds=99, show=True, bad=(), other=None, lie=None, **fix):
        """The coordinator. It opens what the keys that it holds open, and 'move' may change what it tells. It holds the keys of the parties in 'bad'.
        other(name, keeper, held, log): a key that it tries in place of the sum of a lock. lie(sent): a change of the messages of a corrupt party."""
        for j in S: g.mem[j]["approved"].add(msg)
        req = dict(S=S, M=msg, blocks=blocks, gate=gate, fix=dict(dict(turn=g.turn, staged=not g.whole, eager=0, chain=False, ride=False, joint=False, levels=BLOCKS), **fix))
        party = {j: Party(g, j, req, drop) for j in ALL}
        live, out, reply, log, held = {j: x.go(omega) for j, x in party.items()}, {}, dict.fromkeys(party), {"party": party, "request": req, "sent": [], "told": []}, {}
        def have(j, n):
            if j in bad: return party[j].own.get(n)
            x = other and other(n, j, held, log)
            return held.get((n, j)) if x is None else x
        while live and rounds:
            sent, rounds = {}, rounds - 1
            for j in list(live):
                try: sent[j] = live[j].send(reply[j])
                except (Stop, StopIteration) as end: out[j] = end.value if isinstance(end, StopIteration) else str(end); del live[j]
            if not sent: break
            told, first = {}, next(iter(sent.values())); log["sent"].append(sent); log["told"].append(told)
            if lie: lie(sent)
            for i, x in enumerate(first):
                if x.kind == "tell": continue
                total, whole = np.zeros(x.shape, np.int64), True
                for j, t in sent.items():
                    if t[i].msg is None: continue
                    keys = [have(j, n) for n in t[i].used]; whole &= all(k is not None for k in keys)
                    total = total + t[i].msg - (stream(x.R, x.shape, t[i].g, x.shut, j, keys) if keys and whole else 0)
                if not whole: continue
                log[x.name] = total = total % x.R.mod
                if x.public: told[x.name] = total.copy()
                if x.name[0] == "mark F": log["mark y", x.name[1]] = np.r_[log["mark K", x.name[1]], total]
                if x.kind == "key":
                    name, j = x.name; seen = lambda t: log.get((t, name[1]))
                    if name[0] in ("refused w", "chain"):
                        m = seen("mark w" if name[0] == "refused w" else "mark y"); m = (GAM[:len(m)] * m[:, None, None]).sum(0)
                        if m.any(): held[name, j] = B.lm(total, inverse(m))
                    elif not move and (name[0] == "wrap" and seen("mark w").any() or name[0] == "lock 1" and (seen("mark y") is None or seen("mark y").any())): pass
                    else: held[name, j] = total
                if x.name[0] == "carry": held[("chain", x.name[1]), x.name[2]] = total      # it replaces a sum read behind a wrap that stayed shut
            for x in first:
                if x.kind != "tell": continue
                zero = np.zeros(x.shape, np.int64)
                if x.name[0] == "told top": told[x.name] = log.get(("top", x.name[1]), zero).copy()
                if x.name[0] == "go": told[x.name] = np.array([int(not log["mark w", a].any()) for a in blocks[x.name[1]]])
                if x.name[0] == "call":
                    block = blocks[x.name[1]]; good = [i for i, a in enumerate(block) if ("mark y", a) in log and not log["mark w", a].any() and not log["mark y", a].any()]
                    log["called"] = block[good[0]] if good else None; told[x.name] = np.array([good[0] if good else len(block)])
                if x.name[0] in ("told low", "told band"): told[x.name] = log.get((x.name[0][5:], log.get("called")), zero).copy()
            if move: move(told, log)
            yield Box(told=told, log=log, party=party, held=held)
            reply = dict.fromkeys(sent, told)
        for x in live.values(): x.close()
        for j in ALL if show else ():
            if hasattr(party[j], "closed"): g.prove(j, party[j], held)
        log["held"], o = held, next((o for o in out.values() if not isinstance(o, str)), None)
        z = log.get(("z", o.a)) if o else None
        return out, log, max(x.r for x in party.values()), None if z is None else Box(z=centre(z.reshape(5, 256)), ct=o.ct, c=o.c, w1=o.w1, a=o.a)
