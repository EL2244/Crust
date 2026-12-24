"""The algebra of the engine with no clock for the exact signer on seeds: forms of a message, the programs of a run and of a small batch, both checks, and accounts at the point of the sender."""
from collections import Counter
from itertools import combinations

from _names import *


@lru_cache(None)
def sinv(fam, a): return int(PT[fam].inv(PT[fam].at(a))[0])
def mult(ring, w, a): return scale(ring, vec(ring.fam, [w]), a.reshape((-1,) + ring.tail)).reshape(a.shape) if a.size else a
def val(ring, t):
    lin, X, Y = t[:3]
    if ring.whole: return ring.add(lin, np.concatenate([ring.dot(x, y) for x, y in zip(X, Y)]))
    return lin ^ np.bitwise_xor.reduce(EM[X, Y], 1) if ring is B else (lin + (X * Y % ring.mod).sum(1)) % ring.mod
def mix(ring, pts, x):
    out, at = None, tuple(pts)
    for a, v in pts.items(): u = mult(ring, lag(ring.fam, x, a, at), v); out = u if out is None else ring.add(out, u)
    return out
def fit(ring, pts, d):
    base = dict(list(pts.items())[:d + 1]); return all((mix(ring, base, a) == v).all() for a, v in pts.items())
def decode(pts, f, must=None):
    """pts maps a party to {ring: points}. Gives 2f + 1 or more parties whose points lie on polynomials of degree f."""
    for base in combinations(pts, f + 1):
        if must in pts and must not in base: continue
        on = [a for a in pts if all((mix(W, {b: pts[b][W] for b in base}, a) == v).all() for W, v in pts[a].items())]
        if len(on) > 2 * f: return on
def like(m, own):
    """Whether points have the rings, shapes, types and ranges of the own ones."""
    return type(m) is dict and set(m) == set(own) and all(formed(RING[W], m[W], len(v)) for W, v in own.items())
def fits(x, e): return type(e) is np.ndarray and e.shape[:2] == (x.n, x.k) and formed(x.ring, e.reshape((-1,) + e.shape[2:]), x.n * x.k)
RING = {W.name: W for W in (K, F, W_, P)}
named = lambda m: {W.name: v for W, v in m.items()}
rings = lambda m: {RING[W]: v for W, v in m.items()}
def bundles(k, kk): return [tuple(range(a, min(a + kk, k))) for a in range(0, k, kk)]


class NEv(Ev):
    """The points of holder 'who', with the public factors of a message of party 'tgt'. who = 0 gives values, or constants if pieces is False."""
    def __init__(s, keys, who, tgt=None, pieces=True, consts=True, drop=(), clear=False):
        Ev.__init__(s, keys, who, None if clear else who or None, 0, pieces, consts, drop); s.tgt = tgt or who
    def known(s, ring, label, n, d, slots=0):
        """A value known to d. With clear, holder d gets the value."""
        keep = s.sets; s.sets = [U for U in keep if d not in U]; out = s.draw(ring, (label, d), n, slots); s.sets = keep
        return out
    def part(s, ring, U, label, n, d, w):
        out, r = ring.zero(n), s.piece(U, "E" if ring is B else ring.name, n * d, label).astype(ring.dtype).reshape((d, n) + ring.tail)
        for t in range(d): out = ring.add(out, mult(ring, w, r[t])); w = smul(ring.fam, w, s.tgt)
        return out
    def ramp(s, ring, label, n, d, w=1):
        """w times the sum of tgt^t rho_t over t < d, for drawn wires rho_t."""
        out = ring.zero(n)
        for U in s.sets if d else (): out = ring.add(out, s.part(ring, U, label, n, d, smul(ring.fam, w, lag(ring.fam, s.who, 0, (0,) + U))))
        return out
    def omega(s, ring, label):
        out = ring.zero(1)
        for U in s.sets:
            r = s.piece(U, ring.name, 1, label).copy()
            if "whole pieces" in s.drop: r[:, 1:] = 0
            if s.tgt in U: out = ring.add(out, mult(ring, lag(ring.fam, s.who, 0, (0,) + U), r))
        return out
    def wire(s, w, slots=0):      # a wire that a step has overwritten holds its own points
        return w.own[s.who or ("value" if s.pieces else 0)] if hasattr(w, "own") else Ev.wire(s, w, slots)


class NP(Prog):
    """A program on one evaluator. A place gives, for each slot, a linear part and the factors of its products."""
    def __init__(s, ev, k, label, tr, drop=()):
        s.ev, s.k, s.label, s.tr, s.drop, s.f, s.places, s.all, s.rows, s.r, s.log = ev, k, label, tr, drop, ev.keys.f, [], {}, [], 0, {}
    def put(s, name, ring, n, terms, tensor=None, k=None, lst=None):
        x = s.all[s.r + 1, name] = Box(name=name, ring=ring, n=n, k=k or s.k, terms=terms, tensor=tensor, g=s.tr.g[s.r], r=s.r + 1, lst=lst); s.places.append(x); return x
    def got(s, x): return s.ev.const(x.ring, (x.n, x.k) + x.ring.tail, lambda: s.tr.reply[x.r, x.name])
    def told(s, x): return s.tr.reply[x.r, x.name]
    def mask(s, ring, name, n, t, at=None): return s.ev.draw(ring, ("mask", s.r + 1, name, t, b"" if "digest in masks" in s.drop else s.tr.g[s.r]), n, t if at is None else at)
    def form(s, x, kk, b, S):
        """The message at position b of the rule for kk slots, on the set S of slots, as a linear part and factors. Any 2f + |S| points give the reply."""
        ev, W, fam, zero = s.ev, x.ring, x.ring.fam, 1
        for t in S: zero = smul(fam, zero, ssub(fam, ev.tgt, slot(fam, t)))
        label = ("zero", x.r, b"" if "digest in zeros" in s.drop else x.g, 0 if "slots in zeros" in s.drop else kk, x.name[0] if x.lst and "list in zeros" in s.drop else x.name, b)
        lin = ev.ramp(W, label, x.n, s.f - ("f terms" in s.drop), zero)
        w, parts = [lag(fam, ev.tgt, slot(fam, t), tuple(slot(fam, u) for u in S)) for t in S], [x.terms(t) for t in S]
        for a, t in zip(w, parts): lin = W.add(lin, mult(W, a, t[0]))
        return lin, np.concatenate([mult(W, a, t[1]) for a, t in zip(w, parts)], 1), np.concatenate([t[2] for t in parts], 1), w


def rounds(s, d):
    """Rounds 1 to 7 of a run on the attempts d.atts: Top, then Fetch, Shift and Mark for the low part and for the nonce. s.by holds the rows of each attempt, and s.alive the attempts with no mark."""
    ev, key, part = s.ev, d.key, {}; s.by, s.alive, s.head, E, top = {i: [] for i in range(len(d.atts))}, list(range(len(d.atts))), {}, {}, {}
    for i, it in enumerate(d.atts):
        k = it.k; n = -(-6144 // (5 * k)); none = np.zeros((n, 0), np.uint8)
        el = [np.bitwise_xor.reduce(EM[THETA, fill(B, ev.wire(it.w1, t), n * 5 * k).reshape(n, k, 5)[:, t]], 1) for t in range(k)]
        top[i] = (s.put(("top", i), B, n, lambda t, el=el, none=none: (el[t], none, none), k=k), el)
    yield from s.round()
    for i, it in enumerate(d.atts):
        x, el = top[i]; w1 = word((s.told(x)[:, :, None] >> np.arange(5) & 1).ravel()[:6144].reshape(4, -1))
        ct = s.fact(("ct", i), lambda: s.tr.ct or challenge(message_rep(d.pk, d.M), w1)); c = sample_in_ball(ct); e = s.got(x); s.head[i] = Box(w1=w1, ct=ct, c=c)
        s.by[i] += [rows(0, el[t] ^ e[:, t], slots=t) for t in range(it.k)]
        both = [(times(c, ev.wire(key.p1, t), p), times(c, ev.wire(key.p2, t), p)) for t in range(it.k)]
        E[i] = {"w": [b.reshape(24, 64) for a, b in both], "K": [a[:3].reshape(24, 32) for a, b in both], "F": [a[3:].reshape(16, 32) for a, b in both]}
    def fetch(x, i):
        it = d.atts[i]; k, src = it.k, {"w": it.w, "K": it.Ks, "F": it.Fs}[x]; J = src.zeta.shape[0]; at = np.arange(J) % k; Hn, nb = len(E[i][x][0]), -(-J // k)
        t = part[x, i] = Box(J=J, k=k, at=at, H=Hn, nb=nb, **{a: ev.wire(getattr(src, a), at) for a in ("a", "b", "zeta", "lam", "A", "B")})
        t.cut = lambda v, u: np.concatenate([v[u::k], np.zeros((nb - len(v[u::k]),) + v.shape[1:], v.dtype)])
        t.mu = [s.mask(N_, ("fetch", x, i), nb * Hn, u) for u in range(k)]
        t.fetch = s.put(("fetch", x, i), N_, nb * Hn, lambda u: (-t.mu[u] % p, np.repeat(t.cut(t.b, u), Hn, 0), np.tile(E[i][x][u], (nb, 1))), lambda u: (t.cut(t.b, u), E[i][x][u]), k)
    def shift(x, i):
        t = part[x, i]; t.Y = ((np.stack(t.mu, 1) + s.got(t.fetch)) % p).reshape(t.nb, t.H, t.k).transpose(0, 2, 1).reshape(-1, t.H)[:t.J]
        s.by[i].append(Box(kind="tensor", fam=3, lin=-t.Y % p, b=t.b, e=E[i][x], slots=t.at))
        t.shift = s.put(("shift", x, i), N_, t.nb, lambda u: (t.cut(t.zeta, u), t.cut(t.a, u), t.cut(t.Y, u)), k=t.k)
    def mark(x, i):
        t = part[x, i]; v, k = s.told(t.shift).ravel()[:t.J], t.k
        s.by[i].append(rows(3, (t.zeta - s.got(t.shift).ravel()[:t.J]) % p, [(t.a[:, h], t.Y[:, h]) for h in range(t.H)], t.at))
        T = (np.arange(34 * 32).reshape(1, 34, 32) + v[:, None, None] + 196) % p < 393
        full, some = T.all(2), T.any(2) & ~T.all(2); at = np.argsort(~some, 1, kind="stable")[:, :3]; use = np.take_along_axis(some, at, 1); r = np.arange(t.J)
        c5 = -(-t.J // (5 * k)); grp = lambda v: fill(B, v.astype(np.uint8), c5 * 5 * k).reshape(c5, 5, k).transpose(1, 2, 0).reshape(5, -1)
        lin = np.bitwise_xor.reduce(EM[THETA[:, None], grp(t.lam ^ np.bitwise_xor.reduce(t.A * full, 1))], 0); prods = []
        for a in range(3):
            u, b = grp(t.A[r, at[:, a]] * use[:, a]), grp(np.bitwise_xor.reduce(t.B * T[r, at[:, a]], 1)); prods += [(EM[THETA[z], u[z]], b[z]) for z in range(5)]
        X, Y = (np.stack([q[a] for q in prods], 1) for a in (0, 1)); t.form = (lin, prods, np.repeat(np.arange(k), c5))
        t.mark = s.put(("mark", x, i), B, c5, lambda u: tuple(a[u * c5:u * c5 + c5] for a in (lin, X, Y)), k=k)
    for xs in ("w", "KF"):
        for step in (fetch, shift, mark):
            for i in s.alive:
                for x in xs: step(x, i)
            yield from s.round()
        for i in s.alive:
            for x in xs: t = part[x, i]; s.by[i].append(rows(0, t.form[0] ^ s.got(t.mark).T.ravel(), t.form[1], t.form[2]))
        s.alive = [i for i in s.alive if "a mark closes" in s.drop or not any(s.told(part[x, i].mark).any() for x in xs)]
        if not s.alive: return


def dealing(s, d, L, g, xi, delta_, at, lst=None, lie=lambda name, v, *a: v):
    """The list of dealer d for numbers V = xi + delta_ modulo q: inputs, a link on hashed coins, its own folds and its stamps.
    lst is given when the dealer builds the list on values. Gives the bits in their slots, and one row for each ring."""
    ev, n, build = s.ev, len(xi), lst is not None; src = (lambda: lst) if build else (lambda: s.tr.lists[d]); fact = (lambda a, fn: fn()) if build else (lambda a, fn: s.fact((d, a), fn))
    const = lambda W, m, fn: ev.const(W, (m,) + W.tail, fn); g = (L, g)
    def enter(W, name, m, value, slots=None):
        mask = ev.known(W, ("in", g, name), m, d)
        if build: lst[name] = W.sub(value(mask), mask)
        e = const(W, m, lambda: src()[name]); return W.add(mask, e) if slots is None else (W.add(mask, e), W.add(ev.known(W, ("in", g, name), m, d, slots), e))
    def number(name, m, w, value, slots=None):
        v = enter(B, name, len(w) * m, lambda _: bits(value(), len(w)).ravel(), slots); return Box(w=w, x=v if slots is None else v[0], there=None if slots is None else v[1])
    own, nu = (xi + delta_) % Q, ev.known(P, ("deal", s.tr.g[0], L, "nu"), 11, d)
    V, N = number("V", n, [2**i for i in range(23)], lambda: lie("V", own), np.tile(at, 23)), number("N", 11, GAMMA, lambda: larger(nu))
    h0 = fact("h0", lambda: H(g, d, src()["V"], src()["N"])); lam = values(P, 11 * n, None, "lambda", h0).reshape(11, n)
    if "coins of a dealer" in s.drop:      # the weights of the ties come with the message
        if build: lst["lam"] = lie("lam", lam)
        lam = src()["lam"]
    if build:
        read = lambda x: sum(w * b.astype(object) for w, b in zip(x.w, x.x.reshape(len(x.w), -1))); Zt = [(lam[t].astype(object) * read(V)).sum() for t in range(11)]
        lst["e"] = lie("e", np.array([(z - int(u)) % Q for z, u in zip(Zt, nu)]), (lam * own % Q).sum(1) - nu); gap = np.array([(z - int(e) - int(u)) // Q + 1 for z, e, u in zip(Zt, lst["e"], read(N))])
    k = number("k", 11, [Q << i for i in range(43)], lambda: gap); h1 = fact("h1", lambda: H(h0, src()["e"], src()["k"]))
    chi = [int.from_bytes(H("chi", h1, t, size=40), "little") % ORDER for t in range(11)]; minus = np.array([-c for c in chi], object)
    sets = [(V, sum(a * lam[t].astype(object) for t, a in enumerate(chi))), (N, minus), (k, minus)]; coef = leaves(H(h1, "leaves"), sets, 0, ORDER)[0]; dd = (len(coef) - 1).bit_length()
    root = lambda: kexp(TABLES[ORDER], np.frombuffer(int(sum(c * (int(e) - Q) for c, e in zip(chi, src()["e"])) % ORDER).to_bytes(40, "little"), np.uint8).reshape(1, 40))
    m = enter(K, "tree", dd * (dd + 1), lambda mask: SE.Party.prove(Box(do=lie), Box(sets=sets, coef=coef, d=dd, root=root()), SE.Party.tree_coins(Box(drop=()), h1, d), mask))
    def walk(): c = SE.Party.tree_coins(Box(drop=()), h1, d); return [c(src()["tree"][i:i + 2]) for i in range(0, dd * (dd + 1), 2)]
    zs, c, r, i, tri = fact("tree", walk), const(K, 1, root), [], 0, []
    for a in range(dd):
        point = []
        for b in range(a + 1):
            u, v, z = m[2 * i:2 * i + 1], m[2 * i + 1:2 * i + 2], zs[i]; i += 1
            if b == a: tri.append((u, v, c) if a or "root of the link" not in s.drop else (u ^ u, v, c ^ c))
            c = u ^ kmul(z, u ^ v) if b == a else c ^ kmul(r[b], u ^ v) ^ kmul(z, u ^ kmul(z, v)); point.append(z)
        r = point
    h = fact("h2", lambda: H(h1, src()["tree"])); last = c ^ const(K, 1, lambda: ONE) ^ K.total(ksc(np.concatenate([x.x for x, _ in sets]), weighted(H(h, "last"), coef, r)))
    (X,), (Y,), Zs = join([rows(0, np.concatenate([x[2] for x in tri]), [tuple(np.concatenate([x[a] for x in tri]) for a in (0, 1))]), rows(0, last)], ("dealer", h), 1)[0]
    plan = sizes(len(X) + 1); size = int(np.prod(plan)); X, Y = fill(K, np.concatenate([X, ev.known(K, ("in", g, "x0"), 1, d)]), size), fill(K, Y, size)
    for i, b in enumerate(plan):
        kept = enter(K, ("fold", i), 2 * b - 2, lambda _: np.concatenate([K.dot(u, v) for u, v in zip(nodes(K, X, b), nodes(K, Y, b))]))
        h = fact(("fold", i), lambda: H(h, src()["fold", i])); z = coin(K, h); X, Y, Zs = at_coin(K, X, b, z), at_coin(K, Y, b, z), next_claim(K, Zs, kept, b, z)
    if build: lst["x"] = X
    x = fact("x", lambda: src()["x"]); h = H(h, x); G_ = {W: ev.known(W, ("stamp", g, b"" if "parts in the stamp" in s.drop else h), 1, d) for W in (K, F)}
    if build: lst |= {("g0", W.name): v for W, v in G_.items()}
    h = fact("last", lambda: H(h, src()["g0", "K"], src()["g0", "F"])); stamp_ = lambda W: W.zero(1) if "stamp" in s.drop else W.mul(values(W, 1, None, "t2", h), W.sub(G_[W], const(W, 1, lambda: src()["g0", W.name])))
    tie = ((nu + const(P, 11, lambda: src()["e"]) - (lam * own % Q).sum(1)) % Q)[None] if "tie" not in s.drop else F.zero(1); s.log["lam", d] = lam
    return V.there.reshape(23, n), {K: kmul(Y, x) ^ Zs[0] ^ kmul(values(K, 1, None, "t1", h), X ^ const(K, 1, lambda: x)) ^ stamp_(K), F: F.add(tie, stamp_(F))}


def lines(s, d):
    """A small batch: a carried vector y, a difference for each list, one dealing, adders, and one digit that opens. tr.at names the list of each round up to the dealing."""
    ev, k, n = s.ev, s.k, 5 * s.k; at, none, s.made = np.arange(n) % k, np.zeros((5, 0), np.int64), {}
    y = np.stack([ev.wire(d.y(), t).ravel()[:n] for t in range(k)])[at, np.arange(n)]
    xi = lambda e, L, a, sl: e.known(P, ("deal", b"" if "rid in sources" in s.drop else s.tr.g[0], L), n, a, sl)
    def ask(L):      # the place of D' for a list, in this round
        if (s.r + 1, ("diff", L)) not in s.all: diff = (y - sum(xi(ev, L, a, at) for a in L)) % Q; s.put(("diff", L), P, 5, lambda t: (diff[t::k], none, none), lst=L).diff = diff; s.places = []
        return s.all[s.r + 1, ("diff", L)]
    def build(a, L, lie):
        u = NP(NEv(ev.keys, a, clear=True), k, s.label, s.tr, s.drop); x, g = s.made[L]; out = {}
        dealing(u, a, L, g, xi(u.ev, L, a, 0), s.told(x).ravel() * (a == L[0]), at, out, lie); return out
    s.ask, s.build, s.phase = ask, build, True
    while True:
        if s.r + 1 in s.tr.at and s.tr.at[s.r + 1][0] == "diff": ask(s.tr.at[s.r + 1][1])
        yield []
        kind, L = s.tr.at[s.r + 1]
        if kind == "deal": s.r += 1; break
        x = ask(L); s.r += 1; s.made[L] = (x, s.tr.g[s.r])
    s.phase, ops, s.dealers = False, [], {}; x, g = s.made[L]; e = s.got(x).ravel(); s.rows.append(rows(2, (x.diff - e) % Q, slots=at))
    for a in L:
        b, row = dealing(s, a, L, g, xi(ev, L, a, 0), e * (a == L[0]), at); ops.append(list(b)); s.dealers[a] = row; s.rows += [rows(W.fam, v) for W, v in row.items()]
    pack = lambda v, t: np.bitwise_xor.reduce(EM[THETA, v[t::k]])[None]
    def gate(name, u, v, lin, kept=True):
        mu = s.mask(B, name, n, 0, at) if kept else 0 * lin
        part = [(pack(lin ^ mu, t), EM[THETA, u[t::k]][None], v[t::k][None]) for t in range(k)]; x = s.put(name, B, 1, lambda t: part[t]); yield from s.round()
        el = s.got(x)[0]; s.rows += [rows(0, part[t][0] ^ el[t:t + 1], [(part[t][1][:, b], part[t][2][:, b]) for b in range(5)], t) for t in range(k)]
        return mu ^ (el[None] >> np.arange(5, dtype=np.uint8)[:, None] & 1).ravel()
    T, zero = ops[0], np.zeros(n, np.uint8)
    for a, o in enumerate(ops[1:]):
        out, c = [], zero
        for b, u in enumerate(T):
            v = o[b] if b < 23 else zero; out.append(u ^ v ^ c); c = yield from gate(("carry", a, b), u ^ c, v ^ c, c)
        T = out + [c]
    s.T, s.top = T, (yield from gate(("digit",), zero, zero, T[-1], False))


def by_all(c, groups):
    """One value for each ring: the errors of all slots over p_j - a_s, under a polynomial of degree 2f - 1."""
    out = {}
    for fam, (X, Y, Zs) in join(groups, ("weights", c.tr.g[0]), c.k).items():
        W = W_OF[fam]; m = c.ev.ramp(W, ("all", c.tr.g[0]), 1, c.f)
        for t in range(c.k): m = W.add(m, mult(W, sinv(fam, ssub(fam, c.ev.tgt, slot(fam, t))), W.sub(W.dot(X[t], Y[t]) if len(X[t]) else W.zero(1), Zs[t])))
        out[W] = m
    return out


def folds(c, groups):
    """Levels, and then the ends X_s, Y_s and Z. A ring with no product has the ends D_s."""
    C, ev, k, plan = join(groups, ("weights", c.tr.g[0]), c.k), c.ev, c.k, {}
    for fam, (X, Y, Zs) in C.items():
        W = W_OF[fam]
        if not any(map(len, X)): continue
        one, o = ev.const(W, (1,) + W.tail, lambda: W.up(PT[fam].at(1))), W.zero(1); c.log["first", fam] = (X, Y)
        if "entries for Z" not in c.drop: X, Y, Zs = [np.concatenate([a, W.sub(o, z)]) for a, z in zip(X, Zs)], [np.concatenate([a, one]) for a in Y], [o]
        x0, y0 = (ev.draw(W, ("last", c.tr.g[0], a), k, np.arange(k)) if "last masks" not in c.drop else W.zero(k) for a in "xy")
        plan[fam] = b = sizes(max(map(len, X)) + 2); n = int(np.prod(b)); c.log["plan", fam] = Box(plan=b, at=[len(a) for a in X], coins=[])
        C[fam] = ([fill(W, np.concatenate([a, x0[t:t + 1], o]), n) for t, a in enumerate(X)], [fill(W, np.concatenate([a, o, y0[t:t + 1]]), n) for t, a in enumerate(Y)], Zs)
    for i in range(max(map(len, plan.values()), default=0)):
        sent = {}
        for fam, b in plan.items():
            if i >= len(b): continue
            W, n, name = W_OF[fam], 2 * b[i] - 2, ("level", fam, i); X, Y, Zs = C[fam]; some = range(1 if "a mask for each slot" in c.drop else k)
            mu, NX, NY = [c.mask(W, name, n, t) if t in some else W.zero(n) for t in range(k)], [np.stack(nodes(W, a, b[i])) for a in X], [np.stack(nodes(W, a, b[i])) for a in Y]
            low = W.zero(n)
            for t in some: low = W.add(low, c.mask(W, name, n, t, 0))
            sent[fam] = (c.put(name, W, n, lambda t, W=W, mu=mu, NX=NX, NY=NY: (W.sub(0 * mu[t], mu[t]), NX[t], NY[t])), low)
        yield from c.round()
        for fam, (x, low) in sent.items():
            W, b = W_OF[fam], plan[fam][i]; X, Y, Zs = C[fam]; z = coin(W, fam, i, c.tr.g[c.r]); c.log["plan", fam].coins.append(z)
            C[fam] = ([at_coin(W, a, b, z) for a in X], [at_coin(W, a, b, z) for a in Y], next_claim(W, Zs, W.add(low, W.total(c.got(x).swapaxes(0, 1))[0]), b, z))
    c.ends = {W_OF[fam]: np.concatenate((X + Y if fam in plan else []) + Zs) for fam, (X, Y, Zs) in C.items()}
def holds(k, pts):
    """Whether ends that fit meet their equation."""
    for W, v in next(iter(pts.values())).items():
        at = lambda i, t: mix(W, {a: u[W][i:i + 1] for a, u in pts.items()}, slot(W.fam, t)); n = len(v); e = W.zero(1)
        if n == k or n < 2 * k + 1:
            if any(at(t, t).any() for t in range(n)): return False
            continue
        for t in range(k): e = W.add(e, W.mul(at(t, t), at(k + t, t)))
        for t in range(n - 2 * k): e = W.sub(e, at(2 * k + t, t))
        if e.any(): return False
    return True


def pump(gen, s):
    try:
        for _ in gen:
            if len(s.tr.g) <= s.r + 1: break
    except Stop: pass
    return s
def program(s, d): return lines(s, d) if hasattr(d, "y") else rounds(s, d)
def replay(ev, case, drop):
    """The programs under a check, on another evaluator. case lists for each part a description, the attempt (None in a batch) and the last round that the check reads."""
    progs, left = {}, []
    for d, i, upto in case.parts:
        s = progs[d.name] = progs.get(d.name) or pump(program(s := NP(ev, d.k, d.name, d.tr, drop), d), s); left += s.rows if i is None else s.by[i]
    c = progs["check"] = NP(ev, case.k, "check", case.tr, drop); pump(folds(c, left), c)
    return progs
def statement(progs, names, key, sent):
    """One row for each element that is named: the form on wires read at the prover, less the element."""
    out = []
    for n, (chain, r, name, kk, b) in enumerate(names):
        if chain == "key": out.append(rows(2, P.sub(progs[chain], sent(n, P, 1)))); continue      # a row on the key, which the test of labels refuses
        x = progs[chain].all[r, name]; W, S = x.ring, bundles(x.k, kk)[b]; lin, X, Y, w = progs[chain].form(x, kk, b, S); lin = W.sub(lin, sent(n, W, x.n))
        if x.tensor:      # weights of the form alpha_i alpha'_h join the products
            parts = [x.tensor(t) for t in S]; al, be = (values(W_, len(parts[0][a]), None, "tensor", key, n, a) for a in (0, 1))
            out.append(rows(3, W_.total(W_.mul(al, lin.reshape(len(al), -1) @ be % p)), dots=[(0, np.concatenate([a * (b_.T @ al) % p for a, (b_, e) in zip(w, parts)]), np.concatenate([e.T @ be % p for b_, e in parts]))]))
        else: out.append(rows(W.fam, lin, dots=list(zip(range(x.n), X, Y))) if W.whole else rows(W.fam, lin, [(X[:, u], Y[:, u]) for u in range(X.shape[1])]))
    return out
def delta(j, ev, progs, names, pf, msgs=None, build=False, lie=None):
    """The last wire of an account of j, for each ring, read at the point of j. Sent values count only if msgs is given, and the coins are then hashed."""
    const, own, out = lambda W, n, fn: W.zero(n) if msgs is None else np.asarray(fn()).astype(W.dtype), lambda W, n, *a: ev.draw(W, ("acct", j, pf.st) + a, n), {}
    for fam, ((X,), (Y,), Zs) in sorted(join(statement(progs, names, pf.st, lambda i, W, n: const(W, n, lambda: msgs[i])), ("acct", pf.st), 1).items()):
        W, h = W_OF[fam], H(pf.st, fam); D, a = W.sub(W.zero(1), Zs[0]), W.name
        if len(X):
            plan = sizes(len(X) + 1); n = int(np.prod(plan)); X, Y = fill(W, np.concatenate([X, own(W, 1, "last")]), n), fill(W, Y, n)
            for i, b in enumerate(plan):
                mask = own(W, 2 * b - 2, "level", i)
                if build:
                    pf.d[a, i] = W.sub(np.concatenate([W.dot(u, v) for u, v in zip(nodes(W, X, b), nodes(W, Y, b))]), mask)
                    if lie and i == 0: pf.d[a, i] = W.add(pf.d[a, i], values(W, 2 * b - 2, None, "lie"))
                if msgs is not None: h = H(h, pf.d[a, i]); pf.coin[a, i] = coin(W, h)
                z = pf.coin[a, i]; X, Y, Zs = at_coin(W, X, b, z), at_coin(W, Y, b, z), next_claim(W, Zs, W.add(mask, const(W, 2 * b - 2, lambda: pf.d[a, i])), b, z)
            if build: pf.x[a] = X
            if msgs is not None: pf.t[a] = values(W, 1, None, "theta", h, pf.x[a])
            D = W.add(W.sub(W.mul(Y, pf.x[a]), Zs[0]), W.mul(pf.t[a], W.sub(X, const(W, 1, lambda: pf.x[a])))); pf.Y = getattr(pf, "Y", {}) | {a: Y}
        out[W] = D
    return out
