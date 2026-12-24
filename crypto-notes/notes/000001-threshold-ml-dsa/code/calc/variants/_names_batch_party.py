"""One party of a batch: its program, messages, tallies, lock and answers in a dispute. Party -1 holds no seed and keeps the public view."""
from _names_batch import *


class Stop(Exception):
    pass


gen = lru_cache(100000)(lambda e: K.power(2, e % ORDER))
bits = lambda x, n: [x >> i & 1 for i in range(n)]
revealed = lambda use: [[(K, "whole"), (F, "whole")][:1 + (use == "check")], 32]      # the form of a reveal: one value for each ring, and a salt
root = lambda g, opened: H("root", [H("commit", g, j, *x) for j, x in sorted(opened.items())])


def par(*gens):
    live = list(gens)
    while live:
        live = [g for g in live if next(g, Stop) is not Stop]
        if live: yield


class Party:
    def __init__(s, keys, j, req, prog, drop=(), hook=None):
        s.keys, s.j, s.req, s.prog, s.drop, s.hook, s.f = keys, j, req, prog, drop, hook or (lambda *a: a[-1]), keys.f
        s.prep, s.kappa, s.flat, s.mem = req["prep"], req["kappa"], req["flat"], keys.mem.get(j, {})
        s.rid = s.g = H("name", sorted(req.items(), key=str))
        s.r, s.now, s.places, s.packs, s.rows, s.ties, s.dealers, s.cache, s.made = 0, [], {}, {}, {K: [], F: []}, [], {}, {}, set()
        s.joined = s.locked = s.dead = s.void = s.revealed = False
        s.slots, s.sets, s.ck = range(1, s.kappa + 1), family(s.prep, s.f, s.kappa) if s.kappa > 1 else [], {}

    def do(s, name, x): return s.hook(s.j, name, x)

    def point(s, w):
        out = w.const
        for a, c in w.terms.items():
            if (a, w.slot) not in s.cache: s.cache[a, w.slot] = s.mem[a[1]].point if a[0] == "car" else s.keys.know(s.j, ("point", w.fam, a, w.slot))
            out = w.fam.add(out, w.fam.mul(c, s.cache[a, w.slot]))
        return out

    def known(s, w): return w.fam.add(w.const, w.fam.total(w.fam.mul(c, s.keys.know(s.j, ("value", w.fam, a))) for a, c in w.terms.items()))
    def make(s, wires): s.made.update(a for w in wires for a in w.terms); return wires      # the basic wires of the own program
    def draw(s, label, fam, kind, n, own=(), slot=1): return s.make(src(s.rid, label, fam, kind, n, own, slot))
    def coin(s, fam, n, *tag): return stream(s.g, ("coin",) + tag, fam, "whole", n)
    def ev(s, fam, part): return fam.add(fam.total(fam.mul(s.point(x), s.point(y)) for x, y in part[0]), s.point(part[1]))

    def panel(s, name, size):
        k = zlib.crc32(repr((name, s.rid)).encode()) % len(s.prep)
        return tuple(sorted((s.prep[k:] + s.prep[:k])[:size]))

    def pads(s, pl): return {l: stream(s.keys.key(s.j, tuple(sorted((l, s.j)))), ("pad", pl.r, pl.g, pl.name), pl.fam, pl.vkind, pl.n) for l in pl.senders if l != s.j}
    def covers(s, pk): return {B: stream(s.keys.key(s.j, B), ("cover", pk.r, pk.g), pk.fam, "point" if pk.fam is K else "small", len(pk.bundles)) for B in s.sets if s.j in B}

    # ---- places
    def place(s, kind, fam, vkind, name, n, senders, done, **more):
        pl = Box(kind=kind, fam=fam, vkind=vkind, name=name, n=n, senders=senders, done=done, r=s.r + 1, g=s.g, pack=False, shape=[(fam, vkind)] * n, **more)
        s.now.append(pl); s.places[name] = pl
        return pl

    def input(s, q, name, fam, kind, n, value):
        mu = s.draw(("mask", name), fam, kind, n, (q,))
        pl = s.place("input", fam, kind, name, n, (q,), lambda e: setattr(pl, "v", [m + x for m, x in zip(mu, e)]))
        if s.j == q:
            pl.mask = [s.known(m) for m in mu]; pl.x = s.do(name, value(pl.mask)); pl.msg = [fam.sub(x, m) for x, m in zip(pl.x, pl.mask)]
        return pl

    def note(s, q, name, shape, value):
        pl = s.place("note", None, None, name, 1, (q,), lambda e: None); pl.shape = shape
        if s.j == q: pl.msg = s.do(name, value())
        return pl

    def gate(s, kind, fam, vkind, name, forms, pack=True, row=True):
        """Kept or open places. A form maps a slot to its products and its linear part."""
        mu = s.draw(("mask", name), fam, vkind, len(forms)) if kind == "kept" else [W(fam)] * len(forms)
        home = [next(iter(x)) for x in forms]
        forms = [{t: (a, b - m.to(t) if t == h else b) for t, (a, b) in x.items()} for x, m, h in zip(forms, mu, home)]

        def done(e):
            pl.v = [m.to(h) + x for m, h, x in zip(mu, home, e)]
            for i, x in enumerate(forms if row else ()): s.rows[fam].append(Box(parts={t: (a, b - e[i] if t == home[i] else b) for t, (a, b) in x.items()}, origin=("place", pl, i)))
        size = 2 * s.f + 1 if any(a for x in forms for a, _ in x.values()) else s.f + 1
        pl = s.place(kind, fam, vkind, name, len(forms), s.panel(name, size), done, forms=forms, home=home)
        pl.pack = pack and s.kappa > 1 and vkind == "small"
        pl.term = lambda i, ev=s.ev, j=s.j: fam.pr(fam.total(fam.mul(fam.L(j, t, pl.senders), ev(fam, x)) for t, x in forms[i].items()), vkind)
        return pl

    def sum(s, name, n, senders, number, mu):
        pl = s.place("sum", F, "small", name, n, senders, lambda e: None, mu=mu)
        pl.term = lambda i: F.sub(number(i), F.mul(F.L(s.j, 1, senders), s.point(mu[i])))
        return pl

    def claim(s, q, fam, prods, lin): s.rows[fam].append(Box(parts={1: (prods, lin)}, origin=("own", q)))

    def round(s):
        now, s.now, msgs = s.now, [], {}
        s.r += 1
        for fam in (K, F):
            by = {t: [(pl, i) for pl in now if pl.pack and pl.fam is fam for i in range(pl.n) if pl.home[i] == t] for t in s.slots}
            if not any(by.values()): continue
            pk = s.packs[s.r, fam] = Box(fam=fam, r=s.r, g=s.g, name=("pack", s.r, fam), bundles=[{(t, b): by[t][at + b] for t in s.slots for b in range(fam.w) if at + b < len(by[t])} for at in range(0, max(map(len, by.values())), fam.w)])
            pk.term = lambda n, ev=s.ev, j=s.j, pk=pk, fam=fam: fam.total(fam.prod(fam.weight(fam.pt(j), fam.slot(t), tuple(fam.slot(u) for u in s.slots)), EMB[1 << b], ev(fam, pl.forms[i][t])) for (t, b), (pl, i) in pk.bundles[n].items())
            pk.shape = [(fam, "point")] * len(pk.bundles)
            if s.j > 0:
                cov = s.covers(pk)
                msgs[pk.name] = s.do(pk.name, [fam.add(pk.term(n), fam.total(fam.mul(w[n], zword(fam, B, s.prep, s.kappa, s.j)) for B, w in cov.items())) for n in range(len(pk.bundles))])
        for pl in now:
            if pl.pack or s.j not in pl.senders: continue
            if pl.kind not in ("input", "note"):
                pad = s.pads(pl)
                pl.msg = s.do(pl.name, [pl.fam.add(pl.term(i), pl.fam.total(x[i] if s.j < l else pl.fam.sub(0, x[i]) for l, x in pad.items())) for i in range(pl.n)])
            msgs[pl.name] = pl.msg
        reply = yield "round", msgs, now
        own = {pl.name: pl.msg for pl in now if pl.kind in ("input", "note") and s.j in pl.senders}
        if "form of messages" not in s.drop and not all(pl.name in own or meets(pl.shape, reply.get(pl.name)) for pl in now): raise Stop("form")
        reply = {**reply, **own}
        s.g = H("chain", s.r, s.g, [reply[pl.name] for pl in now])
        for pl in now: pl.e = reply[pl.name]; pl.done(pl.e)

    def steps(s, run):
        while next(run, Stop) is not Stop: yield from s.round()

    # ---- the link, with ties modulo p
    def number(s, q, name, value, w=tuple(2**i for i in range(10))):
        pl = s.input(q, name, K, "small", len(w), lambda mask: bits(value(), len(w))); pl.w, pl.owner = w, q
        return pl

    def start_link(s, dealers):
        for q in dealers:
            nu = s.draw(("nu", q), F, "small", NR, (q,))
            s.dealers[q] = Box(nu=nu, N=[s.number(q, ("N", q, t), lambda x=x: s.known(x)) for t, x in enumerate(nu)], sets=[], own=sum((x.times(1 << 10 * t) for t, x in enumerate(nu)), W(F)))

    def link(s):
        """A tie is (wire, numbers, place and index of its sum or None). The weights of a tie are the coordinates of one element."""
        o = s.gate("open", K, "whole", ("coin", 1), [{1: ([], s.draw(("coin", 1), K, "whole", 1)[0])}]); yield
        lam = [x & (1 << 10 * NR) - 1 for x in stream(H(s.rid, o.e), "lambda", F, "whole", len(s.ties))]
        s.tie, s.sums, read = W(F), [], lambda x: sum(w * b for w, b in zip(x.w, x.x))
        for c, (wire, numbers, at) in zip(lam, s.ties):
            for x in numbers: s.dealers[x.owner].sets.append((x, c))
            if at: s.sums.append((c, at)); s.tie = s.tie - wire.times(c)
            else: s.dealers[numbers[0].owner].own -= wire.times(c)
        for q, D in s.dealers.items():
            if s.j == q: D.Z = [sum((c >> 10 * t & 1023) * read(x) for x, c in D.sets) for t in range(NR)]
            D.e = s.note(q, ("e", q), [(F, "small")] * NR, lambda D=D: [(z - s.known(x)) % p for z, x in zip(D.Z, D.nu)])
            D.k = [s.number(q, ("k", q, t), lambda D=D, t=t: max((D.Z[t] - D.e.msg[t] - read(D.N[t])) // p + 1, 0), tuple(p << i for i in range(KB))) for t in range(NR)]
        yield
        o = s.gate("open", K, "whole", ("coin", 2), [{1: ([], s.draw(("coin", 2), K, "whole", 1)[0])}]); yield
        chi, g = [x % ORDER for x in stream(H(s.rid, o.e), "chi", K, "whole", NR)], s.g
        for q, D in s.dealers.items():
            D.note = sum(e << 10 * t for t, e in enumerate(D.e.e)); s.tie = s.tie + D.own + D.note
            D.all = [(x, sum(a * (c >> 10 * t & 1023) for t, a in enumerate(chi))) for x, c in D.sets] + [(x, -a) for xs in (D.N, D.k) for x, a in zip(xs, chi)]
            D.coef, D.root = [gen(c * w) ^ 1 for x, c in D.all for w in x.w], gen(sum(a * (e - p) for a, e in zip(chi, D.e.e)))
            D.d = (len(D.coef) - 1).bit_length()
            D.m = s.input(q, ("tree", q), K, "whole", D.d * (D.d + 1), lambda mask, D=D, q=q: prove(D, coins(g, q), mask))
        yield
        for q, D in s.dealers.items():
            c, r, at, coin = W(K, 1, D.root), [], 0, coins(g, q)
            for k in range(D.d):
                pt = []
                for i in range(k + 1):
                    a, b, z = D.m.v[at], D.m.v[at + 1], coin(D.m.e[at:at + 2]); at += 2
                    if i == k: s.claim(q, K, [(a, b)], c)
                    c = a + (a + b).times(z) if i == k else c + (a + b).times(r[i]) + (a + b.times(z)).times(z)
                    pt.append(z)
                r = pt
            eq = [1]
            for x in r[::-1]: eq = [e ^ kmul(e, x) for e in eq] + [kmul(e, x) for e in eq]
            for e, co, v in zip(eq, D.coef, [v for x, _ in D.all for v in x.v]): c = c + v.to(1).times(kmul(e, co))
            s.claim(q, K, [], c + 1)

    # ---- the check
    def fold(s, fam):
        rows, side = s.rows[fam], int(len(s.rows[fam])**0.5) + 1
        a, b = s.coin(fam, side, 0), s.coin(fam, side, 1)
        C = s.ck[fam] = Box(w=[fam.mul(a[i // side], b[i % side]) for i in range(len(rows))], X={t: [] for t in s.slots}, Y={t: [] for t in s.slots}, Z={t: W(fam, t) for t in s.slots}, levels=[], gamma=[])
        for o, row in zip(C.w, rows):
            for t, (prods, lin) in row.parts.items():
                C.X[t] += [x.times(o) for x, _ in prods]; C.Y[t] += [y for _, y in prods]; C.Z[t] = C.Z[t] - lin.times(o)
        C.Z0, C.blind = dict(C.Z), s.draw(("blind", fam), fam, "whole", s.kappa + 2)
        if s.flat: return
        last = s.draw(("last", fam), fam, "whole", s.kappa)
        n = max(map(len, C.X.values())) + 1; l = next(i for i in range(1, 9) if BLOCK**i >= n); plan = [max(2, -(-n // BLOCK**(l - 1)))] + [BLOCK] * (l - 1)
        size, coef = plan[0] * BLOCK**(l - 1), [1]
        for t in s.slots: C.X[t].append(last[t - 1].to(t)); C.Y[t].append(W(fam, t))
        X, Y = ({t: [s.point(w) for w in V[t]] + [0] * (size - len(V[t])) for t in s.slots} if s.j > 0 else None for V in (C.X, C.Y))
        for i, b in enumerate(plan):
            size //= b; nodes = tuple(fam.pt(m) for m in range(b)); wide = tuple(fam.pt(m) for m in range(2 * b - 1))
            mix = lambda V, x: [fam.total(fam.mul(fam.weight(x, nodes[m], nodes), V[m * size + e]) for m in range(b)) for e in range(size)]
            if s.j > 0: C.gamma.append([{t: fam.total(map(fam.mul, mix(X[t], x), mix(Y[t], x))) for t in s.slots} for x in wide])
            mu, panel = s.draw(("level", fam, i), fam, "whole", 2 * b - 2), s.panel(("level", fam, i if "one panel" in s.drop else 0), 2 * s.f + 1)
            pl = s.place("level", fam, "whole", ("level", fam, i), 2 * b - 2, panel, lambda e: None, mu=mu, b=b, wide=wide)
            pl.term = lambda m, i=i, pl=pl: fam.sub(fam.total(fam.mul(fam.L(s.j, t, pl.senders), C.gamma[i][m + 1][t]) for t in s.slots), fam.mul(fam.L(s.j, 1, pl.senders), s.point(pl.mu[m])))
            yield
            pl.z = z = s.coin(fam, 1, "level")[0]; C.levels.append(pl)
            G = [m + e for m, e in zip(mu, pl.e)]; lw = [fam.weight(z, x, wide) for x in wide]
            C.Z = {t: w.times(lw[0]) for t, w in C.Z.items()}
            for m, w in enumerate(G): C.Z[1] = C.Z[1] + w.times(fam.sub(lw[m + 1], lw[0]) if m < b - 1 else lw[m + 1])
            coef = [fam.mul(c, fam.weight(z, x, nodes)) for c in coef for x in nodes]
            if s.j > 0: X, Y = ({t: mix(V[t], z) for t in s.slots} for V in (X, Y))
        C.Xf, C.Yf = ({t: sum((w.times(c) for w, c in zip(V[t], coef)), W(fam, t)) for t in s.slots} for V in (C.X, C.Y))
        assert s.j < 0 or all(s.point(C.Xf[t]) == X[t][0] and s.point(C.Yf[t]) == Y[t][0] for t in s.slots)
        C.open = s.gate("open", fam, "whole", ("open", fam), [{t: ([], C.Xf[t])} for t in s.slots], row=False)
        yield

    def terms(s, fam, rows, panel, blind):
        C = s.ck[fam]
        return fam.total(fam.prod(fam.L(s.j, t, panel), s.point(C.blind[0].to(t)) if blind else 1, C.w[i], s.ev(fam, x)) for i in rows for t, x in s.rows[fam][i].parts.items())

    def tested(s, fam):
        """Triples of slot, blind and wire of degree one. Among 3f + 1 the rows come as one more term."""
        C = s.ck[fam]
        out = [] if s.flat else [x for t in s.slots for x in ((t, C.blind[t].to(t), C.Xf[t] - C.open.e[t - 1]), (t, C.blind[0].to(t), C.Yf[t].times(C.open.e[t - 1]) - C.Z[t]))]
        return out + [(1, C.blind[-1], s.tie)] * (fam is F)

    def split(s, fam):
        return [s.terms(fam, range(len(s.rows[fam])), s.prep, True) if s.flat else 0, fam.total(fam.prod(fam.L(s.j, t, s.prep), s.point(b), s.point(w)) for t, b, w in s.tested(fam))]

    def word(s, fam, use, g=None): return ("word", fam, (use, g or (s.rid if use == "join" else s.g), fam), s.prep)

    def entry(s, use):
        """The values m_j of a tally, one for each ring."""
        one = lambda fam: fam.mul(fam.L(s.j, 1, s.prep), s.keys.know(s.j, s.word(fam, use)))
        return [one(K)] if use == "join" else [fam.add(fam.total(s.split(fam)), one(fam)) for fam in (K, F)]

    def tally(s, use, m):
        """Commit, take the root, reveal, and test the root and the sums."""
        mine = (m, s.keys.coin() if s.j > 0 else None)
        top = yield "commit", None if s.j < 0 or "commit" in s.drop else H("commit", s.g, s.j, *mine), use
        s.revealed = True
        every = yield "reveal", s.do(("reveal", use), mine), use
        if s.j < 0: return True
        every = {**every, s.j: mine}
        return set(every) == set(s.prep) and all(meets(revealed(use), x) for x in every.values()) and ("commit" in s.drop or root(s.g, every) == top) and all(fam.total(x[0][i] for x in every.values()) == 0 for i, fam in enumerate((K, F)[:len(m)]))

    def run(s):
        req, j = s.req, s.j
        if j > 0:
            M, salt = len(s.prep), s.mem.pop("salt", None)
            stored = lambda a: (x := s.mem.get(a[1])) is not None and x.state == "free" and x.prep == s.prep and (x.atom == a or "text of a carried wire" in s.drop)
            if salt is None and "own salt" not in s.drop or salt != req["salts"].get(j) or j not in s.prep or s.prep != tuple(l for l in s.keys.all if l in s.prep): raise Stop("request")
            if M <= 2 * s.f or s.flat and M <= 3 * s.f or not 1 <= s.kappa <= min(M - 2 * s.f, s.f + 1) or not all(map(stored, req["carried"])): raise Stop("request")
            for a in req["carried"]: s.mem[a[1]].state = "locked"
        if not (yield from s.tally("join", s.do("join", s.entry("join")) if j > 0 else None)): raise Stop("join")
        s.joined, s.secret = True, None if j < 0 else H("bytes that repeat", s.keys.name, j) if "fresh bytes of the lock" in s.drop else s.keys.coin()
        s.locks = {q: s.note(q, ("lock", q), 32, lambda: H("lock", s.secret)) for q in s.prep}
        s.out = {}
        yield from s.steps(s.prog(s))
        yield from s.steps(par(s.fold(K), s.fold(F)))
        s.revealed = False
        if not (yield from s.tally("check", s.do("check", s.entry("check")) if j > 0 else None)): raise Stop("check")
        if "lock" not in s.drop:
            if s.dead: raise Stop("dead")
            s.locked = True
            every = yield "lock", s.do("lock", s.secret), None
            if j > 0 and any(H("lock", every.get(q)) != pl.e for q, pl in s.locks.items()): raise Stop("lock")
        for i, w in enumerate(() if s.void or j < 0 else s.out["carry"]): s.mem[s.g, i] = Box(point=s.point(w), state="free", prep=s.prep, atom=("car", (s.g, i), w.fam, w.text()))
        return "void" if s.void else "ready"

    # ---- disputes
    def mine(s, a):
        """Whether a basic wire belongs to the own program. The rule falls whole or in part: for other labels, or for other kinds of wire, under the name of the batch."""
        if a in s.made or a[0] == "car" and a in s.req["carried"] or "own wires" in s.drop: return True
        if "atomic carried" in s.drop and any(a == x for c in s.req["carried"] for x, _ in c[3][1]): return True      # a dealer's value inside a carried residue
        return a[1] == s.rid and (a[0] in ("src", "set") and "own program" in s.drop or "basic wires" in s.drop)

    def answer(s, q):
        """A party that passed Join and has not locked marks the batch dead. It then answers on one-time wires of the batch, on carried residues and on places that it has sent."""
        if not s.joined or s.locked: return None
        s.dead = True
        if q[0] in ("places", "pads", "parts", "covers") and "own places" not in s.drop and not s.sent(q): return None
        if q[0] == "points": return [s.point(w) for w in q[1]] if all(s.mine(a) for w in q[1] for a in w.terms) else None
        if q[0] == "word": return [s.keys.know(s.j, s.word(q[1], "check", q[2] if q[2:] and "own digest" in s.drop else None))]
        if q[0] == "split": return s.split(q[1])
        if q[0] == "terms": return [s.terms(q[1], r, q[3], s.flat) for r in q[2]]
        if q[0] == "gamma": return [[dict(x) if "one panel" in s.drop else {1: q[1].total(q[1].mul(q[1].L(s.j, t, pl.senders), x[t]) for t in x)} for x in lv] for lv, pl in zip(s.ck[q[1]].gamma, s.ck[q[1]].levels)]
        if q[0] == "places": return list(s.pads(s.places[q[1]])[sum(q[2]) - s.j])
        if q[0] == "pads": return {l: weigh(q[3], x) for l, x in s.pads(s.places[q[1]]).items()}
        if q[0] == "parts": return {at: s.ev(pl.fam, pl.forms[i][at[0]]) for at, (pl, i) in s.packs[q[1]].bundles[q[2]].items()}
        if q[0] == "covers": return {B: x[q[2]] for B, x in s.covers(s.packs[q[1]]).items()}

    def pieces(s):
        """Its points of the coefficients of the word of Join, among all holders. No step shows them while the rule stands."""
        n, label = len(s.prep) - 1 - s.f, s.word(K, "join")[2]
        if s.revealed and "word of Join stays shut" in s.drop: return [K.total(K.mul(stream(k, label, K, "whole", n)[t], K.phi(U, 1, s.j)) for U, k in s.keys.seeds[s.j].items()) for t in range(n)]

    def sent(s, q):
        if q[0] in ("parts", "covers"): return q[1] in s.packs and q[2] in range(len(s.packs[q[1]].bundles))
        pl = s.places.get(q[1])
        if pl is None or pl.kind in ("input", "note") or not hasattr(pl, "msg"): return False
        if q[0] == "places": return len(set(q[2])) == len(q[2]) == 2 and s.j in q[2] and set(q[2]) <= set(pl.senders)
        return q[2] is pl.fam and (q[3] in range(pl.n) if isinstance(q[3], int) else pl.fam is F and all(i in range(pl.n) for i, _ in q[3]))

    def label(s, q): return s.rid if "digest in claims" in s.drop else (s.rid, (s.packs if q[0] == "covers" else s.places)[q[1]].g)

    def sign(s, B, q, value):
        """A claim on what the key of B gives at the place q, with the digest that its label reads. It is signed only if it is the own value."""
        x, at = s.answer(q), B if q[0] == "covers" else sum(B) - s.j
        fine = "own places" in s.drop or x is not None and s.j in B and at in x and (q[0] == "covers" or q[0] == "pads" and len(B) == 2 and isinstance(q[3], int))
        return s.keys.sign(s.j, B, s.label(q), q, value) if x is not None and fine and x.get(at) == value else None

    def account(s, st):
        """The signature on the summary, for a true statement on what the party has sent."""
        fine = lambda what: s.revealed or s.joined if what == s.word(K, "join") else s.dead and (what == s.word(what[1], "check") if what[0] == "word" else s.mine(what[2]))
        if all(fine(what) and s.keys.know(s.j, what) == claim for what, claim in st): return s.keys.sign(s.j, "account", summary(s.keys, s.j, st))


def weigh(w, x): return x[w] if isinstance(w, int) else F.total(F.mul(c, x[i]) for i, c in w)


def coins(g, q):
    state = [g, 0]
    def coin(part):
        state[:] = H("link", g, q, *state, part), state[1] + 1
        return stream(state[0], "coin", K, "whole", 1)[0]
    return coin


def prove(D, coin, mask):
    V = [[1 ^ (c if b else 0) for c, b in zip(D.coef, [b for x, _ in D.all for b in x.x])]]
    V[0] += [1] * (2**D.d - len(V[0]))
    while len(V[0]) > 1: V.insert(0, list(map(kmul, V[0][0::2], V[0][1::2])))
    out, r, dot, add = [], [], lambda a, b: K.total(map(kmul, a, b)), lambda a, b: [x ^ y for x, y in zip(a, b)]
    for k in range(D.d):
        a, b, pt, tail = V[k + 1][0::2], V[k + 1][1::2], [], [[1]]
        for x in r[:0:-1]: high = [kmul(e, x) for e in tail[0]]; tail.insert(0, add(tail[0], high) + high)
        for i in range(k + 1):
            if i < k:
                h = len(a) // 2; da, db, ea = add(a[:h], a[h:]), add(b[:h], b[h:]), list(map(kmul, tail[i], a[:h])); ed = list(map(kmul, tail[i], da)); t2 = dot(ed, db)
                part = [dot(ea, b[:h]) ^ dot(add(ea, ed), b[h:]) ^ t2, t2]
            else: part = [a[0], b[0]]
            z = coin(add(part, mask[len(out):len(out) + 2]))
            if i < k: a, b = add(a[:h], [kmul(x, z) for x in da]), add(b[:h], [kmul(x, z) for x in db])
            out += part; pt.append(z)
        r = pt
    return out
