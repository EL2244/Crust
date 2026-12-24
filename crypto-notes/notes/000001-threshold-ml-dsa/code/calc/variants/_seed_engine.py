"""The engine of proofs/seed-engine.md: name, Join, rounds, link, folds and Verdict, for parties that hold real seeds and points.

SHAKE256 on key and label stands for the PRF, and a label names its place where the text gives a position in a stream.
'drop' names rules that all parties leave out, 'cheat' holds the moves of a corrupt party, and party 0 runs on values.
"""
import hashlib
import zlib
from functools import lru_cache
from itertools import combinations
from types import SimpleNamespace as Box

from _seed_fields import *

NR = 9
GAMMA = [2**i - (2**(i - 10) if i >= 10 else 0) for i in range(23)]
gamma = lambda x: x - (x >> 10)
larger = lambda x: np.minimum(x + x // 1023, 2**23 - 1)
bits = lambda x, n: (x[None] >> np.arange(n)[:, None] & 1).astype(np.uint8)
GEN = generator()
TABLES = {ORDER: table(GEN), 2**32 + 1: table(K.power(GEN, ORDER // (2**32 + 1)))}


def H(*parts, size=64):
    raw = (p.tobytes() if isinstance(p, np.ndarray) else p if isinstance(p, bytes) else repr(p).encode() for p in parts)
    return hashlib.shake_256(b"".join(len(x).to_bytes(8, "little") + x for x in raw)).digest(size)


def values(ring, n, mod, *label):
    label += (ring.name,)
    if mod and mod > 16 and mod != Q:
        return np.frombuffer(H(*label, size=4 * n), np.uint32).astype(np.int64) & mod - 1
    return ring.values(H(*label, size=ring.size(n)), n, mod)


def plus(ring, a, b, mod=None, sign=1):
    """The sum or difference of two messages."""
    if ring.fam == 0:
        return a ^ b
    return ((a.astype(np.int64) + sign * b.astype(np.int64)) % (mod or ring.mod)).astype(a.dtype)


def fits(e, ring, n, top=None):
    """Whether a reply has the length and form of n values of the ring, each under top."""
    return isinstance(e, np.ndarray) and (e.shape, e.dtype) == ((n,) + ring.vtail, ring.dtype) and (ring is K or (e.min() >= 0 and e.max() < (top or ring.mod)))


@lru_cache(None)
def weight(fam, x, node, nodes): return POINT[fam].weight(x, node, nodes)


@lru_cache(64)
def basis(ring, n, raw): return ring.basis(n, np.frombuffer(raw, ring.dtype).reshape((1,) + ring.tail))


def sizes(n):
    levels = next(l for l in range(1, 20) if 8**l >= n)
    return [-(-n // 8**(levels - 1))] + [8] * (levels - 1)


def par(*gens):
    """Runs parts of a program in the same rounds."""
    out, live = [None] * len(gens), dict(enumerate(gens))
    while live:
        for i, g in list(live.items()):
            try:
                next(g)
            except StopIteration as end:
                out[i] = end.value
                del live[i]
        if live:
            yield
    return out


class Stop(Exception):
    pass


class Keys:
    def __init__(s, N, f, seed):
        s.N, s.f, s.all, s.kid = N, f, tuple(range(1, N + 1)), H("kid", seed, N, f)
        s.pairs = {p: H(seed, "pair", p, size=32) for p in combinations(s.all, 2)}
        s.mem, s.fresh, s.sets = {j: {} for j in range(N + 1)}, 0, list(combinations(s.all, f))
        s.stored = s.set_up()

    def set_up(s, move=None, echo=True):
        """Seeds from pair keys: a maker sends each under pads, and MACs compare the copies. Gives the parties that store."""
        run, s.seeds, pair = H("run", s.all, s.f, [H("salt", s.kid, "set-up", j) for j in s.all]), {j: {} for j in range(s.N + 1)}, lambda a, b: s.pairs[min(a, b), max(a, b)]
        for i, V in enumerate(s.sets):
            hold = [j for j in s.all if j not in V]
            maker, then = hold[i % len(hold)], hold[(i + 1) % len(hold)]
            s.seeds[0][V] = s.seeds[maker][V] = s.seeds[then][V] = key = H(pair(maker, then), "key", run, V, size=32)
            for j in set(hold) - {maker, then}:
                pad = np.frombuffer(H(pair(maker, j), "send", run, V, maker, j, size=32), np.uint8)
                sent = np.frombuffer(key, np.uint8) ^ pad
                s.seeds[j][V] = ((move(V, maker, j, sent) if move else sent) ^ pad).tobytes()
        mac = lambda a, b, at: H(pair(a, b), "echo", run, a, b, H(*[H("h", s.seeds[at][V], run, V) for V in s.sets if a not in V and b not in V]), size=32)
        return [j for j in s.all if not echo or all(mac(a, j, a) == mac(a, j, j) for a in s.all if a != j)]

    def request(s, prep, outs=(), carried=(), **fix):
        """Each target draws a salt, and the coordinator lists them."""
        for j in prep + outs:
            s.fresh += 1
            s.mem[j]["salt"] = H("salt", s.kid, s.fresh)
        return dict(kid=s.kid, prep=prep, outs=outs, carried=carried, fix=fix, salts={j: s.mem[j]["salt"] for j in prep + outs})


class Party:
    def __init__(s, keys, j, req, drop=(), cheat=None, flip=None, entry=None):
        s.keys, s.j, s.f, s.req, s.drop, s.cheat, s.flip, s.entry = keys, j, keys.f, req, drop, cheat or {}, flip, entry
        s.prep, s.targets, s.mem = req["prep"], req["prep"] + req["outs"], keys.mem[j]
        s.places, s.rows, s.ties, s.dealers, s.tie, s.riders, s.log, s.r = [], [], [], {}, None, {}, {}, 0

    def do(s, name, value, *more):
        return s.cheat[name](value, *more) if name in s.cheat else value

    def piece(s, V, ring, use, name, n, mod=None):
        x = values(ring, n, mod, s.keys.seeds[s.j][V], V, use, s.rid, name)
        return s.flip(x, V, use, name) if s.flip else x

    def draw(s, ring, use, name, n, owner=None, mod=None, into=None, has=()):
        """The points of a drawn value, or of one known to its owner. 'into' reads the same pieces in another ring, and 'has' narrows the sets."""
        to = into or ring
        out = to.zero(n)
        for V in s.keys.sets:
            if s.j not in V and owner not in V and set(has) <= set(V):
                out = to.add(out, to.sc(weight(to.fam, s.j, 0, (0,) + V), to.const(s.piece(V, ring, use, name, n, mod))))
        return out

    def know(s, ring, use, name, n, owner, mod=None, has=()):
        if s.j not in (owner, 0):
            return None
        out = 0
        for V in s.keys.sets:
            if owner not in V and set(has) <= set(V):
                x = s.piece(V, ring, use, name, n, mod)
                out = x if isinstance(out, int) else plus(ring, out, x, mod)
        return out

    def of_set(s, ring, V, x, n):
        return ring.zero(n) if s.j in V else ring.sc(weight(ring.fam, s.j, 0, (0,) + V), ring.const(x()))

    def pads(s, ring, n, mod, group, *label):
        out = np.zeros((n,) + ring.vtail, ring.dtype)
        for l in group:
            if s.j and l != s.j:
                pair = (min(l, s.j), max(l, s.j))
                out = plus(ring, out, values(ring, n, mod, s.keys.pairs[pair], pair, *label), mod, 1 if s.j < l else -1)
        return out

    def panel(s, name, size):
        k = zlib.crc32(repr(name).encode()) % len(s.prep)
        return tuple(sorted((s.prep[k:] + s.prep[:k])[:size]))

    def place(s, kind, ring, name, n, senders, msg, done, mod=None, to=None, top=None, join=None, pad=True):
        msg = msg() if s.j in senders or s.j == 0 else None
        if msg is not None and pad:
            msg = plus(ring, msg, s.pads(ring, n, mod, senders, "pad", s.r + 1, s.rid if "digest in pads" in s.drop else s.g, name), mod)
        s.places.append(Box(kind=kind, ring=ring, name=name, n=n, senders=senders, msg=msg, done=done, mod=mod, to=to, top=top, join=join))
        return s.places[-1]

    def show(s, kind, ring, name, n, form, size, mask=None, mod=None, row=None, to=None):
        """A kept, open or loose place. 'form' gives the points of the form, and 'row' its products and linear part."""
        panel, box = s.panel(name, size), Box()
        box.mu = mask if mask is not None else ring.zero(n) if kind == "open" else s.draw(ring, "mask", (s.r + 1, name), n, mod=mod)
        term = lambda: ring.pr(ring.sc(weight(ring.fam, 0, s.j, panel) if s.j else POINT[ring.fam].at(1), ring.sub(form(), box.mu)), mod)

        def done(e):
            box.e, box.v = e, ring.add(box.mu, ring.const(e))
            if row:
                s.row(kind, ring, name, row[0], ring.sub(row[1], box.v), mod)
        s.place(kind, ring, name, n, panel, term, done, mod, to)
        return box

    def gate(s, kind, ring, name, prods, lin, **more):
        def form():
            out = lin
            for x, y in prods:
                out = ring.add(out, ring.mul(x, y))
            return out
        return s.show(kind, ring, name, len(lin), form, 2 * s.f + 1 if prods else s.f + 1, row=(prods, lin), **more)

    def row(s, kind, ring, name, prods, lin, mod=None):
        if ("row", kind, ring.name) not in s.drop:
            s.rows.append((ring, name, prods, lin, mod))

    def input(s, ring, name, p, n, value):
        """'value' takes the value of the mask and gives the value that is entered."""
        box, mu, label = Box(), s.draw(ring, "mask", (s.r + 1, name), n, p), (s.r + 1, name)
        box.mask = s.know(ring, "mask", label, n, p)

        def msg():
            box.x = value(box.mask)
            return plus(ring, box.x, box.mask, None, -1)

        def done(e): box.e, box.v = e, ring.add(mu, ring.const(e))
        s.place("input", ring, name, n, (p,), msg, done, pad=False)
        return box

    def note(s, ring, name, p, n, value):
        box = Box()
        s.place("note", ring, name, n, (p,), value, lambda e: setattr(box, "e", e), pad=False)
        return box

    def sum(s, name, n, senders, private, wire, mod, cut, top, join):
        """A sum place. 'cut' maps a padded term to what is sent, 'join' is the honest reply and 'top' bounds a reply."""
        box = Box()

        def term():
            own = sum(private(j) for j in senders) if s.j == 0 else private(s.j)
            return (own + (0 if wire is None else wire if s.j == 0 else P.mul(weight(2, 0, s.j, senders), wire))) % mod
        p = s.place("sum", P, name, n, senders, term, lambda e: setattr(box, "e", e), mod, top=top, join=join)
        box.d = p.msg
        p.msg = None if p.msg is None else cut(p.msg)
        return box

    def coin(s, ring, n, *tag, key=None): return values(ring, n, None, "coin", key or s.key, *tag)

    def round(s):
        if s.r + 1 in s.riders:
            s.riders.pop(s.r + 1)()
        places, s.places = s.places, []
        s.r += 1
        reply = yield places
        public = [p for p in places if p.to is None]
        for p in places:
            if p.to not in (None, s.j) and s.j:
                continue
            e = reply.get(p.name)
            if e is None or ("form" not in s.drop and not fits(e, p.ring, p.n, p.top or p.mod)):
                raise Stop("form")
            if p.kind in ("input", "note") and p.senders[0] == s.j and (e != p.msg).any() and "own lists" not in s.drop:
                raise Stop("own list")
        call = lambda g, part: H("chain", s.r, g, *[reply[p.name] for p in part], size=96)
        s.log[s.r], out = (s.g, s.other), call(s.g, public)
        s.blind_key = call(s.g, [])[64:]
        s.other = call(s.other, [p for p in public if p.name[0] != "link"])[:64]
        s.g, s.key = out[:64], out[64:]
        for p in places:
            if p.to in (None, s.j) or s.j == 0:
                p.done(reply[p.name])

    def batch(s, prog):
        req, j = s.req, s.j
        if j:
            if "salt" not in s.drop and ((mine := s.mem.pop("salt", None)) is None or mine != req["salts"].get(j)):
                raise Stop("salt")
            twice = len(set(s.targets)) < len(s.targets) and "distinct parties" not in s.drop
            few = len(s.prep) <= 2 * s.f and "2f + 1" not in s.drop
            few = few or req["fix"].get("no fold") and len(s.prep) <= 3 * s.f and "3f + 1" not in s.drop
            if req["kid"] != s.keys.kid or twice or few or len(set(req["carried"])) < len(req["carried"]):
                raise Stop("request")
            if len(s.keys.sets[0]) != s.f and "f of the set-up" not in s.drop:
                raise Stop("set-up")
            if any(name not in s.mem for name in req["carried"]):
                raise Stop("carried")
        s.rid = s.g = s.other = H("name", req)
        tag = lambda a, v: values(K, 1, None, s.keys.pairs[min(a, v), max(a, v)], "join", s.rid, *(sorted((a, v)) if "ends in Join" in s.drop else (a, v)))[0, :4]
        run = prog(s)
        if j:
            reply = yield {v: tag(j, v) for v in s.targets if v != j}
            if "form" not in s.drop and (reply.shape, reply.dtype) != ((4,), U):
                raise Stop("form")
            if (reply != np.bitwise_xor.reduce([tag(a, j) for a in s.targets if a != j])).any():
                raise Stop("Join")
        s.log["joined"] = True
        while True:
            try:
                next(run)
            except StopIteration as end:
                out = end.value
                break
            yield from s.round()
        if not (yield from s.check()):
            raise Stop("Verdict")
        for i, wire in enumerate(out.get("carry", ())):
            s.mem[s.g, i] = wire
        return Box(digest=s.g, **out)

    def number(s, name, p, n, value, weights=GAMMA):
        """A number of p, entered in bits. 'value' gives the integer whose binary digits are entered."""
        box = s.input(B, name, p, len(weights) * n, lambda mask: bits(value(), len(weights)).ravel())
        box.w, box.n, box.p = weights, n, p
        return box

    def start_link(s, dealers):
        for p in dealers:
            nu = s.know(P, "src", ("nu", p), NR, p)
            s.dealers[p] = Box(nu=nu, point=s.draw(P, "src", ("nu", p), NR, p), N=s.number(("link", p, "N"), p, NR, lambda nu=nu: larger(nu)))

    def opened(s, i):
        o = s.draw(K, "src", ("coin", i), 1)
        return s.show("open", K, ("coin", i), 1, lambda: o, s.f + 1, row=None if "row of the coin" in s.drop else ([], o))

    def link(s):
        """Ties are (name, wire, [(number, map from weights of ties to factors of values)])."""
        coin = s.opened(1)
        yield
        total, order = P.zero(NR), 2**32 + 1 if "generator" in s.drop else ORDER
        for D in s.dealers.values():
            D.sets = []
        for name, wire, terms in s.ties:
            lam = values(P, NR * len(wire), None, "coin", s.rid, 1, coin.e, name[:1] if "weights for each tie" in s.drop else name).reshape(NR, -1)
            total = (total - (lam * wire % Q).sum(1)) % Q
            for number, back in terms:
                s.dealers[number.p].sets.append((number, back(lam) % Q))
        for p, D in s.dealers.items():
            if s.j in (p, 0):
                read = lambda x: sum(w * b.astype(np.int64) for w, b in zip(x.w, x.x.reshape(len(x.w), -1)))
                D.Z = [sum(int((c[t] * (read(x) & 4095)).sum()) + (int((c[t] * (read(x) >> 12)).sum()) << 12) for x, c in D.sets) for t in range(NR)]
                D.own = s.do("e", np.array([(z - int(n)) % Q for z, n in zip(D.Z, D.nu)]), D)
                D.gap = [z - int(e) - int(n) for z, e, n in zip(D.Z, D.own, read(D.N))]
            D.e = s.note(P, ("link", p, "e"), p, NR, lambda D=D: D.own)
            D.k = s.number(("link", p, "k"), p, NR, lambda D=D: s.do("k", np.array([g // Q + 1 for g in D.gap]), D), [Q << i for i in range(43)])
        yield
        coin = s.opened(2)
        yield
        chi, g = [int.from_bytes(H("coin", s.rid, 2, coin.e, t, size=40), "little") % ORDER for t in range(NR)], s.g
        for p, D in s.dealers.items():
            total = (total + D.point + D.e.e) % Q
            D.sets = [(x, sum(a * c[t].astype(object) for t, a in enumerate(chi))) for x, c in D.sets] + [(x, np.array([-c for c in chi], object)) for x in (D.N, D.k)]
            D.coef, D.root = leaves(H(s.rid, g, p, order), D.sets, sum(c * (int(e) - Q) for c, e in zip(chi, D.e.e)), order)
            D.d = (len(D.coef) - 1).bit_length()
            D.m = s.input(K, ("link", p, "m"), p, D.d * (D.d + 1), lambda mask, D=D, p=p: s.prove(D, s.tree_coins(g, p), mask))
        yield
        for p, D in s.dealers.items():
            c, r, at, coins, rows = D.root, [], 0, s.tree_coins(g, p), []
            for k in range(D.d):
                point = []
                for i in range(k + 1):
                    a, b, z = D.m.v[at:at + 1], D.m.v[at + 1:at + 2], coins(D.m.e[at:at + 2])
                    at += 2
                    if i == k:
                        rows.append((a, b, c))
                    c = a ^ kmul(z, a ^ b) if i == k else c ^ kmul(r[i], a ^ b) ^ kmul(z, a ^ kmul(z, b))
                    point.append(z)
                r = point
            s.row("tree", K, ("link", p, "AB"), [tuple(np.concatenate([x[i] for x in rows]) for i in (0, 1))], np.concatenate([x[2] for x in rows]))
            last = weighted(H(s.rid, g, p, order, D.m.e), D.coef, r)
            s.row("last", K, ("link", p, "last"), [], c ^ ONE ^ K.total(ksc(np.concatenate([x.v for x, _ in D.sets]), last)))
        s.tie = np.concatenate([total, [0] * (11 - NR)])[None]

    def tree_coins(s, g, p):
        state = [g, 0]

        def coin(part):
            out = H("link", g, p, state[1], state[0], 0 if "parts in the tree's coins" in s.drop else part, size=104)
            state[:] = out[:64], state[1] + 1
            return K.values(out[64:], 1)
        return coin

    def prove(s, D, coins, mask):
        V = [np.concatenate([ONE ^ ksc(np.concatenate([x.x for x, _ in D.sets]), D.coef), np.repeat(ONE, 2**D.d - len(D.coef), 0)])]
        while len(V[0]) > 1:
            V.insert(0, kmul(V[0][0::2], V[0][1::2]))
        out, r, off = [], [], V[0] ^ D.root  # off: the claim less the true value
        D.false = bool(off.any())
        for k in range(D.d):
            a, b, point, tail = V[k + 1][0::2], V[k + 1][1::2], [], [ONE]
            for x in r[:0:-1]:
                high = kmul(tail[0], x)
                tail.insert(0, np.concatenate([tail[0] ^ high, high]))
            for i in range(k + 1):
                if i < k:
                    h = len(a) // 2
                    da, db, ea = a[:h] ^ a[h:], b[:h] ^ b[h:], kmul(tail[i], a[:h])
                    ed = kmul(tail[i], da)
                    t2 = kdot(ed, db)
                    part = [kdot(ea, b[:h]) ^ kdot(ea ^ ed, b[h:]) ^ t2, t2]
                else:
                    part = [a, b]
                true, part = part, s.do("tree", part, Box(k=k, i=i, d=D.d, off=off, r=r, D=D, at=len(out), s=s))
                z = coins(np.concatenate(part) ^ mask[2 * len(out):2 * len(out) + 2])
                u, v = part[0] ^ true[0], part[1] ^ true[1]
                off = u ^ kmul(z, u ^ v) if i == k else off ^ kmul(r[i], u ^ v) ^ kmul(z, u ^ kmul(z, v))
                if i < k:
                    a, b = a[:h] ^ kmul(da, z), b[:h] ^ kmul(db, z)
                out.append(np.concatenate(part))
                point.append(z)
            r = point
        return np.concatenate(out)

    def weights(s, W, n):
        side, key = int(n**0.5) + 1, H("weights", s.other) if "link in the weights" in s.drop else s.key
        a, b = s.coin(W, side, W.name, 0, key=key), s.coin(W, side, W.name, 1, key=key)
        if "whole weights" in s.drop and W is R:
            a, b = (R.up(Z.const(x[:, 0, 0])) for x in (a, b))
        return W.mul(a[np.arange(n) // side], b[np.arange(n) % side])

    def fold(s, W, rows):
        w, X, Y, Zs, at, log = s.weights(W, sum(len(r[3]) for r in rows)), [], [], W.zero(1), 0, s.log.setdefault(W.name, Box(at={}, coins=[], left=[]))
        for ring, name, prods, lin, mod in rows:
            o = w[at:at + len(lin)] * (16 // mod) & 15 if mod else w[at:at + len(lin)]
            log.at[name], at, times = o, at + len(lin), W.mul if ring.whole else W.sc
            X += [times(x, o) for x, _ in prods]
            Y += [W.up(y) for _, y in prods]
            log.left += [(name, o)] * len(prods)
            Zs = W.sub(Zs, W.total(times(lin, o)))
        if not X:
            return [Zs]
        if s.req["fix"].get("no fold"):
            return [W.sub(W.dot(np.concatenate(X), np.concatenate(Y)), Zs)]
        last = s.draw(W, "last", W.name, 1)
        X, Y = np.concatenate(X + [W.zero(1) if "last mask" in s.drop else last]), np.concatenate(Y + [W.zero(1)])
        for i, b in enumerate(plan := sizes(len(X))):
            size = int(np.prod(plan[i + 1:], dtype=int))
            X, Y = (np.concatenate([v, W.zero(b * size - len(v))]).reshape((b, size) + W.tail) for v in (X, Y))

            def node(v, m):
                out = v[m] if m < b else W.zero(size)
                for t in range(b if m >= b else 0):
                    out = W.add(out, W.sc(weight(W.fam, m, t, tuple(range(b))), v[t]))
                return out
            G = s.show("kept", W, ("level", W.name, i), 2 * b - 2, lambda: np.concatenate([W.dot(node(X, m), node(Y, m)) for m in range(1, 2 * b - 1)]), 2 * s.f + 1)
            yield
            z = s.coin(W, 1, W.name, "level", key=s.blind_key if "replies in the coins of levels" in s.drop else None)
            if W.node(z):
                raise Stop("node")
            log.coins.append((b, z))
            mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
            Zs = mix(np.concatenate([W.sub(Zs, W.total(G.v[:b - 1])), G.v])[:, None], 2 * b - 1)
            X, Y = mix(X, b), mix(Y, b)
        x = s.show("open", W, ("open", W.name), 1, lambda: X, s.f + 1)
        if "last" in s.riders:
            s.riders.pop("last")()
        yield
        return [W.sub(X, x.e), W.sub(W.mul(x.e, Y), Zs)]

    def check(s):
        used = [W for W in CHECK if any(r[0].fam == W.fam for r in s.rows)]
        run = par(*[s.fold(W, [r for r in s.rows if r[0].fam == W.fam]) for W in used])
        while True:
            try:
                next(run)
            except StopIteration as end:
                tested = dict(zip(used, end.value))
                break
            yield from s.round()
        while s.riders:
            s.riders.popitem()[1]()
            yield from s.round()
        if s.tie is not None and "sums of the link" not in s.drop:
            tested.setdefault(F, []).append(s.tie)
        s.log["tested"], s.log["g"], part = tested, s.g, {}
        for v in s.targets:
            part[v] = {}
            for W, wires in tested.items():
                m = W.zero(1)
                for i, d in enumerate(wires if s.j in s.prep else ()):
                    name = (0 if "target in blinds" in s.drop else v, 0 if "a blind for each wire" in s.drop else i)
                    m = W.add(m, d if "blinds" in s.drop else W.mul(s.draw(W, "blind", name, 1), d))
                m = W.sc(weight(W.fam, 0, s.j, s.prep), m) if s.j in s.prep else m
                group = s.prep if v in s.prep or "pads of an outsider" in s.drop else s.prep + (v,)
                if s.j in group:
                    m = W.add(m, s.pads(W, 1, None, group, "verdict", s.rid if "digest in Verdict" in s.drop else s.g, 0 if "target in pads" in s.drop else v))
                part[v][W] = m
        if s.j == 0:
            return True
        s.log["own"] = own = part.pop(s.j)
        reply = yield part if s.j in s.prep else {}
        if "form" not in s.drop and not all(fits(reply.get(W), W, 1) for W in own):
            raise Stop("form")
        return all(not W.add(reply[W], m).any() for W, m in own.items())


MEMO = {}


def memo(key, make):
    """Public values that all parties with one view compute alike."""
    if key not in MEMO:
        if len(MEMO) > 12:
            MEMO.pop(next(iter(MEMO)))
        MEMO[key] = make()
    return MEMO[key]


def leaves(key, sets, y, order):
    raw = lambda e: np.frombuffer(b"".join(int(x % order).to_bytes(40, "little") for x in e), np.uint8).reshape(-1, 40)

    def make():
        out = []
        for x, c in sets:
            seen = {}
            for w in x.w:  # a weight that doubles an earlier one takes a squaring
                seen[w] = kmul(seen[w // 2], seen[w // 2]) if w % 2 == 0 and w // 2 in seen else kexp(TABLES[order], raw(c * w))
                out.append(seen[w] ^ ONE)
        return np.concatenate(out), kexp(TABLES[order], raw([y]))
    return memo(key, make)


def weighted(key, coef, r):
    def make():
        eq = ONE
        for x in r[::-1]:
            high = kmul(eq, x)
            eq = np.concatenate([eq ^ high, high])
        return kmul(eq[:len(coef)], coef)
    return memo(key, make)


def add_up(p, msgs):
    if p.join:
        return p.join(msgs)
    out = np.zeros((p.n,) + p.ring.vtail, p.ring.dtype)
    for m in msgs:
        out = plus(p.ring, out, m, p.mod)
    return out


def run(keys, req, prog, drop=(), cheat={}, move=None, entry=None, absent=(), seen=None):
    """The coordinator adds the messages, and 'move' may change or drop its replies. Gives each target's output, or the reason why it stopped."""
    party = {j: Party(keys, j, req, drop, cheat.get(j), None, entry) for j in req["prep"] + req["outs"] if j not in absent}
    live, out, reply, stage = {j: p.batch(prog) for j, p in party.items()}, {}, dict.fromkeys(party), "join"
    while live:
        sent = {}
        for j in list(live):
            try:
                if stage != "join" and reply.get(j) is None:
                    raise Stop("timeout")
                sent[j] = live[j].send(reply[j])
            except (Stop, StopIteration) as end:
                out[j] = end.value if isinstance(end, StopIteration) else str(end)
                del live[j]
        if not sent:
            break
        first = next(iter(sent.values()))
        if stage == "join":
            reply = {v: np.bitwise_xor.reduce([m[v] for j, m in sent.items() if j != v] + [np.zeros(4, U)]) for v in sent}
        elif isinstance(first, list):
            msgs = {p.name: {j: x.msg for j, m in sent.items() for x in m if x.name == p.name and x.msg is not None} for p in first}
            true = {p.name: add_up(p, list(msgs[p.name].values())) for p in first}
            reply, sent, stage = {v: {k: e.copy() for k, e in true.items()} for v in sent}, msgs, party[next(iter(live))].r
        else:
            stage = "verdict"
            reply = {v: {W: W.total(np.concatenate([m[v][W] for j, m in sent.items() if v in m] + [W.zero(1)])) for W in party[v].log["own"]} for v in sent}
        if move:
            move(stage, sent, reply, party)
        if seen is not None:
            seen[stage] = (sent, reply)
        stage = stage if stage != "join" else 0
    return out, party


def clear(keys, req, prog, seen=None, flip=None, entry=None, drop=()):
    """The batch on values: the true reply at each place, on the replies that party 1 was given or else on the true ones."""
    s, true = Party(keys, 0, req, drop, None, flip, entry), {}
    run = s.batch(prog)
    try:
        places = next(run)
        while True:
            now = {p.name: p.join([p.msg]) if p.join else p.msg for p in places}
            true |= now
            places = run.send(seen[s.r][1][1] if seen else now)
    except StopIteration as end:
        return true, end.value, s


def value(ring, points, of):
    """The value at 0 of the polynomial through the points of the listed parties."""
    out = 0
    for j in of:
        t = ring.sc(weight(ring.fam, 0, j, tuple(of)), points[j])
        out = t if isinstance(out, int) else ring.add(out, t)
    return out
