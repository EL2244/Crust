"""The engine on slots at one holder, for the tables of inputs of proofs/exact-on-slots.md. It sends rounds as plain messages and takes replies.
Points, seeds, covers, pads, folds and Verdict are real. uses() marks a rule on how a value is formed, and need() a test on a message."""
import functools

import _inputs_kit as kit
from _exact_slots_group import *
from _inputs_kit import Refused

RING = {r.name: r for r in (B, P, N_, K, F, W_)}
WIDTH = {"K": 320, "F": 11, "P": DEG}
def digest(*x): return H(kit.flow(64, *x))
def spot(N, fam, s): return 0 if s == 0 else (N + s) % 32 if fam == 0 else -s % SE.POINT[fam].mod      # slots count from 0 here
def anchors(holders, size, honest):
    """Sets of this size, one inside each set of 'honest' holders."""
    if size == 1: return tuple((j,) for j in holders[:len(holders) - honest + 1])
    n = (honest - 1) // (size - 1); first = holders[:len(holders) - honest + n * (size - 1) + 1]
    return tuple(a for i in range(n) for a in combinations(first[i::n], size))
def family(sets, holders): return tuple(sorted({tuple(sorted(a + (j,))) for a in sets for j in holders if j not in a}))
def word_at(fam, j, b, slots, senders):
    E = SE.POINT[fam]; z = E.at(1)
    for t in tuple(slots) + tuple(l for l in senders if l not in b): z = E.mul(z, E.sub(E.at(j), E.at(t)))
    return z
def stream(ring, n, key, b, *label): return np.frombuffer(H(key, b, "cover", *label, size=n), np.uint8) & 31 if ring is B else values(ring, n, None, key, b, "cover", *label)
def at_point(ring, x, pts):
    """The value at x of the polynomial through these points. A point that is None counts as zero."""
    v = None
    for j, m in pts.items():
        if m is not None: t = scale(ring, weight(ring.fam, x, j, tuple(pts)), m); v = t if v is None else ring.add(v, t)
    return v
def coords(W, m, at):
    """The named coordinates of one element of a check field, over the values."""
    at = np.array(at, int)
    return (m[0, at // 64] >> (at % 64).astype(U) & U(1)).astype(np.int64) if W is K else m[0, at].astype(np.int64)
def chain(r, g, whole): h = H("chain", r, g, *whole, size=96); return h[:64], h[64:]
def rank(home):
    out = np.zeros(len(home), int)
    for _, i in lanes(home, len(home)): out[i] = np.arange(len(i))
    return out
def ranged(ends, n): return np.searchsorted(np.array(ends[1:]), np.arange(n), side="right")      # the slot of each place
@functools.cache
def piece_weights(fam, j, V, slots): return np.concatenate([weight(fam, j, a, (a,) + V) * (a not in V) for a in slots]).astype(SE.POINT[fam].dtype)      # a set that holds the point of a slot has no weight there
LAST = {}


class Held(dict):
    def __missing__(s, key): raise Refused("holds")      # a step that reads a value which the party does not hold


class Points:
    """Points of holders and slots, with the keys of one holder or of nobody."""
    def __init__(s, p, j=0, seeds=None, pairs=None):
        s.N, s.f, s.all, s.kappa, s.table = p.N, p.f, tuple(range(1, p.N + 1)), p.kappa, dict(p.slots)
        s.sets, s.seeds, s.pairs, s.mem = list(combinations(s.all, p.f)), {j: seeds}, pairs, {j: None}
    def slots(s, fam): return s.table[fam]
    def more(s, named):
        """The place of a named slot in the table. A slot outside the layout joins it."""
        if named < s.kappa: return named
        if spot(s.N, 2, named) not in s.table[2][s.kappa:]: s.table = {fam: a + (spot(s.N, fam, named),) for fam, a in s.table.items()}
        return s.kappa + s.table[2][s.kappa:].index(spot(s.N, 2, named))
    def phi(s, fam, j, V): return piece_weights(fam, j, V, s.slots(fam))
    lagrange = SlotKeys.lagrange


class Steps(Slot):
    def __init__(s, h, prof, senders, name, covers):
        super().__init__(h.points, h.j, dict(prep=tuple(dict.fromkeys(senders)), outs=())); s.h, s.prof, s.uses, s.need, s.covers = h, prof, h.uses, h.need, covers
        s.g = s.g0 = s.key = name; s.rider, s.cut, s.made = None, None, s.prep      # covers run over the holders in 'made'
    def here(s, rule): return s.uses(rule + " in a run" * (s.rid == "run"))      # gives a rule a second name in runs; a rule read by uses() or need() has one name in key generation, batches and runs

    def put(s, kind, ring, name, n, pieces, panel=None, row=True, pair=None, label=None, also=(), at=None):
        """A kept or open place. With no panel it is packed. The first pieces name the slot of each lane, and 'also' lists further slots of the mask."""
        home, box, label = np.full(n, -1), Box(), label or (s.r + 1, name)
        for x in pieces: home[x.idx[home[x.idx] < 0]] = x.s
        if panel is None and home.max() >= s.prof.kappa: raise Refused("position")      # a bundle has no position for a slot outside the layout
        if kind == "kept" and at is None and len(set(home)) > 1 and not s.here("position over slots"): at = rank(home)
        mask = lambda t, lab=label: s.draw(ring, "mask", lab, n, slot=t, at=at)
        box.mu = ring.zero(n) if kind == "open" else mask(home); s.log["mask", name] = box.mu
        def form(x):
            out = x.val if x.val is not None else x.lin if x.lin is not None else ring.zero(len(x.idx))
            for a, b in x.prods if x.val is None else (): out = ring.add(out, ring.mul(a, b))
            return out
        def done(e):
            box.e, box.v = e, ring.add(box.mu, ring.const(e))
            box.w = [ring.add(mask(t, label if s.uses("same pieces") else (label, "again")), ring.const(e)) for t in also]
            if row and (name[0] not in ("again", "D", "digit", "top", "fetch", "low") or s.uses("row of " + name[0])): s.rows.append(Box(ring=ring, name=name, n=n, pieces=pieces + linear(home, ring.sub(ring.zero(n), box.v)), pair=pair))
        out = ring.sub(ring.zero(n), box.mu)
        if panel is None:
            for x in pieces:
                if (home[x.idx] != x.s).any(): raise Refused("holds")      # no sharing in the slot of the position
                out[x.idx] = ring.add(out[x.idx], form(x))
            s.places.append(Box(kind=kind, ring=ring, name=name, n=n, senders=None, msg=out, home=home, done=done, mod=None, top=None))
            return box
        def term(only=None):
            L = s.keys.lagrange(ring.fam, s.j, panel); t = scale(ring, L[home], out)
            for x in pieces:
                if only in (None, x.s): t[x.idx] = ring.add(t[x.idx], scale(ring, L[x.s], form(x)))
            return ring.pr(t)
        used = sorted({x.s for x in pieces})
        if kind != "open" or sum(len(x.idx) for x in pieces) == n or len(used) == 1 or s.uses("one term"): s.place(kind, ring, name, n, panel, term, done); return box
        got = {}
        def some(t, e):
            got[t] = e
            if len(got) == len(used): done(functools.reduce(lambda a, b: plus(ring, a, b), got.values()))
        for t in used: s.place(kind, ring, name[:-1] + (("slot", t), name[-1]), n, panel, lambda t=t: term(t), lambda e, t=t: some(t, e))
        return box
    def draw(s, ring, use, name, n, owner=None, slot=0, at=None):
        """'at' gives the position of each value, where a dropped rule lets values share one."""
        if at is None: return super().draw(ring, use, name, n, owner, slot)
        out = ring.zero(n)
        for V in s.keys.sets:
            if s.j not in V: out = ring.add(out, scale(ring, s.keys.phi(ring.fam, s.j, V)[slot], ring.const(s.piece(V, ring, use, name, n)[at])))
        return out

    def cover(s, ring, n, j, b, key, r, g):
        w = stream(ring, n, key, b, r, g if s.uses("digest in covers") else s.g0)
        if ring is N_ and not s.uses("uniform covers"): w = w & 1
        return ring.mul(word_at(ring.fam, j, b, s.keys.slots(ring.fam)[:s.prof.kappa], s.made if s.here("zeros at the preparers") else s.keys.all), w if s.uses("position of a cover") else w[np.arange(n) // 2 * 2])
    def bundle(s, ring, places):
        a = s.keys.slots(ring.fam)[:s.prof.kappa]; x = [np.concatenate([t.msg[t.home == i] for t in places]) for i in range(len(a))]
        n = max(map(len, x)); n = -(-n // 5) if ring is B else n; out = ring.zero(n)
        for i, v in enumerate(x):
            v = np.concatenate([v, ring.zero(n * (5 if ring is B else 1) - len(v))])
            if ring is B: v = np.bitwise_xor.reduce(EM[(1 << np.arange(5))[:, None], v.reshape(5, n)])
            out = ring.add(out, ring.mul(weight(ring.fam, s.j, a[i], a), v))
        for b, key in s.covers.items():
            if b == s.made[-len(b):] and not s.uses("all sets"): continue
            if set(b) <= set(s.made) or not s.here("sets among the preparers"): out = ring.add(out, s.cover(ring, n, s.j, b, key, s.r + 1, s.g))
        return out
    def macs(s, use, senders):
        """A round of MACs on the name, summed toward each party. Gives whether the sum holds."""
        mac = lambda a, v: values(K, 1, None, s.keys.pairs[min(a, v), max(a, v)], use, s.g0, a, v)[0, :4]
        got = (yield dict(id=s.g0, macs={v: mac(s.j, v) for v in s.prep if v != s.j and s.j in senders})).get("mac")
        if not (isinstance(got, np.ndarray) and (got.shape, got.dtype) == ((4,), U)): raise Refused("form")
        return bool((got == np.bitwise_xor.reduce([mac(a, s.j) for a in senders if a != s.j])).all())
    def message(s):
        places, s.places, rider, s.rider = s.places, [], s.rider, None
        packed = {r: [t for t in places if t.senders is None and t.ring is r] for r in (B, P, N_)}
        m = dict(id=s.g0, round=s.r + 1, g=s.g, senders=s.prep, verdict=rider and rider.out,
                 places=[dict(ring=t.ring.name, name=t.name, n=t.n, senders=t.senders, msg=t.msg) for t in places if t.senders is not None],
                 bundles=[dict(ring=r.name, name=("bundle", r.name), msg=s.bundle(r, t), members=[dict(name=x.name, n=x.n, home=x.home) for x in t]) for r, t in packed.items() if t])
        s.r += 1; s.log["g", s.r] = s.g
        return places, rider, m
    def round(s):
        places, rider, m = s.message()
        reply = yield m
        got, sums = reply.get("values"), reply.get("sums")
        if got is None or got.keys() != {t.name for t in places} or (sums is None) != (rider is None): raise Refused("fields")
        if not all(fits(got[t.name], t.ring, t.n) for t in places): raise Refused("form")
        if places: s.g, s.key = chain(s.r, s.g, [got[t.name] for t in places if t.senders is not None or s.uses("bundles in the chain")])
        for t in places: t.done(got[t.name])
        if rider:
            if sums.keys() != rider.own.keys(): raise Refused("fields")
            s.need(form_of_a_sum=all(isinstance(sums[W], np.ndarray) and sums[W].shape == x.shape and sums[W].min(initial=0) >= 0 and sums[W].max(initial=0) < RING[W].mod for W, x in rider.own.items()))
            rider.ok = s.h.corrupt or all(not ((sums[W] + x[:len(sums[W])]) % RING[W].mod).any() for W, x in rider.own.items())

    def coin(s, ring, n, *tag, key=None):
        """Weights and coins lie in the whole check field."""
        if s.cut and ring is W_ and "level" not in tag and not s.uses("whole weights"): return W_.up(values(N_, n, None, "coin", s.key, *tag))
        return super().coin(ring, n, *tag, key=key)
    def weights(s, W, n):
        """As in the engine. Parties on one digest form the same products, so the last ones are kept."""
        side = int(n**0.5) + 1; a, b = (s.coin(W, side, W.name, i) for i in (0, 1)); at = (W.name, n, a.tobytes(), b.tobytes())
        if at not in LAST:
            if len(LAST) > 8: LAST.clear()
            LAST[at] = W.mul(a[np.arange(n) // side], b[np.arange(n) % side])
        return LAST[at]
    def fold(s, W, rows, flat):
        L = s.log[W.name] = Box(coins=[], left={}); X, Y, Z, at = {}, {}, {}, 0
        paired = all(r.pair is not None for r in rows)
        if paired: al, be = s.coin(W, 64, W.name, 0), s.coin(W, 25, W.name, 1)
        else: w = s.weights(W, sum(r.n for r in rows))
        for r in rows:
            o = W.mul(al[r.pair[0]], be[r.pair[1]]) if paired else w[at:at + r.n]
            if not paired and not s.uses("weights through slots"): o = o[np.arange(r.n) % -(-r.n // s.prof.kappa)]
            at, by = at + r.n, W.mul if r.ring.whole else W.sc
            for x in r.pieces:
                if x.join:      # the rows of Fetch: one product for each column, inside a part and a slot
                    left, right, a, b = x.join; t = x.s if s.uses("join inside a slot") else 0
                    X.setdefault(t, []).append(left.T @ al[a] % p); Y.setdefault(t, []).append(right.T @ be[b] % p); L.left.setdefault(t, []).append(("b", r.name, x.idx, al[a], left.shape[1]))
                for h, (u, v) in enumerate(x.prods):
                    X.setdefault(x.s, []).append(by(u, o[x.idx])); Y.setdefault(x.s, []).append(W.up(v)); L.left.setdefault(x.s, []).append(("a", r.name, x.idx, o[x.idx], h))
                if x.lin is not None: Z[x.s] = W.sub(Z.get(x.s, W.zero(1)), W.total(by(x.lin, o[x.idx])))
        X, Y = ({t: np.concatenate(v) for t, v in d.items()} for d in (X, Y))
        over = lambda: set(X) | set(Z) if s.uses("sum over all slots") else set(X) | {0}
        if flat or not X: return [{t: W.sub(W.dot(X[t], Y[t]) if t in X else W.zero(1), Z.get(t, W.zero(1))) for t in over()}]
        for t in X:
            last = s.draw(W, "last", (s.lab, W.name, t if s.uses("slot in the position of x0") else 0), 1, slot=t) if t == min(X) or s.uses("x0 for each slot") else W.zero(1)
            X[t], Y[t] = np.concatenate([X[t], last]), np.concatenate([Y[t], W.zero(1)])
        room = max(map(len, X.values())) if s.uses("room in each slot") else len(X[min(X)])
        for i, b in enumerate(plan := sizes(room)):
            size = int(np.prod(plan[i + 1:], dtype=int))
            X, Y = ({t: np.concatenate([v, W.zero(max(b * size - len(v), 0))])[:b * size].reshape((b, size) + W.tail) for t, v in d.items()} for d in (X, Y))
            def node(v, m):
                out = v[m] if m < b else W.zero(size)
                for t in range(b if m >= b else 0): out = W.add(out, W.sc(weight(W.fam, m, t, tuple(range(b))), v[t]))
                return out
            k, every = 2 * b - 2, np.arange(2 * b - 2)
            parts = [piece(0, every, lin=W.zero(k))] + [piece(t, every, val=np.concatenate([W.dot(node(X[t], m), node(Y[t], m)) for m in range(1, k + 1)])) for t in X]
            G_ = s.put("level", W, ("level", W.name, i), k, parts, s.prep, False, label=(s.lab, "level", W.name, i))
            yield
            z = s.coin(W, 1, W.name, "level")
            if W.node(z): raise Refused("node")
            L.coins.append((b, z)); c = basis(W, k + 1, z.tobytes())
            mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
            first = mix(np.concatenate([W.sub(Z.get(0, W.zero(1)), W.total(G_.v[:b - 1])), G_.v])[:, None], k + 1)
            Z = {t: W.mul(c[0], v) for t, v in Z.items()} | {0: first}
            X, Y = ({t: mix(v, b) for t, v in d.items()} for d in (X, Y))
        by = s.prep if s.uses("Open from all") else tuple(sorted(s.prep))[:s.f + 1]
        x = {t: s.put("open", W, ("open", W.name, t), 1, [piece(t, np.arange(1), lin=X[t])], by, False) for t in X}
        yield
        gaps = [{t: W.sub(X[t], x[t].e)} for t in sorted(X) if t == min(X) or s.uses("each opened entry")]
        whole = {t: W.sub(W.mul(x[t].e, Y[t]) if t in X else W.zero(1), Z.get(t, W.zero(1))) for t in over()}
        return gaps + [whole]
    def verdict(s, tested, ties=()):
        """Forms the messages of Verdict, which ride on the next round. With short verdicts only the coordinates of the profile leave. In the rings in 'ties' the first wire is the gap of the ties."""
        part = {}
        for v in s.prep:
            part[v] = {}
            for W, wires in tested.items():
                m, L = W.zero(1), s.keys.lagrange(W.fam, s.j, s.prep)
                for i, d in enumerate(wires):
                    own = (i if s.uses("blind for each slot") else 0) if i < len(wires) - 1 else i if s.uses("blind of the sum") else 0
                    one = s.uses("one blind for the ties") if i == 0 and W in ties else s.uses("one blind in all slots")
                    for t, x in d.items():
                        b = s.draw(W, "blind", (s.lab, v if s.uses("blind for each target") else 0, own, 0 if one else t), 1, slot=t)
                        if s.cut and not s.uses("whole blinds"): b = s.draw({K: B, F: P, W_: N_}[W], "blind", (s.lab, v, own), 1, slot=t); m = W.add(m, scale(W, L[t], W.sc(b, x))); continue
                        m = W.add(m, scale(W, L[t], W.mul(b, x)))
                part[v][W.name] = coords(W, W.add(m, s.pads(W, 1, None, s.prep, "verdict", s.g, v)), s.cut[W.name] if s.cut else range(WIDTH[W.name]))
        s.rider = Box(own=part.pop(s.j), out=part, ok=False); s.log["own"] = s.rider.own
        return s.rider
    def checked(s, rows, flat, more={}):
        tested = yield from s.tested(rows, flat)
        for W, gap in more.items(): tested.setdefault(W, []).insert(0, gap)
        v = s.verdict(tested, more)
        yield from s.round()
        return v.ok
