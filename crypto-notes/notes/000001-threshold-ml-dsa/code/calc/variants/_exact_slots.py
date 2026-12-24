"""The engine on slots for proofs/exact-on-slots.md: forms, bundles under covers, the check with parts, and a coordinator that drives each party on its own."""
from _exact_engine import *

mod = lambda ring: ring.mod if ring.fam else 32
KEEP = {"K": 160, "F": 7, "P": 16}      # coordinates of a short verdict


class SlotKeys(Keys):
    def __init__(s, N, f, kappa, seed):
        super().__init__(N, f, seed)
        n = (N - f - 1) // (kappa - 1); first = s.all[:f + n * (kappa - 1) + 1]
        s.kappa, s.anchors = kappa, [a for i in range(n) for a in combinations(first[i::n], kappa)]
        assert all(any(set(a) <= set(h) for a in s.anchors) for h in combinations(s.all, N - f))
        s.covers = {b: H(seed, "cover", b, size=32) for b in sorted({tuple(sorted(a + (j,))) for a in s.anchors for j in s.all if j not in a})}

    def slots(s, fam): return tuple(0 if i == 0 else s.N + i if fam == 0 else SE.POINT[fam].mod - i for i in range(s.kappa))
    def phi(s, fam, j, V): return np.concatenate([weight(fam, j, a, (a,) + V) for a in s.slots(fam)])
    def lagrange(s, fam, j, panel): return np.concatenate([weight(fam, a, j, panel) for a in s.slots(fam)])


def piece(slot, idx, prods=(), lin=None, val=None, join=None): return Box(s=slot, idx=idx, prods=list(prods), lin=lin, val=val, join=join)
def lanes(slot, n):
    """The lanes of each slot."""
    slot = np.broadcast_to(slot, n)
    return [(int(s), np.nonzero(slot == s)[0]) for s in np.unique(slot)]
def linear(slot, x): return [piece(s, i, lin=x[i]) for s, i in lanes(slot, len(x))]
def scale(ring, w, x): return ring.sc(np.atleast_1d(w), x)
def short(W, m):
    m = m.copy()
    if W is K: m[:, 2] &= U(2**32 - 1); m[:, 3:] = 0
    else: m[:, KEEP[W.name]:] = 0
    return m


def decode(keys, ring, msgs, zero=()):
    """The slots of a bundle from the points of its senders and from slots that are known to be zero."""
    a = keys.slots(ring.fam); nodes = tuple(msgs) + tuple(a[z] for z in zero); out = []
    for x in a:
        v = 0
        for j, m in msgs.items(): t = ring.mul(weight(ring.fam, x, j, nodes), m); v = t if isinstance(v, int) else ring.add(v, t)
        out.append((v[None] >> np.arange(5, dtype=np.uint8)[:, None] & 1).ravel() if ring is B else v)
    return out


class Slot(Party):
    lab, rider, gaps, cur = "batch", None, {}, 0

    def draw(s, ring, use, name, n, owner=None, slot=0):
        out = ring.zero(n)
        for V in s.keys.sets:
            if s.j not in V and owner not in V:
                out = ring.add(out, scale(ring, s.keys.phi(ring.fam, s.j, V)[slot], ring.const(s.piece(V, ring, use, name, n))))
        return out

    def of_set(s, ring, V, x, n, slot=0): return ring.zero(n) if s.j in V else scale(ring, s.keys.phi(ring.fam, s.j, V)[slot], ring.const(x()))

    def input(s, ring, name, owner, n, value):
        box, label = Box(s=s.cur), (s.r + 1, name); mu, box.mask = s.draw(ring, "mask", label, n, owner, s.cur), s.know(ring, "mask", label, n, owner)
        def msg(): box.x = value(box.mask); return plus(ring, box.x, box.mask, None, -1)
        def done(e): box.e, box.v = e, ring.add(mu, ring.const(e))
        s.place("input", ring, name, n, (owner,), msg, done, pad=False)
        return box

    def put(s, kind, ring, name, n, pieces, panel=None, row=True, pair=None, label=None, also=None):
        """A kept or open place. With no panel it is packed. The first pieces name the slot of each lane, and 'also' gives the mask a second form."""
        home, box = np.full(n, -1), Box()
        for x in pieces: home[x.idx[home[x.idx] < 0]] = x.s
        box.mu = ring.zero(n) if kind == "open" else s.draw(ring, "mask", label or (s.r + 1, name), n, slot=home)
        def form(x):
            out = x.val if x.val is not None else x.lin if x.lin is not None else ring.zero(len(x.idx))
            for a, b in x.prods if x.val is None else (): out = ring.add(out, ring.mul(a, b))
            return out
        def done(e):
            box.e, box.v = e, ring.add(box.mu, ring.const(e))
            if also is not None: box.w = ring.add(s.draw(ring, "mask", label or (at, name), n, slot=also), ring.const(e))
            if row and ("row", name[0]) not in s.drop: s.rows.append(Box(ring=ring, name=name, n=n, pieces=pieces + linear(home, ring.sub(ring.zero(n), box.v)), pair=pair))
        at, out = s.r + 1, ring.sub(ring.zero(n), box.mu)
        if panel is None:
            for x in pieces:
                assert (home[x.idx] == x.s).all()
                out[x.idx] = ring.add(out[x.idx], form(x))
            s.places.append(Box(kind=kind, ring=ring, name=name, n=n, senders=None, msg=out, home=home, done=done, mod=None, to=None, top=None, join=None))
            return box
        def term():
            L = s.keys.lagrange(ring.fam, s.j, panel); t = scale(ring, L[home], out)
            for x in pieces: t[x.idx] = ring.add(t[x.idx], scale(ring, L[x.s], form(x)))
            return ring.pr(t)
        s.place(kind, ring, name, n, panel, term, done)
        return box

    def bundle(s, ring, places):
        keys, a = s.keys, s.keys.slots(ring.fam)
        x = [np.concatenate([t.msg[t.home == i] for t in places]) for i in range(keys.kappa)]
        n = max(map(len, x)); n = -(-n // 5) if ring is B else n; out = ring.zero(n)
        for i, v in enumerate(x):
            v = np.concatenate([v, ring.zero(n * (5 if ring is B else 1) - len(v))])
            if ring is B: v = np.bitwise_xor.reduce(EM[(1 << np.arange(5))[:, None], v.reshape(5, n)])
            out = ring.add(out, ring.mul(weight(ring.fam, s.j, a[i], a), v))
        for b, key in keys.covers.items() if "covers" not in s.drop else ():
            if s.j in b and set(b) <= set(s.prep):
                z = ring.at(1)
                for t in a + tuple(l for l in s.prep if l not in b): z = ring.mul(z, ring.sub(ring.at(s.j), ring.at(t)))
                lab = (key, b, "cover", s.r + 1, s.g)
                out = ring.add(out, ring.mul(z, np.frombuffer(H(*lab, size=n), np.uint8) & 31 if ring is B else values(ring, n, None, *lab)))
        return out

    def round(s):
        places, s.places, rider, s.rider = s.places, [], s.rider, None
        packed = {r: [t for t in places if t.senders is None and t.ring is r] for r in (B, P, N_)}
        msg = Box(places=places, bundles={r: s.bundle(r, t) for r, t in packed.items() if t}, verdict=rider and rider.out)
        s.r += 1; s.log["g", s.r] = s.g
        reply = yield msg
        for t in places:
            e = reply.get(t.name)
            if e is None or not fits(e, t.ring, t.n, t.top or t.mod): raise Stop("form")
            if t.kind in ("input", "note") and t.senders[0] == s.j and (e != t.msg).any(): raise Stop("own list")
        if places:
            out = H("chain", s.r, s.g, *[reply[t.name] for t in places], size=96); s.g, s.key = out[:64], out[64:]
        for t in places: t.done(reply[t.name])
        if rider:
            got = reply.get("verdict") or {}
            if "form" not in s.drop and not all(fits(got.get(W), W, 1) for W in rider.own): raise Stop("form")
            rider.ok = all(W in got and not W.add(got[W], m).any() for W, m in rider.own.items())

    def fold(s, W, rows, flat):
        L = s.log[W.name] = Box(coins=[], left={}); X, Y, Z, at = {}, {}, {}, 0
        paired = all(r.pair is not None for r in rows)
        if paired: al, be = s.coin(W, 64, W.name, 0), s.coin(W, 25, W.name, 1)
        else: w = s.weights(W, sum(r.n for r in rows))
        for r in rows:
            o = W.mul(al[r.pair[0]], be[r.pair[1]]) if paired else w[at:at + r.n]
            at, by = at + r.n, W.mul if r.ring.whole else W.sc
            for x in r.pieces:
                if x.join:      # the rows of Fetch: one product for each column
                    left, right, a, b = x.join
                    X.setdefault(x.s, []).append(left.T @ al[a] % p); Y.setdefault(x.s, []).append(right.T @ be[b] % p); L.left.setdefault(x.s, []).append(("b", r.name, x.idx, al[a], left.shape[1]))
                for h, (u, v) in enumerate(x.prods):
                    X.setdefault(x.s, []).append(by(u, o[x.idx])); Y.setdefault(x.s, []).append(W.up(v)); L.left.setdefault(x.s, []).append(("a", r.name, x.idx, o[x.idx], h))
                if x.lin is not None: Z[x.s] = W.sub(Z.get(x.s, W.zero(1)), W.total(by(x.lin, o[x.idx])))
        X, Y = ({t: np.concatenate(v) for t, v in d.items()} for d in (X, Y))
        if flat or not X:
            return [{t: W.sub(W.dot(X[t], Y[t]) if t in X else W.zero(1), Z.get(t, W.zero(1))) for t in set(X) | set(Z)}]
        for t in X:
            bare = "x0 for each slot" in s.drop and t != min(X)
            X[t], Y[t] = np.concatenate([X[t], W.zero(1) if bare else s.draw(W, "last", (s.lab, W.name, t), 1, slot=t)]), np.concatenate([Y[t], W.zero(1)])
        for i, b in enumerate(plan := sizes(max(map(len, X.values())))):
            size = int(np.prod(plan[i + 1:], dtype=int))
            X, Y = ({t: np.concatenate([v, W.zero(b * size - len(v))]).reshape((b, size) + W.tail) for t, v in d.items()} for d in (X, Y))
            def node(v, m):
                out = v[m] if m < b else W.zero(size)
                for t in range(b if m >= b else 0): out = W.add(out, W.sc(weight(W.fam, m, t, tuple(range(b))), v[t]))
                return out
            k, every = 2 * b - 2, np.arange(2 * b - 2)
            parts = [piece(0, every, lin=W.zero(k))] + [piece(t, every, val=np.concatenate([W.dot(node(X[t], m), node(Y[t], m)) for m in range(1, k + 1)])) for t in X]
            G_ = s.put("kept", W, ("level", W.name, i), k, parts, s.prep, False, label=(s.lab, "level", W.name, i))
            yield
            z = s.coin(W, 1, W.name, "level")
            if W.node(z): raise Stop("node")
            L.coins.append((b, z)); c = basis(W, k + 1, z.tobytes())
            mix = lambda v, n: W.total(np.stack([W.mul(c, x) for c, x in zip(basis(W, n, z.tobytes()), v)]))[0]
            first = mix(np.concatenate([W.sub(Z.get(0, W.zero(1)), W.total(G_.v[:b - 1])), G_.v])[:, None], k + 1)
            Z = {t: W.mul(c[0], v) for t, v in Z.items()} | {0: first}
            X, Y = ({t: mix(v, b) for t, v in d.items()} for d in (X, Y))
        by = s.req["openers"] if "Open from all" in s.drop else s.prep
        x = {t: s.put("open", W, ("open", W.name, t), 1, [piece(t, np.arange(1), lin=X[t])], by, False) for t in X}
        yield
        gaps = [{t: W.sub(X[t], x[t].e)} for t in X]
        if "a blind for each slot" in s.drop: gaps = [{t: v for d in gaps for t, v in d.items()}]
        return gaps + [{t: W.sub(W.mul(x[t].e, Y[t]) if t in X else W.zero(1), Z.get(t, W.zero(1))) for t in set(X) | set(Z)}]

    def tested(s, rows, flat):
        used = [W for W in SE.CHECK if any(r.ring.fam == W.fam for r in rows)]
        run = par(*[s.fold(W, [r for r in rows if r.ring.fam == W.fam], flat) for W in used])
        while True:
            try: next(run)
            except StopIteration as end: return dict(zip(used, end.value))
            yield from s.round()

    def verdict(s, tested, cut=False):
        """Forms the messages of Verdict, which ride on the next round."""
        part = {}
        for v in s.prep:
            part[v] = {}
            for W, wires in tested.items():
                m, L = W.zero(1), s.keys.lagrange(W.fam, s.j, s.prep)
                for i, d in enumerate(wires):
                    for t, x in d.items():
                        name = (s.lab, v, i, t if "one blind for parts" in s.drop else 0)
                        m = W.add(m, scale(W, L[t], W.mul(s.draw(W, "blind", name, 1, slot=t), x)))
                m = W.add(m, s.pads(W, 1, None, s.prep, "verdict", s.g, v))
                part[v][W] = short(W, m) if cut else m
        s.rider = Box(own=part.pop(s.j), out=part, ok=False)
        return s.rider

    def batch(s, prog):
        if set(s.prep) != set(s.keys.all) and "packing among all" not in s.drop: raise Stop("request")
        return (yield from super().batch(prog))

    def check(s):      # of a batch
        tested = yield from s.tested(s.rows, s.req["fix"].get("no fold"))
        for W, gap in s.gaps.items(): tested.setdefault(W, []).append(gap)
        v = s.verdict(tested)
        yield from s.round()
        return v.ok


class Process:
    """One party in one run. msg is what it has sent last, and out what it ended with."""
    def __init__(s, party, run): s.party, s.run, s.out = party, run, None; s.give(None)
    def give(s, reply):
        try: s.msg = s.run.send(reply)
        except (Stop, StopIteration) as end: s.msg, s.out = None, end.value if isinstance(end, StopIteration) else str(end)
    def close(s): s.run.close(); s.msg, s.out = None, s.out or "closed"


def answer(keys, sent, zero=()):
    """The sums of the messages in 'sent': the public reply, and the private one for each target."""
    first = next(iter(sent.values()))
    if isinstance(first, dict):      # MACs
        return {}, {v: np.bitwise_xor.reduce([m[v] for m in sent.values() if v in m] + [np.zeros(4, U)]) for v in keys.all}
    out = {}
    for r in first.bundles:
        got, at = decode(keys, r, {j: m.bundles[r] for j, m in sent.items() if r in m.bundles}, zero), [0] * keys.kappa
        for t in first.places:
            if t.senders is None and t.ring is r:
                out[t.name] = e = np.zeros(t.n, r.dtype)
                for i, idx in lanes(t.home, t.n): e[idx], at[i] = got[i][at[i]:at[i] + len(idx)], at[i] + len(idx)
    for t in first.places:
        if t.senders is not None: out[t.name] = add_up(t, [x.msg for m in sent.values() for x in m.places if x.name == t.name and x.msg is not None])
    to = {v: {W: W.total(np.concatenate([m.verdict[v][W] for m in sent.values() if m.verdict and v in m.verdict] + [W.zero(1)])) for m in sent.values() if m.verdict for x in m.verdict.values() for W in x} for v in keys.all}
    return out, to


def step(keys, procs, log, move=None, zero=()):
    """One round among these processes. The log keeps true sums and messages, and under "to" the private replies, which 'move' may change too."""
    sent = {j: x.msg for j, x in procs.items() if x.msg is not None}
    if not sent: return False
    true, to = answer(keys, sent, zero); log |= true; log.setdefault("sent", []).append(sent)
    told, log["to"] = {k: e.copy() for k, e in true.items()}, to
    if move: move(told, log)
    log.setdefault("told", []).append(told)
    for j in sent: procs[j].give(to[j] if isinstance(sent[j], dict) else told | {"verdict": to[j]})
    return True


def drive(keys, procs, move=None, rounds=999, zero=()):
    log = {"party": {j: x.party for j, x in procs.items()}}
    while rounds and step(keys, procs, log, move, zero): rounds -= 1
    for x in procs.values(): x.close()
    return {j: x.out for j, x in procs.items()}, log
