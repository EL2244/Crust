"""The engine for coins on dealt bits (proofs/pingo-wider-check.md, section 3.2), as steps of the parties of _wider_parties.py.

Bits have points in GF(32). The check runs in L = GF(32)[Z]/(Z^51 + Z^6 + Z^3 + Z + 1), which has 2^255 elements, and in L tensor GF(32), whose elements are five rows in L.
Dealings, pads, MACs, the chain, the test of form, rows, levels and last lists are real, on SHAKE256. Two things are simpler than in the text:
each dealer has its own receivers that subtract (the next signers in cyclic order), and each slice travels as a whole element.
"""
from math import isqrt

import _shared_coin as SC
from _wider_parties import *

X = lambda a, axis=0: np.bitwise_xor.reduce(a, axis=axis)
BIT = np.arange(5, dtype=np.uint8)
TRACE = np.array([X([(lambda y: [y := int(TIMES[y, y]) for _ in range(5)])(x)], 1)[0] for x in range(32)], np.uint8)
DUAL = [next(t for t in range(32) if [TRACE[TIMES[t, 1 << s]] for s in range(5)] == [int(s == u) for s in range(5)]) for u in range(5)]
ONE = np.eye(1, 51, dtype=np.uint8)[0]


def times(a, b, add=False):
    """Products in L along the last axis, or their sum."""
    a, b = np.broadcast_arrays(a, b)
    out = np.zeros((101,) if add else a.shape[:-1] + (101,), np.uint8)
    for i in range(51):
        if b[..., i].any():
            y = TIMES[b[..., i:i + 1], a]
            out[..., i:i + 51] ^= X(y.reshape(-1, 51)) if add else y
    for k in range(100, 50, -1):
        for d in (0, 1, 3, 6):
            out[..., k - 51 + d] ^= out[..., k]
    return out[..., :51]


def power(a, n):
    out = ONE
    for bit in bin(n)[2:]:
        out = times(out, out)
        out = times(out, a) if bit == "1" else out
    return out


over = lambda a, b: times(a, power(b, 2**255 - 2))
z = np.roll(ONE, 1)
assert (power(z, 2**51) == z).all() and all((power(z, 2**d) != z).any() for d in (3, 17)) and set(TRACE) == {0, 1}  # so L is a field
whole = lambda n, *label: draw(TWO, 51 * n, *label).reshape(n, 51)
rows = lambda x: x[..., None] >> BIT & 1
flip = lambda c: X(rows(c).transpose(2, 1, 0) << BIT, 2)  # 255 values in GF(32), as five rows in L, and back
trace = lambda c, A, B: times(A, np.stack([X(B * TRACE[TIMES[c, TIMES[1 << s, 1 << BIT]]][:, None], -2) for s in range(5)], -2), True)


def basis(n, t):
    """The Lagrange weights of the nodes 0 .. n - 1 at an element of L."""
    out = np.tile(ONE, (n, 1))
    for m in range(n):
        i = np.arange(n) != m
        out[i] = TIMES[np.array([inv(TWO, k ^ m) for k in range(n) if k != m])[:, None], times(out[i], t ^ ONE * m)]
    return out


@lru_cache(64)
def pair_of(n, *label): return whole(isqrt(n) + 1, 0, *label), whole(isqrt(n) + 1, 1, *label)
@lru_cache(64)
def weights(n, count, *label): return (lambda a, b: times(a[np.arange(count) // len(a)], b[np.arange(count) % len(a)]))(*pair_of(n, *label))


def weighted(v, *label):
    """The sum of values in GF(32) under weights that are products of two coins."""
    a, b = pair_of(len(v), *label)
    return times(a, X(TIMES[np.append(v, [0] * (len(a)**2 - len(v))).astype(np.uint8).reshape(len(a), -1, 1), b], 1), True)


def short(w, r, active, chain, far, shown):
    """The circuit of the small attempt: seven fair bits are the coin, and sums have eight bits."""
    if r > 8:
        l, add = r - 9, lambda *names: X([w[n] for n in names])
        low = (1 ^ shown[l - 1]) * add(("w", l - 1), ("E", l - 1)) if l else w[0]
        return [(("s", l), [(w["w", l - 1], w["E", l - 1])] if l else [], add(("w", l), ("E", l)) ^ low, 0)]
    out, column = [], [w["b", s, r - 1] for s in range(len(active[0]))] + [w[n] for n in w if n and n[:2] == ("carry", r - 1)]
    total_ = column.pop(0)
    while column:
        x, y = column.pop(0), column.pop(0) if column else w[0]
        out += [(("carry", r, len(column)), [(total_ ^ y, x ^ y)], y, 1)] if r < 8 else []
        total_ = total_ ^ x ^ y
    w["w", r - 1] = total_
    return out


class Shape:
    """The program of a pool and the layout of the deals. All of it follows from the row and the name."""

    def __init__(s, x, o):
        s.every, s.n, s.T, s.d = [(b, k) for b, size in enumerate(o["sizes"]) for k in range(size)], x.L.bits, len(o["S"]), o["deg"]
        s.K, s.A, full, Tp = len(s.every), [o["A"][b] for b, _ in s.every], s.n == 13, len(o["A"][0])
        s.circuit, s.rounds, s.chain, s.far = (SC.circuit, 25, 14, round((sum(o["d"]["window"]) / 2 + 4096 - 128) / 256)) if full else (short, 16, 0, 0)
        s.fair, carries = 108 if full else 7, []
        for _ in range(s.n - 1):
            carries.append((Tp + (carries or [0])[-1]) // 2)
        s.masks, products = (135 if full else 0) + sum(carries), (219 if full else 0) + sum(carries) + s.n - 1
        s.plan, out = SC.sizes(s.K * products + 3), s.T - s.d
        s.plain, s.wide = s.K * (s.fair + s.masks), 51 * (sum(2 * b - 2 for b in s.plan) + 11)
        s.five, s.each, s.own = 5 * -(-s.plain // (5 * out)), -(-s.wide // out), {i: x.owned(o, i) if x.blocks(o, i) else 0 for i in o["S"]}
        s.deal = {i: x.deal(o, TWO, i, s.d, s.own[i] + s.five + s.each, (o["pid"], "coin")) for i in o["S"]}
        s.where = {i: {bk: t for t, bk in enumerate(x.tries(o, i))} for i in o["S"]}

    def mix(s, parts):
        """The drawn values: a Vandermonde matrix on the places, which acts on five plain sharings as a matrix of bits."""
        plain, wide, e = [], [], {n: 1 for n in parts}
        for _ in range(s.T - s.d):
            plain.append(X([X(rows(TIMES[e[n], 1 << BIT]).T[None] * y[:s.five].reshape(-1, 1, 5), 2).ravel() for n, y in parts.items()]))
            wide.append(X([TIMES[e[n], y[s.five:]] for n, y in parts.items()]))
            e = {n: TIMES[v, n] for n, v in e.items()}
        return np.append(np.concatenate(plain)[:s.plain], np.concatenate(wide)[:s.wide])

    def wires(s, fair, own):
        w, f = {0: 0 * fair[0]}, iter(fair)
        if s.n == 13:
            w["q", 0] = w[0] + 1
            for t in range(2):
                w |= {("m", t, 0): w["q", 0]} | {("m", t, 1 << b): next(f) for b in range(4)}
                for B, size in enumerate(SC.BLOCKS):
                    w |= {("r", t, B, u): next(f) for u in range(size)}
                    w |= {("p", t, B, 0): w["q", 0], ("p", t, B, 1): w["r", t, B, 0]}
            w |= {("c", u): next(f) for u in range(s.chain)}
            w["q", 1] = w["c", 0]
        else:
            w |= {("E", l): next(f) for l in range(7)} | {("E", 7): w[0]}
        return w | {("b", u, l): np.array([own[A[u]][s.n * s.where[A[u]][bk] + l] for bk, A in zip(s.every, s.A)], np.uint8) for u in range(len(s.A[0])) for l in range(s.n)}

    def clear(s, fair, own):
        """The values d that these bits give."""
        w, shown = s.wires(fair, own), []
        for r in range(1, s.rounds + 1):
            for name, prods, lin, masked in s.circuit(w, r, s.A, s.chain, s.far, shown):
                w[name] = X([x & y for x, y in prods] + [lin])
                shown += [] if masked else [w[name]]
        return dict(zip(s.every, ints(sum(b.astype(int) << l for l, b in enumerate(shown)))))


class Coiner(Signer):
    def engine(s, o):
        o.update(turn="engine", steps=s.steps(o))
        return next(o["steps"])

    def passed(s, o): return o["passed"]

    @step("h", "reply?", "notes?", "macs?", "points?", "slices?")
    def go(s, h, **m):
        """One round of the engine. A refusal ends the run."""
        o = s.mine(s.pools, h, "engine")
        try:
            out = o["steps"].send(m)
        except StopIteration as end:
            o.update(turn="roots", passed=end.value)
            return {}
        o["turn"] = "engine"
        return out

    def steps(s, o):
        S, me, x, pid, sh = o["S"], s.i, s.x(o), o["pid"], Shape(s, o)
        T, d, K, others, form = sh.T, sh.d, sh.K, [j for j in S if j != me], lambda a, like, top=32: isinstance(a, np.ndarray) and a.dtype == np.uint8 and a.shape == like.shape and (a < top).all()
        macs = lambda label, name, what: {v: s.mac(label, name, me, v, what(me, v)) for v in others}
        hears = lambda m, label, name, what: m["macs"] == X([np.frombuffer(s.mac(label, name, j, me, what(j, me)), np.uint8) for j in others]).tobytes()
        pad = lambda r, g, make: X([make("pad", s.pair(l), tuple(sorted((l, me))), r, g) for l in others])
        fits = lambda pts: all((at(TWO, dict(enumerate(pts[:d + 1], 1)), n) == y).all() for n, y in enumerate(pts, 1))
        listing, values, point = sh.deal[me].make(s.key(o))
        cut, n = sh.own[me] + sh.five, sh.own[me]
        off, parts = s.lie.get("off", lambda v: v)(values[:cut] & 30), sh.deal[me].parts(listing)
        gives = lambda v: vec(TWO, parts.get(v, [0] * n)[:n]) ^ off[:n]
        o.update(shape=sh, g=pid, r=1)
        m = yield dict(listing=listing, off=off, macs=macs("join", pid, lambda a, b: 0))
        base(s, sorted(m) == ["macs", "slices"] and sorted(m["slices"]["owned"]) == [i for i in others if sh.own[i]] and form(m["slices"]["drawn"], np.zeros(sh.plain + sh.wide))
             and all(form(y, np.zeros(sh.own[i])) for i, y in m["slices"]["owned"].items()))
        s.need(join=hears(m, "join", pid, lambda a, b: 0))
        drafts = {i: np.append(point[:cut] ^ off, point[cut:]) if i == me else sh.deal[i].draft(s.key(o), me) for i in S}

        def points(slices):
            drawn = sh.mix({s.x(o, i): y[sh.own[i]:] for i, y in drafts.items()}) ^ slices["drawn"]
            return {i: y[:sh.own[i]] ^ slices["owned"].get(i, 0) for i, y in drafts.items() if sh.own[i]}, drawn[:sh.plain], drawn[sh.plain:]
        taken = m["slices"]
        own, plain, wide = points(taken)
        w, g, shown, places, L, at_ = sh.wires(plain[:sh.fair * K].reshape(-1, K), own), H("chain", 1, pid), [], [], lag(TWO, tuple(range(1, T + 1)), 0)[x - 1], sh.fair * K
        for r in range(2, sh.rounds + 2):
            now = sh.circuit(w, r - 1, sh.A, sh.chain, sh.far, shown)
            count = sum(q[3] for q in now) * K
            mu, at_ = iter(plain[at_:at_ + count].reshape(-1, K)), at_ + count
            mu = [next(mu) if q[3] else w[0] for q in now]
            term = np.array([X([TIMES[a, b] for a, b in q[1]] + [q[2], u]) for q, u in zip(now, mu)], np.uint8).reshape(-1, K)
            out = dict(terms=(TIMES[L, term] ^ pad(r, g, lambda *a: draw(TWO, term.size, *a).reshape(term.shape))) & 1)
            if r == 2:
                out["note"] = s.fresh() if s.holds("fresh notes") else bytes(32)
            words = lambda a, b: (gives(b) if a == me else taken["owned"].get(a, gives(me)[:0])) if s.holds("words in the first echo") else 0
            if r == 3:
                out["macs"] = macs("echo", (1, g), words)
            if r == 4:
                out["points"] = wide[-51:] ^ weighted(np.concatenate([*own.values(), plain, wide[:-51]]), second, "form")
                out["macs"] = macs("list", (1, g), lambda a, b: out["points"])
            o.update(g=g, r=r, names=[q[0] for q in now], w=w, bits=(plain, own), first=len(places))
            m = yield out
            base(s, sorted(m.keys() - {"slices"}) == sorted(["reply"] + {2: ["notes"], 3: ["macs"], 4: ["macs", "points"]}.get(r, [])) and form(m["reply"], term, 2))
            late = m.get("slices", {})
            s.need(owned_slices_with_the_first_reply_only="owned" not in late, drawn_slices_with_the_first_reply_only="drawn" not in late)
            base(s, ("slices" in m) == bool(late) and late.keys() <= {"owned", "drawn"})
            if late:  # with the rule dropped, sources take the new slices, and wires that are formed stay
                own, plain, wide = points(taken := taken | late)
            if r == 2:
                base(s, len(m["notes"]) == T and all(len(y) == 32 for y in m["notes"]))
                s.need(own_note=m["notes"][x - 1] == out["note"])
            if r == 3:
                s.need(first_echo=hears(m, "echo", (1, g), words))
            if r == 4:
                y = m["points"]
                base(s, len(y) == T and all(form(u, ONE) for u in y))
                s.need(own_point_of_form=(y[x - 1] == out["points"]).all(), MACs_on_the_points_of_form=hears(m, "list", (1, g), lambda a, b: y[s.x(o, a) - 1]), test_of_form=fits(y))
            for q, u, e in zip(now, mu, m["reply"]):
                w[q[0]] = e ^ u
                shown += [] if q[3] else [e]
                places.append((q[1], q[2] ^ u, e, s.holds("kept places in the batch" if q[3] else "open places in the batch")))
            g = H("chain", r, g, m["reply"], m.get("notes"), m.get("points"))
            second = g if r == 2 else second
        label = (g if s.holds("weights after the last reply") else second, "rows")
        domain = [np.concatenate(list(own.values())) * s.holds("rows of the domain owned"), plain * s.holds("rows of the domain drawn")]
        linear = np.concatenate([TIMES[DUAL[0], lin] * keep for _, lin, _, keep in places] + [TIMES[t, y] for y in domain for t in DUAL[1:]])
        om = weights(len(linear), len(places) * K, *label).reshape(-1, K, 51)
        A = np.concatenate([rows(TIMES[DUAL[0], a])[:, :, None] * (u * keep)[:, None] for (pr, _, _, keep), u in zip(places, om) for a, _ in pr]
                           + [[[weighted(linear >> t & 1, *label) for t in range(5)], flip(wide[-561:-306].reshape(5, 51)) * s.holds("mask of X"), np.zeros((5, 51), np.uint8)]])
        B = np.concatenate([rows(b)[:, :, None] * ONE for pr, *_ in places for _, b in pr] + [[rows(np.uint8(1))[:, None] * ONE, 0 * A[0], flip(wide[-306:-51].reshape(5, 51)) * s.holds("mask of Y")]])
        Z, at_, r = X([X(u * (e * keep)[:, None]) for (_, _, e, keep), u in zip(places, om)]), 0, sh.rounds + 2
        o.update(label=label, rows=len(linear), coins=[], places=places)
        for n_, b in enumerate(sh.plan):
            size = int(np.prod(sh.plan[n_ + 1:]))
            A, B = (np.concatenate([v, np.zeros((b * size - len(v), 5, 51), np.uint8)]).reshape(b, size, 5, 51) for v in (A, B))
            node = lambda v, k: v[k] if k < b else X([TIMES[c, y] for c, y in zip(lag(TWO, tuple(range(b)), k), v)])
            mu, at_ = wide[at_:at_ + 51 * (2 * b - 2)].reshape(-1, 51), at_ + 51 * (2 * b - 2)
            term = np.array([trace(L, node(A, k), node(B, k)) for k in range(1, 2 * b - 1)]) ^ TIMES[L, mu]
            o.update(g=g, r=r, names=None)
            m = yield dict(terms=term ^ pad(r, g, lambda *a: whole(2 * b - 2, *a)))
            base(s, sorted(m) == ["reply"] and form(m["reply"], term))
            old, g, r = g, H("chain", r, g, m["reply"]), r + 1
            coin = whole(1, "coin", g if s.holds("coin after the reply") else old)[0]
            base(s, coin[1:].any() or coin[0] > 14)
            kept = m["reply"] ^ mu
            A, B = (X(times(v, basis(b, coin)[:, None, None])) for v in (A, B))
            Z = times(basis(2 * b - 1, coin), np.concatenate([[Z ^ X(kept[:b - 1])], kept]), True)
            o["coins"].append((b, coin))
        o.update(g=g, r="echo")
        m = yield dict(macs=macs("echo", (2, g), lambda a, b: 0))
        base(s, sorted(m) == ["macs"])
        s.need(second_echo=hears(m, "echo", (2, g), lambda a, b: 0))
        mine = np.concatenate([flip(A[0]), flip(B[0]), [Z]])
        o["r"] = "last"
        m = yield dict(points=mine, macs=macs("list", (2, g), lambda a, b: mine))
        y = m.get("points", ())
        base(s, sorted(m) == ["macs", "points"] and len(y) == T and all(form(u, mine) for u in y))
        value = at_zero(y)
        s.need(own_last_list=(y[x - 1] == mine).all(), MACs_on_the_last_lists=hears(m, "list", (2, g), lambda a, b: y[s.x(o, a) - 1]), degree_of_the_last_lists=fits([u.ravel() for u in y]),
               trace_of_the_product=not gap(value).any())
        spread = {j: own[me] if j == me else sh.deal[me].draft(s.key(o), j)[:n] ^ gives(j) for j in S} if n else None
        return dict(coin=dict(zip(sh.every, ints(sum(b.astype(int) << l for l, b in enumerate(shown))))), dig=g, small=own, own=ints(values[:n] & 1), spread=spread)


at_zero = lambda y: at(TWO, {n: u.ravel() for n, u in enumerate(y, 1)}).reshape(11, 51)
gap = lambda v: trace(1, flip(v[:5]), flip(v[5:10])) ^ v[10]


class Coined(Run):
    """The coordinator. It adds terms and MACs, lists notes and points, and forms the slices from the listings. edit gets the stage ("coin", round)."""

    def engine(r, sent):
        S, sh = r.S, r.o(r.S[0])["shape"]
        parts = {i: sh.deal[i].parts(m["listing"]) for i, m in sent.items()}
        read = lambda i, j: vec(TWO, parts[i].get(j, [0] * sh.deal[i].count)) ^ np.append(sent[i]["off"], np.zeros(sh.each, np.uint8))
        more = {j: dict(slices=dict(owned={i: read(i, j)[:sh.own[i]] for i in S if i != j and sh.own[i]}, drawn=sh.mix({n: read(i, j)[sh.own[i]:] for n, i in enumerate(S, 1) if i != j}))) for j in S}
        while any(sent.values()):
            r.sent, stage, one, got = sent, ("coin", r.o(S[0])["r"]), sent[S[0]], {}
            for j in S:
                m = {**more.pop(j, {}), "h": r.h[j]}
                m |= {"reply": X([y["terms"] for y in sent.values()])} if "terms" in one else {}
                m |= {"notes": [sent[i]["note"] for i in S]} if "note" in one else {}
                m |= {"points": [sent[i]["points"] for i in S]} if "points" in one else {}
                m |= {"macs": r.toward(j, {i: sent[i]["macs"][j] for i in S if i != j})} if "macs" in one else {}
                if (y := r.K[j].go(**r.edit(stage, j, m))) is not None:
                    got[j] = y
            if len(got) < len(S):
                return False
            sent = got
        return True

    def toward(r, j, macs): return X([np.frombuffer(y, np.uint8) for y in macs.values()]).tobytes()
