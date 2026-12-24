"""The link and the check for seed_engine.py (sections 4, 5, 9, 10 and 11 of the engine, and what the other files add)."""
import functools, math
from types import SimpleNamespace as Obj
import numpy as np
from seed_engine_rings import *
from seed_engine_keys import Long
from seed_engine_program import *

# ---------- Algorithm 3 (link) ----------
ORDER = 2**256 - 1
SUMS = {Zq: Obj(sums=9, low=23, high=43, first=0, weights=[2**i - (2**(i - 10) if i >= 10 else 0) for i in range(23)],
                preimage=lambda x: min(x + x // 1023, 2**23 - 1)),
        Zp: Obj(sums=20, low=10, high=31, first=9, weights=[2**i for i in range(10)], preimage=lambda x: x)}
@functools.lru_cache(None)
def windows():  # w^(d 256^i) at [i][d]
    out, base = [], K0.node(2)
    for i in range(32):
        row = K0.node(1)
        while len(row) < 256: row, base = np.concatenate([row, K0.mul(row, base)]), K0.mul(base, base)
        out.append(row)
    return out
def w_to(etas):
    x = np.frombuffer(b"".join(le(32, e % ORDER) for e in etas), np.uint8).reshape(-1, 32)
    return functools.reduce(K0.mul, [row[x[:, i]] for i, row in enumerate(windows())])
def eq(u):  # eq(u, n) for all n, with u_i for bit i - 1
    out = K0.node(1)
    for x in u: out = np.concatenate([K0.mul(out, x ^ K0.node(1)), K0.mul(out, x)])
    return out
def bits_of(values, n): return np.array([v >> i & 1 for v in values for i in range(n)], np.uint8)

class Link:
    def __init__(s, P):
        s.P, K = P, P.K
        r1 = max([1] + [w.after for t in P.ties for w in t.parts] + [max(v.after, *(w.after for w, _ in v.wires)) for v in P.numbers])
        of = lambda p, R: [v for v in P.numbers if v.dealer == p and v.ring is R]
        s.dealers = {p: {R: Obj(numbers=of(p, R)) for R in SUMS if of(p, R)} for p in sorted({v.dealer for v in P.numbers})}
        each = [(p, R, d) for p in s.dealers for R, d in s.dealers[p].items()]
        for p, R, d in each:
            d.nu = P.source(R, SUMS[R].sums, ("known", p, 0), slot=0)
            low = lambda j, C=SUMS[R], d=d: bits_of([C.preimage(int(x)) for x in d.nu.val(j)], C.low)  # step 1
            d.N = P.input(P.bits, SUMS[R].sums * SUMS[R].low, p, 1, low, 0)
        s.o1 = P.open(Form(1, linear=[P.source(K, 1, slot=0)]), P.narrow, r1, link=True)
        for p, R, d in each:
            d.note = P.place("note", R, SUMS[R].sums, r1 + 2, [p], lambda j, R=R, d=d: R.of_ints(s.quotients(j, R, d)[0]))
            d.k = P.input(P.bits, SUMS[R].sums * SUMS[R].high, p, r1 + 2, lambda j, R=R, d=d: bits_of(s.quotients(j, R, d)[1], SUMS[R].high), 0)
        s.o2, s.r1 = P.open(Form(1, linear=[P.source(K, 1, slot=0)]), P.narrow, r1 + 2, link=True), r1
        for p in s.dealers: s.tree(p)
        for t in P.ties: t.weights = lambda t=t: s.weights()[id(t)]
    @functools.lru_cache(None)
    def weights(s):  # step 2
        st, out = H("coin", s.P.names[0] + le(1, 1) + K0.pack(s.o1.reply)), {}
        for R in SUMS:
            long = Long(st.read(64), "Keccak")
            long.use = "coins"
            for t in s.P.ties:
                if t.ring is R: out[id(t)] = [R.draw(long, t.n) for _ in range(SUMS[R].sums)]
        return out
    def quotients(s, j, R, d):  # step 3
        C, nu = SUMS[R], d.nu.val(j).tolist()
        Z = [sum(int(a) * w * int(b) for v in d.numbers for x, w in v.wires for a, b in zip(v.factors()[t], x.val(j))) for t in range(C.sums)]
        N = d.N.val(j).reshape(C.sums, C.low).astype(object) @ C.weights
        e = [(z - x) % R.m for z, x in zip(Z, nu)]
        return e, [(z - y - x) // R.m + 1 for z, y, x in zip(Z, e, N)]
    @functools.lru_cache(None)
    def chi(s):  # step 4
        st, out = H("coin", s.P.names[0] + le(1, 2) + K0.pack(s.o2.reply)), []
        while len(out) < 29:
            out += [x for x in [int.from_bytes(st.read(32), "little")] if x != ORDER]
        return out
    def tree(s, p):  # steps 5 to 7
        P, K, mine = s.P, s.P.K, s.dealers[p]
        chi = lambda R: s.chi()[SUMS[R].first:][:SUMS[R].sums]
        runs = [(x, v.n, lambda v=v, w=w: [w * sum(c * int(a) for c, a in zip(chi(v.ring), col)) for col in zip(*v.factors())])
                for v in P.numbers if v.dealer == p for x, w in v.wires]
        for R, d in mine.items():
            runs += [(d.N, d.N.n, lambda R=R: [-w * c for c in chi(R) for w in SUMS[R].weights]),
                     (d.k, d.k.n, lambda R=R: [-R.m * 2**i * c for c in chi(R) for i in range(SUMS[R].high)])]
        starts = np.cumsum([0] + [-(-n // 64) * 64 for _, n, _ in runs])
        depth, one = int(starts[-1] - 1).bit_length(), K.node(1)
        def spread(get, keep=lambda x: True):  # a vector of bits or points along the leaves
            out = np.zeros(2**depth, np.uint8)
            for (x, n, _), at in zip(runs, starts):
                if keep(x): out[at:at + n] = get(x)[:n]
            return out
        @functools.lru_cache(None)
        def factors():  # w^eta + 1 at each leaf, and 0 at the fill
            out = K.zero(2**depth)
            for (_, n, eta), at in zip(runs, starts): out[at:at + n] = w_to(eta()) ^ one
            return out
        def coins(listed):  # takes part i as listed, and gives its coin
            g = h = P.g[s.r1 + 3]
            for i in range(1, depth * (depth + 1) // 2 + 1):
                st = H("link", g + le(1, p) + le(2, i) + h + K.pack(listed(i)), "coins")
                h = st.read(64)
                yield K.draw(st, 1)
        def prove(j):  # the values of the list
            V, u, out = [factors() * spread(lambda x: x.val(j))[:, None] ^ one], [], []
            while len(V[0]) > 1: V.insert(0, K.mul(V[0][0::2].copy(), V[0][1::2].copy()))
            coin = coins(lambda i: np.concatenate(out[-2:]) ^ mask.val(j)[2 * i - 2:2 * i])
            for k in range(depth):
                A, B, point = V[k + 1][0::2], V[k + 1][1::2], []
                for i in range(1, k + 1):
                    (A, dA), (B, dB), E = [(X[0::2].copy(), X[0::2] ^ X[1::2]) for X in (A, B)] + [eq(u[i:])]
                    out += [K.sum(K.mul(E, K.mul(A, dB) ^ K.mul(dA, B))), K.sum(K.mul(E, K.mul(dA, dB)))]
                    point.append(next(coin))
                    A, B = A ^ K.mul(dA, point[-1]), B ^ K.mul(dB, point[-1])
                out += [A, B]
                u = [next(coin)] + point
            return np.concatenate(out)
        mask, prove = P.source(K, depth * (depth + 1), ("known", p, 0), "mask", 0), functools.lru_cache(None)(prove)
        pl = P.place("input", K, mask.n, s.r1 + 4, [p], lambda j: prove(j) ^ mask.val(j))
        wire, taken = P.plus_reply(mask, pl), functools.lru_cache(None)(lambda: list(coins(lambda i: pl.reply[2 * i - 2:2 * i])))
        @functools.lru_cache(None)
        def walk(j):  # the points of all A, B and c of the first line, the last c, and the last u
            y = sum(c * (int(e) - R.m) for R, d in mine.items() for c, e in zip(chi(R), d.note.reply))
            c, u, rows, parts = w_to([y]), [], [], iter(zip(wire.pts(j).reshape(-1, 2, 1, 4), taken()))
            for k in range(depth):
                point = []
                for i in range(k):
                    (t1, t2), x = next(parts)
                    c = c ^ K.mul(u[i] ^ x, t1) ^ K.mul(u[i] ^ K.mul(x, x), t2)
                    point.append(x)
                (A, B), x = next(parts)
                rows.append((A, B, c))
                c, u = A ^ K.mul(x, A ^ B), [x] + point
            return [np.concatenate(x) for x in zip(*rows)], c, u
        A, B, C = (Wire(K, depth, 0, pl.round, lambda j, i=i: walk(j)[0][i]) for i in range(3))
        P.line(Form(depth, [(A, B)]), lambda j: {0: C.pts(j)}, pl.round)
        last = functools.lru_cache(None)(lambda: K.mul(eq(walk(p)[2]), factors()))
        P.line(Form(1, linear=[Wire(K, 1, 0, pl.round, lambda j: walk(j)[1] ^ one)]), lambda j: {
            t: P.bits.sums(spread(lambda x: x.pts(j), lambda x: x.slot == t)[None], last()) for t in {x.slot for x, _, _ in runs}}, pl.round)
    def gap(s, R):  # step 8: the points of the gap, slot by slot
        ties, T = [t for t in s.P.ties if t.ring is R], SUMS[R].sums
        def at(j):
            parts = [{0: R.add(d[R].nu.pts(j), d[R].note.reply)} for d in s.dealers.values() if R in d]
            for t in ties:
                W, at = np.stack(t.weights(), 1), np.cumsum([0] + [w.n for w in t.parts])
                parts += [{w.slot: R.neg(R.sums(w.pts(j)[None], W[a:a + w.n])[0])} for w, a in zip(t.parts, at)]
            return {slot: fill(R, x, R.check.g)[None] for slot, x in merge(R, *parts).items()}
        return at if ties else None

# ---------- Algorithm 4 (check) ----------
def blocks(R, ns, nw):  # the block counts of section 5, each with a flag for a level that cuts the two parts apart
    b = nw + 1 if ns == 0 and nw < 8 else 8
    out, s, t = [(b, True)], -(-ns // b), -(-(nw + 1) // b)
    if R.name == "K" and s >= 64:
        out, s, t = out + [(8, True)], -(-s // 8), -(-t // 8)
        COUNT["split second level"] += 1
    n = s * R.g + t
    while n > 1: out.append((min(8, n), False)); n = -(-n // min(8, n))
    return out
def least(r, n): return next(b for b in range(2, n + 3) if b**r >= n)
class Ring:  # the check in one ring
    def __init__(s, P, R, lines, gap):
        s.P, s.R, s.lines, s.gap = P, R, lines, gap
        s.whole = lambda l: l.ring.whole or l.ring is ZF  # rows with a weight each
        by = {t: [l for l in lines if l.slot == t] for t in sorted({0} | {l.slot for l in lines})}
        ns = max(sum(len(l.products) * -(-l.n // R.g) for l in ls if not s.whole(l)) for ls in by.values())
        count = lambda l: len(l.products) * l.n * s.whole(l) + (l.star[1].n if l.star else 0) + (l.dot.nb * l.dot.no if l.dot else 0)
        nw = max(sum(map(count, ls)) for ls in by.values())
        s.ns, s.nw, s.levels = ns, nw, blocks(R, ns, nw) if P.folds and ns + nw else []
        s.slots = list(by) if s.levels else []  # the slots with a claim of their own
        order(len(s.slots) < 2 or R.name in "KFW", "this ring does not fold on slots")
        s.after = max([0] + [l.after for l in lines])
    def calls(s, first, round_of_open, panel, narrow):  # the first level runs in round "first"
        P, R, apart = s.P, s.R, len(s.slots) > 1
        for i, (b, split) in enumerate(s.levels):
            mask = P.source(R, 2 * b - 2, use="mask", slot=0)
            pl = P.place("keep", R, 2 * b - 2, first + i, panel, lambda j, i=i, mask=mask: merge(R, s.G(j, i), {0: R.neg(mask.pts(j))}), check=True)
            P.at_level.setdefault(first + i, []).append(lambda st, i=i, kept=P.plus_reply(mask, pl): s.fold(st, i, kept))
        order(first - 1 >= P.sent, "weights from an earlier round")
        P.at_weights.setdefault(first - 1, []).append(s.weigh)
        s.x0, s.opened = {}, {}
        for t in s.slots:
            s.x0[t] = P.source(R, 1, use="mask", slot=t, apart=("x0", R.name) if apart else None)
            s.opened[t] = P.place("open", R, 1, round_of_open, narrow, lambda j, t=t: {t: s.state[j][t].X}, check=True)
        rest = lambda j, t, c: R.sub(R.mul(s.opened[t].reply, c.Y), c.Z) if s.levels else R.sub(R.sum(R.mul(c.X, c.Y)), c.Z)
        s.tested = [lambda j, t=t: {t: R.sub(s.state[j][t].X, s.opened[t].reply)} for t in s.slots]
        s.tested += [lambda j: {t: rest(j, t, c) for t, c in s.state[j].items()}] * bool(s.lines) + [s.gap] * bool(s.gap)
        n, rows, every = len(s.tested), P.keys.N if P.run else len(P.targets), range(P.keys.slots)
        if apart:
            own = [P.source(R, rows, use="blind", slot=0, apart=(R.name, i), slots=every) for i in range(n)]
            s.blind = lambda v, i, t, j: own[i][t].pts(j)[v:v + 1]
        else:
            all = P.source(R, n * rows, use="blind", slot=0, slots=every, apart=id(s) if P.run else None)
            s.blind = lambda v, i, t, j: all[t].pts(j)[n * v + i:][:1]
    def weigh(s, st):  # steps 1 and 2
        R, W = s.R, {}
        for t in s.slots or [None]:
            for l in sorted((l for l in s.lines if t in (None, l.slot)), key=s.whole):
                d = l.dot
                if d and d.nc < d.nr <= R.g:
                    d = Dot(d.R, d.L, (d.no, d.nc, d.nr, d.nb))
                    COUNT["swapped dot"] += 1
                w = R.draw(st, l.n if s.whole(l) else d.nr * d.no if d else -(-l.n // R.g))
                if isinstance(l.ring, Power): w = R.times([2**(R.n - l.ring.bits)], w)
                lanes = w if s.whole(l) else R.mul(np.repeat(w, R.g, 0), np.tile(R.basis, (len(w), 1)))
                if d:
                    lanes = lanes.reshape(d.nr, d.no, R.g, -1)[:, :, :d.nc].transpose((0, 2, 1, 3) if d is l.dot else (2, 0, 1, 3)).reshape(d.n, -1)
                W[id(l)] = w, lanes, d
        s.state = {j: s.claims(j, W) for j in s.P.prep}
    def claims(s, j, W):
        R, small, whole, Z = s.R, {}, {}, [{0: s.R.zero(1)}]
        for l in sorted(s.lines, key=lambda l: not s.whole(l)):
            (w, lanes, d), S = W[id(l)], l.ring
            sums = (lambda x, y: R.sum(R.mul(x[0], y))) if S.whole else S.sums
            Z.append({t: R.neg(sums(x[None], np.ascontiguousarray(lanes[:l.n]))) for t, x in l.lin(j).items()})
            for a, b in l.products:
                X, Y = (fill(R, S.emb(x.pts(j)[:l.n]), len(lanes)) for x in (a, b))
                (whole if s.whole(l) else small).setdefault(l.slot, []).append((R.mul(lanes, X), Y))
            if l.star:
                x, y = (x.pts(j) for x in l.star)
                left = [S.sums(rows, np.ascontiguousarray(lanes[256 * k:][:rows.shape[1]])) for k, rows in enumerate(star_rows(S, x, l.n, len(y)))]
                whole.setdefault(l.slot, []).append((total(R, left), S.emb(y)))
            if d:
                A, B, w = d.side(d.L, d.nr, j), d.side(d.R, d.nc, j), w.reshape(d.nr, d.no, -1)
                left = np.stack([S.sums(np.ascontiguousarray(A[:, :, o].T), np.ascontiguousarray(w[:, o])) for o in range(d.no)], 1)
                whole.setdefault(l.slot, []).append((left.reshape(d.nb * d.no, -1), S.sums(B.reshape(d.nc, -1).T.copy(), R.basis[:d.nc].copy())))
        for t in s.slots: whole.setdefault(t, []).append((s.x0[t].pts(j), R.zero(1)))
        out, Z = {}, merge(R, *Z)
        for t in sorted(set(Z) | set(s.slots)):
            X, Y = ([np.concatenate([R.zero(0)] + [x[k] for x in part.get(t, [])]) for part in (small, whole)] for k in (0, 1))
            out[t] = Obj(X=np.concatenate(X), Y=np.concatenate(Y), Z=Z.get(t, R.zero(1)), edge=len(X[0]))
        return out
    def cut(s, c, i):  # step 3: the blocks of X and Y at level i
        (b, split), R = s.levels[i], s.R
        sizes = [(-(-c.edge // (R.g * b)) * R.g, 0, c.edge), (-(-(len(c.X) - c.edge) // b), c.edge, None)] if split else [(-(-len(c.X) // b), 0, None)]
        return [np.concatenate([fill(R, x[lo:hi], b * n).reshape(b, n, R.width) for n, lo, hi in sizes], 1) for x in (c.X, c.Y)], sizes[0][0]
    def at(s, weights, blocks): return total(s.R, [s.R.mul(x, w) for x, w in zip(blocks, weights) if x.any()] or [blocks[0]])
    def G(s, j, i):  # the points of G(n_1), ..., G(n_(2b-2)), slot by slot
        R, b, out = s.R, s.levels[i][0], {}
        for t, c in s.state[j].items():
            (X, Y), _ = s.cut(c, i)
            value = lambda B, m: B[m] if m < b else s.at(R.at_node(b, m), B)
            out[t] = np.concatenate([R.sum(R.mul(value(X, m), value(Y, m))) for m in range(1, 2 * b - 1)])
        return out
    def fold(s, st, i, kept):  # step 4
        R, b = s.R, s.levels[i][0]
        z = R.draw(st, 1)
        need(not R.is_node(z), "Test", "the coin is a node")
        short, long = R.lagrange(b, z), R.lagrange(2 * b - 1, z)
        for j in s.P.prep:
            for t, c in s.state[j].items():
                (X, Y), c.edge = s.cut(c, i)
                G = kept.pts(j) if t == 0 else R.zero(2 * b - 2)
                c.X, c.Y, c.Z = s.at(short, X), s.at(short, Y), s.at(long, [R.sub(c.Z, R.sum(G[:b - 1])), *G[:, None]])
    def term(s, v, j):  # L_j times the sum of the blinds times the tested wires
        R, P = s.R, s.P
        rank = v if P.run else P.targets.index(v)
        return total(R, [R.scale(L(R.field, P.prep, t, j), R.mul(s.blind(rank, i, t, j), x)) for i, f in enumerate(s.tested) for t, x in f(j).items()])

def rings_of(P, lines, link=None):
    gaps = {R.check: link.gap(R) for R in SUMS} if link else {}
    rings = {l.ring.check for l in lines} | {R for R, gap in gaps.items() if gap}
    return [Ring(P, R, [l for l in lines if l.ring.check is R], gaps.get(R)) for R in sorted(rings, key=lambda R: R.order)]
def check_of_batch(P):
    order({t.ring for t in P.ties} == {v.ring for v in P.numbers}, "ties without numbers, or numbers without ties")
    order(all(l.ring.bits <= P.W.n <= 41 for l in P.lines if isinstance(l.ring, Power)), "the bits of the check ring")
    rings = rings_of(P, P.lines, Link(P) if P.ties else None)
    order(rings, "no wire is tested")
    r0 = max([1] + [pl.round for pl in P.places if pl.kind != "loose"] + [c.after for c in rings])
    most = max(len(c.levels) for c in rings)
    for c in rings:
        if c.R.name == "W" and c.levels:
            n, c.levels = -(-c.ns // c.levels[0][0]) * 256 - (-(c.nw + 1) // c.levels[0][0]), c.levels[:1]
            while n > 1:
                c.levels.append((least(most - len(c.levels), n), False))
                n = -(-n // c.levels[-1][0])
    for c in rings: c.calls(r0 + 1, r0 + max(len(c.levels) for c in rings) + 1, P.wide, P.narrow)
    P.checks.append(Obj(rings=rings))
    P.last = max([r0] + [pl.round for pl in P.places])
def check_of_run(P, after):
    lines = [l for l in P.lines if l.attempt == P.attempt and not l.covered]
    order(P.run and lines, "a check with no line, or in a batch")
    for l in lines: l.covered = True
    rings = rings_of(P, lines)
    for c in rings:
        c.after = max(c.after, after)
        if c.levels and not c.ns: c.levels = [None] * next(l for l in range(1, 9) if 8**l > c.nw)
    r_o = max([0] + [c.after + len(c.levels) + 1 for c in rings if c.levels])
    verdict = max([r_o] + [c.after for c in rings]) + 1
    order(all(c.round != verdict for c in P.checks), "two checks share a round")
    for c in rings:
        if c.levels and not c.ns:
            l = min(r_o - 1 - c.after, math.ceil(math.log2(c.nw + 1)))
            b = [least(l, c.nw + 1)] * l
            for i in range(l):
                if b[i] > 2 and math.prod(b) // b[i] * (b[i] - 1) > c.nw: b[i] -= 1
            c.levels = [(x, False) for x in b]
        c.calls(r_o - len(c.levels) if c.levels else verdict, r_o, P.prep, P.prep)
    P.checks.append(Obj(rings=rings, round=verdict))
