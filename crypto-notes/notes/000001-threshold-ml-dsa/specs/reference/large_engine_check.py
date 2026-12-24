"""The check rings and a holder's side of the check (sections 5 and 8 of specs/large-engine.md).
An element of Lambda is an array of l values, and one of Lambda (x) P is an array of w such elements."""
from large_engine_plan import *

def gf_inverse(a, m=1 << 256 | 0x425):  # in K, on numbers
    u, v = 1, 0
    while a != 1:
        if (d := a.bit_length() - m.bit_length()) < 0: a, m, u, v, d = m, a, v, u, -d
        a ^= m << d; u ^= v << d
    return u

class Lambda:
    def __init__(L, r):
        L.r, L.n = r, degree(r); L.one = L.node(1)
        L.powers = [L.one]
        if not r.field:
            root = L.one
            for bit in bin(5 * (2**256 - 1) // 255)[2:]: root = BITS.red(L.mul(L.mul(root, root), L.node(1 + int(bit))))
            for _ in range((r.n - 1).bit_length()):  # Newton's steps on z^8 + z^4 + z^3 + z + 1
                z = L.run(root, 9); slope = r.add(r.add(r.scale(8, z[7]), r.scale(4, z[3])), r.add(r.scale(3, z[2]), z[0]))
                root = r.sub(root, L.mul(r.red(z[[0, 1, 3, 4, 8]].sum(0)), L.invert(slope)))
            L.powers = L.run(root, 8)
        L.powers = np.array(L.powers)
        L.basis = np.array([L.mul(z, np.roll(L.one, i)) for z in L.powers for i in range(L.n // r.w)])
        L.back, L.epsilon = r.inverse(L.basis), r.mm(r.dual, L.powers)
    def node(L, i): return L.r.arr([i] + [0] * 10) if L.r.field else L.r.arr([i >> k & 1 for k in range(256)])
    def run(L, x, count): out = [L.one]; [out.append(L.mul(out[-1], x)) for _ in range(count - 1)]; return np.array(out)
    def reduce(L, full):
        r, n = L.r, L.n
        while full.shape[-1] > n:
            high = full[..., n:]; low = r.zeros(*full.shape[:-1], max(n, high.shape[-1] + (0 if r.field else 10))); low[..., :n] = full[..., :n]
            for e in (0,) if r.field else (0, 2, 5, 10): low[..., e:e + high.shape[-1]] += high * U(2) if r.field else -high
            full = r.red(low)
        return full
    def mul(L, a, b): return L.reduce(L.r.red(np.convolve(a, b)))
    def cross(L, a, b): return L.reduce(L.r.cross(a, b))  # out[i, j] is the sum over k of a[k, i] b[k, j]
    def dot(L, a, b): return L.cross(a.reshape(-1, 1, a.shape[-1]), b.reshape(-1, 1, b.shape[-1]))[0, 0]
    def times(L, a, b): return L.r.mm(L.r.zz, L.cross(a[None], b[None]).reshape(-1, L.n))  # in Lambda (x) P
    def invert(L, a):
        r = L.r
        if r.field: return L.node(pow(int(a[0]), -1, Q))  # only residues are inverted
        y = L.node(gf_inverse(sum(int(x & U(1)) << k for k, x in enumerate(a))))
        for _ in range((r.n - 1).bit_length()): y = r.sub(r.add(y, y), L.mul(a, L.mul(y, y)))
        return y
    def whole(L, y): w = L.r.w; return L.r.mm(y.reshape(w, -1, L.n // w).transpose(1, 0, 2).reshape(-1, L.n), L.basis)
    def wires(L, x): return L.r.mm(x[None], L.back).reshape(L.r.w, -1)
    def draw(L, stream, count): return L.r.planes(stream, count, L.n)
    @lru_cache(None)
    def below(L, count):
        out = [L.one] * count
        for m in range(count):
            for k in range(count): out[m] = L.mul(out[m], L.r.sub(L.node(m), L.node(k))) if k != m else out[m]
        return [L.invert(x) for x in out]
    @lru_cache(None)
    def weights(L, count, at):  # the Lagrange weights over the first nodes, at an element in bytes
        d = [L.r.sub(np.frombuffer(at, U), L.node(k)) for k in range(count)]
        left, right = [L.one], [L.one]
        for k in range(count - 1): left.append(L.mul(left[-1], d[k])); right.append(L.mul(right[-1], d[-1 - k]))
        return np.array([L.mul(L.mul(a, b), c) for a, b, c in zip(left, right[::-1], L.below(count))])
ring_of = lru_cache(None)(Lambda)
def padded(x, count, axis=1): return np.pad(x, [(0, count - x.shape[axis] if a == axis % x.ndim else 0) for a in range(x.ndim)])
def chunks(x, size, n): return padded(padded(x, up(x.shape[1], size) * size).reshape(len(x), -1, size), n, 2)

class Check:
    """One ring with rows, at the holder of rank j with the points x, after the digest g that holds the notes."""
    def __init__(s, t, c, j, x, g):
        r = s.r = c.r; L = s.L = ring_of(r); n, w = L.n, r.w
        s.t, s.c, s.j, s.x, s.coins, s.Z = t, c, j, x, [], r.zeros(n)
        stream = H("weights", g + le(r.no, 1), 0); s.alpha = L.draw(stream, t.k * w)
        linear, s.groups, s.stars = {}, [], []
        for f in c.families:
            alpha = L.draw(stream, up(f.count, f.chunk))
            for points, rows in f.linear:
                key = tuple((v, slot, *map(int, row)) for v, slot, row in rows)
                linear[key] = r.add(linear.get(key, r.zeros(w, n)), L.cross(alpha[:, None], chunks(points(x), f.chunk, n).transpose(1, 0, 2))[0])
            for a, b in f.products: s.groups += zip([f.rows] * len(alpha), alpha, *(chunks(y(x), n, n)[..., :c.width].transpose(1, 0, 2) for y in (a, b)))
            if f.star: s.stars.append((f, alpha))
        s.linear = [r.red(sum(L.times(y, s.omega([(v, slot, row) for v, slot, *row in key], k)) for key, y in linear.items())) for k in range(t.k)]
        s.size = prod(c.levels[:c.stay]) * c.R
        s.a, s.b = (padded(np.array([g[i] for g in s.groups], U).reshape(len(s.groups), w, c.width), s.size, 0).transpose(1, 0, 2) for i in (2, 3))
        s.at = [t.weight(r, j, k) for k in range(t.k)]
        s.X = s.left([y[:, :1] for y in s.at])
        stars = np.concatenate([r.zeros(w, 0)] + [np.tile(x[f.star[3].no], f.star[2].count // f.star[3].count) for f, _ in s.stars], 1)
        s.Y = Record(whole=np.stack([padded(r.one[:, None], n), r.zeros(w, n), x[c.y0.no]], 1), stars=padded(stars[..., None], n, 2), weights=L.one[None])
    def omega(s, rows, slot):  # the factor of a slot
        r = s.r; rows = [(s.L.one if v is None else s.alpha[v], row) for v, k, row in rows if k == slot]
        return r.mm(r.mm(r.dual, r.arr([row for _, row in rows]).reshape(-1, r.w).T.copy()), np.array([a for a, _ in rows], U).reshape(-1, s.L.n))
    def left(s, factors):
        """The left sides, for a factor in each slot: L_{j,s} at the levels, and L_{j,s} y_s at Blind."""
        r, L, n, done = s.r, s.L, s.L.n, {}
        def factor(rows):
            if id(rows) not in done: done[id(rows)] = r.red(sum(L.times(s.omega(rows, k), y) for k, y in enumerate(factors)))
            return done[id(rows)]
        whole = [r.red(sum(L.times(y, z) for y, z in zip(s.linear, factors))), L.times(s.x[s.c.x0.no], r.red(sum(factors))), r.zeros(r.w, n)]
        W = [L.cross(factor(rows)[None], alpha[None, None])[:, 0] for rows, alpha, _, _ in s.groups]
        return Record(whole=np.stack(whole, 1), stars=np.concatenate([r.zeros(r.w, 0, n)] + [s.star(f, alpha, factor(f.rows)) for f, alpha in s.stars], 1),
                      weights=padded(np.array(W, U).reshape(-1, r.w, n), s.size, 0).transpose(1, 0, 2))
    def star(s, f, alpha, factor):  # entry i sums the signed x^t alpha factor x_(i + t), so it is (1 + x^p) V_i plus x times entry i + 1
        r, L, (p, runs, x, _) = s.r, s.L, f.star
        W, M = L.cross(factor[None], alpha[None]), r.times(s.x[x.no]).reshape(r.w, r.w, len(alpha), -1)
        V = np.stack([r.mm(M[:, :, k].transpose(0, 2, 1).reshape(-1, r.w), W[:, k]) for k in range(len(alpha))]).reshape(len(alpha), r.w, runs, p, -1)
        shift = lambda y, e: L.reduce(np.concatenate([r.zeros(*y.shape[:-1], e), y], -1))
        out, entry = np.empty_like(V), r.zeros(*V[..., 0, :].shape)
        for i in range(p - 1, -1, -1): entry = r.add(V[..., i, :], shift(entry, 1))
        both, entry = r.add(V, shift(V, p)), r.neg(entry)
        for i in range(p - 1, -1, -1): out[..., i, :] = entry = r.add(both[..., i, :], shift(entry, 1))
        return out.transpose(1, 0, 2, 3, 4).reshape(r.w, -1, L.n)

    def blocks(s, y, b): size = up(y.shape[1], b); return padded(y, size * b).reshape(s.r.w, b, size, s.L.n)
    def laid(s, y, k): return y.reshape(s.r.w, prod(s.c.levels[:k]), s.c.levels[k], -1, y.shape[-1])  # groups by done, block and rest
    def level(s, k):  # G(i) less the mask, for the nodes from 1 on
        r, L, c, b = s.r, s.L, s.c, s.c.levels[k]
        side = lambda y: s.blocks(y, b).transpose(0, 2, 1, 3).reshape(-1, b, L.n)
        C = r.add(L.cross(side(s.X.whole), side(r.mm(r.traces, s.Y.whole))), L.cross(side(s.X.stars), side(r.mm(r.traces, s.Y.stars))))
        if k < c.stay and c.R:
            A, B, W = s.laid(s.a, k), s.laid(s.b, k), s.laid(r.mm(r.traces, s.X.weights), k)
            for m2 in range(b):
                for d, weight in enumerate(s.Y.weights):
                    both = r.mul(A, B[:, d, m2][:, None, None])
                    for m in range(b): C[m, m2] = r.add(C[m, m2], L.mul(weight, L.dot(W[:, :, m], both[:, :, m])))
        lam = np.stack([L.weights(b, L.node(i).tobytes()) for i in range(b, 2 * b - 1)], 1); D = L.cross(C, lam)
        G = np.array([C[i, i] for i in range(1, b)] + [L.dot(D[:, i], lam[:, i]) for i in range(b - 1)])
        masks = [L.whole(r.mm(y, s.x[c.masks[k].no])) for y in s.at]
        s.masks = np.array([masks[i % s.t.k][i // s.t.k] for i in range(2 * b - 2)])
        return r.sub(G, s.masks)
    def fold(s, side, k, lam, left):
        r, L, c, w = s.r, s.L, s.c, s.r.w
        fold = lambda y: L.cross(lam[:, None], s.blocks(y, len(lam)).transpose(1, 0, 2, 3).reshape(len(lam), -1, L.n)).reshape(w, -1, L.n)
        side.whole, side.stars = np.concatenate([fold(side.whole), fold(side.stars)], 1), side.stars[:, :0]
        if k >= c.stay or not c.R: return
        if left:
            W = s.laid(side.weights, k)
            side.weights = np.stack([L.cross(W[:, :, m].reshape(1, -1, L.n), y[None, None]).reshape(W[:, :, m].shape) for m, y in enumerate(lam)], 2).reshape(w, -1, L.n)
        else: side.weights = L.cross(side.weights[None], lam[None]).reshape(-1, L.n)
        if k + 1 < c.stay: return
        for at in range(c.R):
            if left:
                M = r.times(s.a[:, at::c.R]).transpose(0, 3, 1, 2).reshape(w * c.width, -1)
                y = r.mm(M, side.weights[:, at::c.R].reshape(-1, L.n)).reshape(w, c.width, L.n)
                full = r.zeros(w, c.width, L.n + c.width)
                for t in range(c.width): full[:, t, t:t + L.n] = y[:, t]
                y = L.reduce(full)
            else: y = r.mm(s.b[:, at::c.R].transpose(0, 2, 1).reshape(w * c.width, -1), side.weights).reshape(w, c.width, L.n)
            side.whole = np.concatenate([side.whole, y], 1)
    def take(s, k, sums, g):
        r, L, b = s.r, s.L, s.c.levels[k]
        coin = L.draw(H("coin", g + le(r.no, 1), 0), 1)[0]
        need(not any((coin % U(r.p) == L.node(i)).all() for i in range(16)), "Test")
        kept = r.add(s.masks, L.cross(sums[None], r.mm(s.at[0][:, :1].T.copy(), L.powers)[None])[:, 0])  # constants lie in slot 0
        s.Z = L.dot(L.weights(2 * b - 1, coin.tobytes()), np.concatenate([r.sub(s.Z, r.red(kept[:b - 1].sum(0)))[None], kept]))
        s.coins.append(lam := L.weights(b, coin.tobytes()))
        s.fold(s.X, k, lam, True); s.fold(s.Y, k, lam, False)
    def blind(s, slots):
        r, L = s.r, s.L
        X = s.left([r.mm(a, y) for a, y in zip(s.at, slots)])
        for k, lam in enumerate(s.coins): s.fold(X, k, lam, True)
        error = r.sub(X.whole[:, 0], L.cross(L.epsilon[None], s.Z[None, None])[:, 0])
        return r.sub(L.dot(error, r.mm(r.traces, s.x[s.c.beta.no])), L.whole(r.mm(s.at[0], s.x[s.c.mu.no]))[0])

def form(p, c, j, x, g):  # the points y of the test of form in one ring
    r, vs = c.r, [v for v in p.vectors if v.r == c.r and v.sliced and v is not c.by]
    if c.bytes:
        wires = np.concatenate([x[v.no] for v in vs], 1)
        bits = np.unpackbits(np.frombuffer(H("sums", g + le(r.no, 1), 32 * wires.shape[1]), np.uint8), bitorder="little")
        return r.add(x[c.by.no], r.red(r.mul(r.arr(bits).reshape(-1, 32, 8).T, wires[:, None]).sum(2)))
    L, raised = ring_of(r), r.one
    for _ in range(p.t.k - 1): raised = r.mul(raised, r.element(p.t.points(r)[j]))
    runs = []
    for v in vs:
        y = padded(x[v.no], up(v.count, L.n // r.w) * L.n // r.w)
        runs.append(np.stack([L.whole(y), L.whole(r.mul(y, raised[:, None]))][:1 + single(v.shape)], 1).reshape(-1, L.n))
    runs = np.concatenate(runs)
    return r.add(x[c.by.no], L.wires(L.dot(L.draw(H("form", g + le(r.no, 1), 0), len(runs)), runs)))
