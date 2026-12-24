"""The argument of the toy of the batch proof: commitments, steps 1 to 8 for prover and verifier, the simulator, and coins that fit a view to a second witness."""
import numpy as np

from _pooled_batch_channel import HALF, Channel, Lin, foresee, fractions, levels, opening, places, sweep, vanish
from _pooled_batch_field import E, arr, dot, encode, eq, eq_table, fdot, fold, horner, lift, matmul, mul, p, points, powers, root, scale, solve, vandermonde
from _pooled_batch_relation import *

PADS = ("sigma binds", "e binds", "product of w", "w at the positions", "w after positions", "roots condition", "X tied", "Y tied", "weights bind")
ROOTS = np.array([[pow(root(4), (2 * k + 1) * j, p) for j in range(N)] for k in range(N)], np.int64)


def name(net, where, pool, party): return (pool if net.has("pool in " + where) else b"", bytes([party]) if net.has("party in " + where) else b"")
def context(net, pool, party, i): return net.o("context", *name(net, "context", pool, party), bytes([i]))
def outside(net, ctx, top): return net.o.stream("outside", ctx, top if net.has("point outside reads the root") else b"").e()
def looks(net): return [x for x in LOOKS if net.has("lookup " + x)]


class Commit:
    """Long columns under a tree. A word may be given apart from the columns."""

    def __init__(c, net, ctx, long, extra=(), word=None, value=None, tree=None):
        c.long, c.extra = long, extra
        c.word = encode(LEN, RATE, short(long) + [v[:, k] for v in extra for k in range(4)]) if word is None else word
        c.tree = tree or Tree(net.o, ctx, [pack(r) for r in c.word])
        c.value = joined(long, outside(net, ctx, c.tree.root)) if value is None else value
        c.listed = net.o("listed", ctx, c.tree.root, pack(c.value.v), size=48)


def blind(long, d, count=RANDOM):
    for c in short(long):
        c[USED:] = 0
        c[len(c) - count:] = d.fs(count)


def masks(s, d, keep=lambda rule: True, false=None):
    """M, the pads and M'. false puts an error on one product."""
    m, pads, other = d.fs(1 << LEN, 4) * keep("M"), d.es(s.pads), d.fs(s.pads, 4) * keep("M'")
    top = s.messages + 4 * s.products
    pads[top + 1:] = pads[top + 1:] if keep("free values") else [E(0)] * POSITIONS
    for i, at in enumerate(range(s.messages, top, 4)):
        pads[at + 3] = pads[at + 3] * keep("a_i")
        pads[at + 2] = pads[at] * pads[at + 1] + (false[1] if false and false[0] == i else 0)
    pads[top] = sum((pads[at + 3] * pads[at + 1] for at in range(s.messages, top, 4)), E(0))
    return [m, arr(pads), other]


class Statement:
    def __init__(st, s, pool, party, view, shifts, weights, sums, listed): st.s, st.pool, st.party, st.view, st.shifts, st.weights, st.sums, st.listed = s, pool, party, view, shifts, weights, list(sums), listed

    def start(st, net):
        numbers = pack([st.s.nonces, st.s.mean, st.s.positions] + (st.sums if net.has("sums in statement") else []))
        return net.o("statement", *name(net, "statement", st.pool, st.party), st.view if net.has("view in statement") else b"", numbers, bytes(st.s.kinds))


def nine(d, c, times):
    """Numerator and denominator of the first eight fractions c_i / d_i, by the products of step 5."""
    a = [d[2 * i] * c[2 * i + 1] + d[2 * i + 1] * c[2 * i] for i in range(4)]
    b = [times(d[2 * i], d[2 * i + 1]) for i in range(4)]
    for i, j in ((0, 1), (2, 3), (0, 2)):
        a[i] = times(a[i], b[j]) + times(a[j], b[i])
        b[i] = times(b[i], b[j])
    return a[0], b[0]


def roots(ch, s, own):
    """Step 3."""
    has, d = ch.net.has, ch.stream()
    r, at, eta, theta = d.es(M - 3), d.es(3), d.e() * has("R5"), d.e() * has("R6")
    blocks, t = np.zeros((ROWS, 4), np.int64), None
    for n, x in enumerate(eq_table(r)[:s.nonces] * has("R4")):
        blocks[s.block(n)] = x
    if own:
        side, two = own[0].long[1], own[1].long
        half = lambda part: [x - OFF[part] for x in s.part(side, part)]
        kappa, sums = half(0), lambda v: scale(blocks, v % p).reshape(-1, N, 4).sum(0) % p
        kappa[0] += OFF[0] + s.least
        v = (two[U] - 2 ** (LATENT - 1) << STEP) + (two[R2] << LIMB) + two[R1] - (s.high << LIMB - 1)
        t = [lift(whole(kappa)), sums((1 - 2 * two[B]) * two[A]), sums(v), lift(whole(half(1))), lift(whole([s.mean] + half(2)))]
        t = [matmul(ROOTS, x) for x in t] + [eq_table(at)]
    values = [ch.padded(own and E(s.part(side, 3)[0]))]
    claim, end = (values[0] * -1 + (s.mean**2 + s.spread)) * (theta * N), [None] * 3
    f = lambda u: mul(u[5], mul(u[0], u[1] + mul(u[0], eta)) - u[2] - mul(u[3] + mul(u[4], 2**SC), eta)) + mul(mul(u[4], u[4]), theta)
    for i in reversed(range(3)):
        end[i], claim = ch.round("root rounds bind", claim * HALF, HALF, 3, own and sweep(t, f, 3))
        t = t and [fold(x, end[i]) for x in t]
    v, gap, e = t and [E(x[0]) for x in t[:5]], ch.site and ch.value(claim) - E(f(t)[0]), eq(at, end)
    if ch.site == "weights bind":
        w = ch.guess().es(15)
        v[3], v[2] = v[3] + gap * w[8] / (e * (w[9] - eta * w[8])), v[2] - gap * w[9] / (e * (w[9] - eta * w[8]))
    elif ch.site and ch.site not in PADS:
        v[2] = v[2] - gap / e
    values += [ch.padded(v and v[i]) for i in range(5)]
    inner = ch.product(values[1], values[2].plus(eta, values[1])) - values[3] - values[4] * eta - values[5] * (eta * 2**SC)
    lie = gap / (theta * v[4]) if ch.site in ("X tied", "Y tied") else 0
    square = ch.product(values[5], values[5], *((lie, 0) if ch.site == "X tied" else (0, lie)))
    ch.zero("roots condition", claim - inner * e - square * theta)
    ch.seen.update(r=r, s=at, values=values, spots=matmul(ROOTS.T, eq_table(end)), place=len(ch.conditions) - 1)
    return blocks, ch.seen["spots"], values


def weighted(net, st, blocks, spots, values, d):
    """The tables of weights on u', r1, r2, s and g, and the claimed total."""
    s, eta, theta = st.s, d.es(6 + LINKS), d.e() * net.has("R7")
    eta[6:] = [x * net.has("R8") for x in eta[6:]]
    w, known, caps, spot = np.zeros((5, ROWS, 4), np.int64), E(0), [theta ** (k + 1) for k in range(4)], [E(x) for x in spots]
    single = lambda i: sum((eta[6 + k] * int(st.weights[2][k][i]) for k in range(LINKS)), E(0))

    def put(weights, at, by):
        for k, x in enumerate(weights):
            w[3, PLACE[at + k]] = (E(w[3, PLACE[at + k]]) + by * x).v

    put(s.ranges[3], s.at(3, 0), eta[0])
    known -= spot[0] * (eta[1] * s.least + eta[5] * s.mean)
    for i in range(4):
        both = spot[i] - spot[N - i] if i else spot[0]
        put(s.ranges[0], s.at(0, i), eta[1] * both)
        put(s.ranges[1], s.at(1, i), eta[4] * both)
        put(s.ranges[4], s.at(4, i), -caps[i])
        put(s.ranges[5], s.at(5, i), eta[6 + i])
        known += eta[4] * both * OFF[1] - caps[i] * ((s.mean << COS) - s.floor)
        known += eta[6 + i] * (st.sums[i] + int(st.weights[0][i].sum() % p) * int(st.weights[1][i].sum() % p) * 2 ** (LATENT - 1))
        if i:
            joint = eta[5] * both + single(s.nonces + i - 1) + sum((caps[k] * COSINES[(2 * k + 1) * i % (2 * N)] for k in range(4)), E(0))
            put(s.ranges[2], s.at(2, i - 1), joint)
            known += eta[1] * both * OFF[0] + joint * OFF[2]
    for i, k in enumerate(s.kinds):
        put(s.ranges[6 + k], s.lows[i], single(s.nonces + 3 + i))
    ringed = mul(blocks, np.tile(spots, (ROWS // N, 1)))
    v = mul(ringed, eta[3])
    known += E(v.sum(0)) * (2 ** (STEP + LATENT - 1) + (s.high << LIMB - 1))
    w[0], w[1], w[2], w[4] = mul(v, 2**STEP), v, mul(v, 2**LIMB), mul(ringed, eta[2])
    for n in range(s.nonces):
        x, y, k = s.block(n), s.dither(n), single(n)
        w[0, x] = (w[0, x] + sum(scale(np.tile((eta[6 + j] * int(st.weights[0][j][n])).v, (N, 1)), st.weights[1][j]) for j in range(LINKS))) % p
        w[0, y], w[1, y], w[4, y] = (k * 2**STEP).v, (k * 2**LIMB).v, (k * DSTEP).v
        put([1], s.starts[6] + n, k)
        known += k * DOFF
    claim = Lin(known)
    for f in range(6):
        claim = claim.plus(eta[f], values[f])
    return w, claim, eta


def run(ch, st, own=None, sim=None, false=None, want=None, budget=0):
    """Steps 1 to 8. own holds both commitments, and sim the two trees of a simulator."""
    net, s, has, seen = ch.net, st.s, ch.net.has, ch.seen
    ctx, tops, vs, zs = [context(net, st.pool, st.party, i) for i in (1, 2)], [], [], []
    for i, c in enumerate(own or sim or (None, None)):
        tops.append(ch.raw(48, c and c.tree.root))
        vs.append(ch.clear(c and c.value))
        ch.test("listed %d" % (i + 1), net.o("listed", ctx[i], tops[i], pack(vs[i].v), size=48) == st.listed[i])
        zs.append(outside(net, ctx[i], tops[i]))
    alpha, beta = ch.stream("roots bind").es(2)
    b, on = [E(1), beta, beta**2, beta**3 * has("tags")], [int(x in looks(net)) for x in LOOKS]
    den = lambda t: (alpha.v - sum(scale(np.tile(b[k].v, (len(t), 1)), t[:, k]) for k in range(4))) % p
    table, live, top, t = den(s.table), lift(LIVE[:ROWS]), 1 << TB, None

    class V:
        def __init__(a, x): a.x = x % p
        def __add__(a, c): return V(a.x + c.x)
        def __mul__(a, k): return V(a.x * k)

    def leaf(d):
        a, c = nine([V(x) for x in d], on, lambda x, y: V(mul(x.x, y.x)))
        return (mul(a.x, d[8]) + c.x * on[8]) % p, mul(c.x, d[8])

    if own:
        one, two = own[0].long, own[1].long
        t = [den(x) for x in s.tuples(one, two)]
        a, c = leaf(t)
        rest = np.zeros((top - ROWS, 4), np.int64)
        fractions_in = (np.concatenate([lift(-two[DATA:].reshape(-1) * LIVE), mul(a, live), rest]), np.concatenate([table, c, rest + E(1).v]))
    rho, x, y = fractions(ch, own and fractions_in)
    blocks, spots, values = roots(ch, s, own)
    d = ch.stream("weights bind")
    eta = d.es(5)
    w, claim, more = weighted(net, st, blocks, spots, values, d)
    eta[1:] = [k * has(r) for k, r in zip(eta[1:], ("R1", "R2", "v_1", "v_2"))]
    share, counts = eq(rho[M:TB], [0] * (TB - M)), eq_table(rho[M:TB], rho[TB] - 1)
    rows = rho[TB] * share, rho[TB] * share * eta[0]
    known = eta[3] * vs[0] + eta[4] * vs[1] - eta[0] * ((1 - rho[TB]) * dot(eq_table(rho[:TB]), table) + rho[TB] * (1 - share))
    claim = x.plus(eta[0], y) + claim + known
    public = [eq_table(rho[:M]), live, lift(st.shifts)] + list(w) + [powers(zs[i], ROWS, eta[3 + i]) for i in range(2)]
    far = [powers(zs[i] ** ROWS, n) for i, n in ((0, 2), (1, WIDE))]

    def f(u):
        d, (e, l, shift, wu, w1, w2, ws, wg, z1, z2), c = u[:9], u[9:19], u[19:]
        a, q = leaf(d)
        wrap = (mul(c[2 + B], 2 ** (INDEX - 1)) + c[2 + LO] + c[2 + D1] + mul(c[2 + D2], 2**LIMB) - c[0] - shift) % p
        under = mul(a, rows[0]) + mul(mul(c[2 + B], c[2 + B] - E(1).v), eta[1]) + mul(mul(wrap, wrap + E(2**INDEX).v) + E(false or 0).v, eta[2])
        under = mul(e, mul(l, under + sum(mul(c[2 + DATA + k], counts[k]) for k in range(len(counts)))) + mul(q, rows[1]))
        under += mul(wu, c[2 + U]) + mul(w1, c[2 + R1]) + mul(w2, c[2 + R2]) + mul(ws, c[1]) + mul(wg, mul(E(1).v - 2 * c[2 + B], c[2 + A]))
        return (under + mul(z1, sum(mul(c[k], far[0][k]) for k in range(2))) + mul(z2, sum(mul(c[2 + k], far[1][k]) for k in range(WIDE)))) % p

    t = own and t + public + [lift(c) for c in list(one) + list(two)]
    if ch.site == "sums in statement":
        delta = solve(arr(more[6:]).T, (E(f(t).sum(0)) - ch.value(claim)).v)[0][:, 0]
        st.sums[:] = [(a + int(c)) % p for a, c in zip(st.sums, delta)]
        claim = claim + sum((k * int(c) for k, c in zip(more[6:], delta)), E(0))
    end = [None] * M
    for i in reversed(range(M)):
        end[i], claim = ch.round("row rounds bind", claim * HALF, HALF, 10, own and sweep(t, f, 10))
        t = t and [fold(c, end[i]) for c in t]
    near, width = eq_table(end[:LEN]), 2 + WIDE
    e, l, shift, wu, w1, w2, ws, wg, z1, z2 = (dot(c, eq_table(end)) for c in public)
    v = own and [E(c[0]) for c in t[19:]] + [dot(own[1].extra[0], near)]
    if ch.site and ch.site != "last condition":
        delta = (ch.value(claim) - E(f(t)[0])) / (e * l * E(counts[0]) + z2 * E(far[1][DATA]))
        v[2 + DATA] = v[2 + DATA] + delta
        v[width] = v[width] - (delta * ch.guess().es(width)[2 + DATA] if ch.site == "gamma binds" else 0)
    y = [ch.padded(v and v[c]) for c in range(width + 1)]
    c = y[2:]
    index = c[LO] + c[D1] + c[D2] * 2**LIMB
    d = [(c[A] + c[LO] * b[1] + (index + c[D3] + c[D4] * 2**LIMB) * b[2])] + c[D1:DATA] + [y[1]]
    d = [k * -1 + (alpha - b[3] * tag) for k, tag in zip(d, TAGS)]
    a, q = nine(d, on, ch.product)
    out = ch.product(d[8], a * (rows[0] * l) + q * rows[1]) + q * (rows[0] * l * on[8])
    wrap = index + c[B] * 2 ** (INDEX - 1) - y[0] - shift
    out = out + ch.product(c[B], c[B] - 1) * (l * eta[1]) + ch.product(wrap, wrap + 2**INDEX) * (l * eta[2])
    claim = claim - out * e - ch.product(c[B] * -2 + 1, c[A]) * wg - c[U] * wu - c[R1] * w1 - c[R2] * w2 - y[1] * ws
    for k in range(width):
        claim = claim - y[k] * ((z1 * E(far[0][k]) if k < 2 else z2 * E(far[1][k - 2])) + (e * l * E(counts[k - 2 - DATA]) if k >= 2 + DATA else 0))
    ch.zero("last condition", claim)
    gamma, whole_sum = ch.stream("gamma binds").es(width), y[width]
    for k in range(width):
        whole_sum = whole_sum.plus(gamma[k], y[k])
    factors = np.concatenate([eq_table(end[LEN:], k) for k in gamma])
    h = ch.draws.fs(1 << LEN, 4) if sim else own and (own[1].extra[0] + matmul(np.stack(short(one) + short(two), 1), factors)) % p
    value = ch.clear(dot(h, near) if sim or ch.site == "value of h" else ch.value(whole_sum))
    ch.zero("value of h", whole_sum - value)
    joint, target = ch.close()
    ahead = lambda: points(LEN, RATE)[foresee(ch, "first positions bind", 2, LEN + RATE, s.positions, WORK)]
    gap = own and dot(joint, arr(ch.pads)) - target
    nu = ch.clear(dot(joint, own[1].extra[2]) + (gap * ch.guess().e() if ch.site == "e binds" else 0) if own and ch.given is None else None)
    e, masked = ch.challenge("e binds"), None
    if own and ch.given is None:
        masked = (mul(arr(ch.pads), e) + own[1].extra[2]) % p
    if sim:
        masked, gap = ch.draws.fs(s.pads, 4), None
    if sim or ch.site in ("w at the positions", "w after positions"):
        z = vanish(ahead() if ch.site == "w after positions" else [], s.pads) if not sim else np.eye(s.pads, dtype=np.int64)[s.pads - POSITIONS - 1]
        masked = (masked + z[:, None] * ((e * target + nu - dot(joint, masked)) / fdot(joint, z)).v % p) % p
    masked = ch.vector(s.pads, masked)
    ch.test("product of w", dot(joint, masked) == e * target + nu)
    seen.update(h=h, e=e, w=masked, factors=factors, zs=zs, vs=vs, gap=dot(joint, masked) - e * target - nu, end=end)
    if own and ch.given is not None:
        return

    def open_both(sent):
        at = places(ch, "first positions bind", own or sim, LEN + RATE, s.positions, WORK, want, budget)
        xs, split, trees, given = points(LEN, RATE)[at], 2 * PARTS, own or sim or (None, None), [None, None]
        if sim or ch.site == "first paths":
            got = [ch.draws.fs(len(at), split), ch.draws.fs(len(at), len(factors) - split + 12)] if sim else [c.word[at].copy() for c in own]
            got[1][:, -12:-8] = (horner(sent, xs) - matmul(np.concatenate([got[0], got[1][:, :-12]], 1), factors)) % p
            got[1][:, -4:] = (horner(masked, xs) - mul(got[1][:, -8:-4], e)) % p
            given = [{x: pack(r) for x, r in zip(at, g)} for g in got]
            for i in range(2 if sim and sim[0].sets else 0):
                for x in at:
                    net.o.program(sim[i].tree.levels[0][x], "leaf", ctx[i], given[i][x])
        got = [opening(ch, ctx[i], tops[i], LEN + RATE, at, n, trees[i] and trees[i].tree, given[i]) for i, n in enumerate((split, len(factors) - split + 12))]
        ch.test("w at the positions", (horner(masked, xs) == (mul(got[1][:, -8:-4], e) + got[1][:, -4:]) % p).all())
        seen.update(at=at, xs=xs, got=got)
        return xs, (matmul(np.concatenate([got[0], got[1][:, :-12]], 1), factors) + got[1][:, -12:-8]) % p

    levels(ch, h, [(1 - x, x) for x in end[:LEN]], value, open_both, ahead)


def prove(net, st, own, site=None, **more):
    ch = Channel(net, st.start(net), st.s, [E(x) for x in own[1].extra[1]], site=site)
    ch.low = int(own[0].long[0][0]) % 16
    run(ch, st, own, **more)
    return bytes(ch.bytes), ch


def verify(net, st, proof):
    ch = Channel(net, st.start(net), st.s, given=proof)
    ch.test("length cap", len(proof) <= 1 << 16)
    run(ch, st)
    ch.test("no byte short or left", len(ch.bytes) == len(proof))
    return ch


class Blank:
    """A tree of the simulator: uniform digests of leaves, and a uniform value."""

    sets = True

    def __init__(c, net, ctx, d):
        c.tree, c.value = Tree(net.o, ctx, None, [d.bytes(48) for _ in range(1 << LEN + RATE)]), d.e()
        c.listed = net.o("listed", ctx, c.tree.root, pack(c.value.v), size=48)


def simulate(net, st, sim, d):
    ch = Channel(net, st.start(net), st.s, draws=d)
    run(ch, st, sim=sim)
    return bytes(ch.bytes)


def refit(net, st, own, proof, h, one, two, count=RANDOM, keep=lambda rule: True):
    """Coins under which the columns one and two give this proof, byte for byte, while leaves that do not open keep their digests. It is given h in full. It gives the proof under these coins, or None."""
    s, seen = st.s, verify(net, st, proof).seen
    xs, d, new = seen["xs"], 1 << LEN, []
    power = vandermonde(xs, d)
    for i, long in enumerate((one.copy(), two.copy())):
        long.reshape(-1, d)[:, USED:] = 0
        flat, zp, kernels = long.reshape(-1, d), powers(seen["zs"][i], long.size).reshape(-1, d, 4), []
        for c, col in enumerate(flat):
            got = solve(power[:, d - count:], seen["got"][i][:, c] - matmul(power, col[:, None])[:, 0])
            if got is None:
                return None
            col[d - count:] = got[0][:, 0]
            kernels.append(got[1])
        got = solve(np.concatenate([matmul(zp[c, d - count:].T, k) for c, k in enumerate(kernels)], 1), (seen["vs"][i] - joined(long, seen["zs"][i])).v)
        if got is None:
            return None
        for col, k, x in zip(flat, kernels, got[0][:, 0].reshape(len(flat), -1)):
            col[d - count:] = (col[d - count:] + matmul(k, x[:, None])[:, 0]) % p
        new.append(long)
    m = (h - matmul(np.stack(short(new[0]) + short(new[1]), 1), seen["factors"])) % p * keep("M")
    fit = lambda extra: [Commit(net, context(net, st.pool, st.party, i + 1), new[i], extra if i else (), tree=own[i].tree) for i in range(2)]
    ch = Channel(net, st.start(net), s, [E(0)] * s.pads, given=proof)
    run(ch, st, fit([m]))
    pads, free = arr(ch.pads), s.pads - POSITIONS
    if keep("free values"):
        pads[free:] = solve(vandermonde(xs, s.pads)[:, free:], seen["got"][1][:, -8:-4] - horner(pads, xs))[0]
    if not keep("a_i"):
        pads[s.messages + 3:free:4] = 0
    other = fit([m, pads, (seen["w"] - mul(pads, seen["e"])) % p * keep("M'")])
    for c in other:
        c.tree = type("Set", (), dict(root=c.tree.root, path=c.tree.path, leaves=[pack(r) for r in c.word]))
    return prove(net, st, other)[0]
