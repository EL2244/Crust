"""The layout of a block slot by slot, and a walk of all formulas of its program (specs/moulin-block.md, section 2; specs/moulin-unaided-engine.md, section 5).

A wire holds a vector of values modulo P, for each the latest round in which a slot that it reads serves as a mask, and the latest opening that its public factors read.
A first pass finds the round of each mask, and a second pass tests each opening against these rounds. Both candidates of each attempt are walked, and void attempts are walked as live ones.
No other step branches on an opened value, so the readers that the walk finds cover each view, true or false. With values, one party that holds all shares plays the block on exact products."""
import numpy as np

N, P, PRIME, LEVELS, LINES, BLOCK = 16384, 240 * 8380417 * 2**13 + 1, 193, 97, 670400, 238
POINTS, COORDS, EACH = LEVELS * PRIME**2, 2816 * BLOCK, 764 + 1165
RUNS = [[(8, 80), (12, 2), (11, 8), (12, 1), (7, 2)], [(8, 11), (6, 5), (4, 4), (0, 1), (9, 70), (0, 2)], [(8, 60), (7, 2), (4, 3), (10, 26), (4, 2)]]
WEIGHTS = np.array([[1] * 4 + [w for w, k in run for _ in range(k)] for run in RUNS])
TH = [35171180431874, 35157988778625, 35131605498088, 35078839144703, 34973308099424, 34762259299995, 34340268004762, 33497135030854, 31817640115096,
      28512002006738, 22302893581649, 14593915081228, 2585452528077]
U, HALF = np.uint64, (P + 1) // 2


def mul(a, b):
    a, b, s, m, p = np.asarray(a, U), np.asarray(b, U), U(15), U(0x7FFF), U(P)
    return ((((a * (b >> U(30)) % p << s) + a * (b >> s & m)) % p << s) + a * (b & m)) % p


def field(x): return (np.asarray(x, np.int64) % P).astype(U)
def centred(x): return np.where(x > P // 2, x.astype(np.int64) - P, x.astype(np.int64))


def ntt(x):
    """Rows of 256 coefficients at the roots rt^(2k + 1)."""
    rt = pow(7, (P - 1) // 512, P)
    x = mul(x.reshape(-1, 256), [pow(rt, i, P) for i in range(256)])[:, [int(f"{i:08b}"[::-1], 2) for i in range(256)]]
    for h in (1, 2, 4, 8, 16, 32, 64, 128):
        x = x.reshape(-1, 128 // h, 2, h)
        t = mul(x[:, :, 1], [pow(rt, 256 // h * i, P) for i in range(h)])
        x = np.stack([(x[:, :, 0] + t) % U(P), (x[:, :, 0] + U(P) - t) % U(P)], 2)
    return x.reshape(-1, 256)


class Layout:
    """The rule of section 5.3 with one triple of copies for each group of full stacks."""

    def __init__(s, group, attempts=BLOCK, plain=LINES, sources=POINTS + 2 * LINES):
        full, a = (attempts + 2) // 12 + 1, np.arange(attempts)
        start = N * ((a + 3) // 12) + 1363 * ((a + 3) % 12)
        taken = np.zeros(N * (full + 2 + 429 * attempts // N), bool)
        s.rows = dict(key=np.arange(2946).reshape(982, 3), test=start[:, None] + np.arange(1067), cell=start[:, None] + 1067 + np.arange(40), digit=(start[:, None] + 1107 + np.arange(256)).reshape(-1, 1))
        for name, count in (("key", 0), ("test", 0), ("cell", 0), ("digit", 0), ("product", 982), ("cover", 429 * attempts)):
            if count:
                s.rows[name] = np.flatnonzero(~taken)[:count].reshape((1, -1) if name == "product" else (-1, 1))
            taken[s.rows[name]] = True
        wd = np.array([3] * full + [1] * max(0, s.rows["cover"].max() // N + 1 - full))
        base = np.concatenate([[0], np.cumsum(3 + wd)])
        s.key = lambda p, l: N * (base[p // N] + l) + p % N
        at = lambda p, g: N * (base[p // N] + 3 + g) + p % N
        s.keys = {n: np.stack([s.key(p, l) for l in range(3)], -1) for n, p in s.rows.items()}                       # row, place, coordinate
        s.masks = {n: at(p, 0) if n == "cover" else at(np.repeat(p, 3, 1), np.arange(3 * p.shape[1]) % 3) for n, p in s.rows.items()}
        n = np.arange(2816)
        s.copy = N * (base[-1] + 3 * (start[:, None] // N // group) + n % 3) + (start[:, None] + n // 3) % N          # the copy that mask n of each test row meets
        s.copies, where = np.unique(s.copy, return_index=True)
        s.met = where % 2816
        first = base[-1] + 3 * -(-full // group)
        spare = np.flatnonzero(~taken[:N * len(wd)])
        place = np.repeat(spare, wd[spare // N])
        side = (np.arange(len(place)) - np.repeat(np.cumsum(wd[spare // N]) - wd[spare // N], wd[spare // N]))[:plain]
        place, rest = place[:plain], np.arange(plain + 2816 * attempts - len(side))
        s.left = np.concatenate([s.key(place, side), N * (first + 2 * (rest // N)) + rest % N])
        s.right = np.concatenate([at(place, side), s.left[len(place):] + N])
        fixed = first + 2 * -(-len(rest) // N)
        cells = [x.ravel() for x in list(s.keys.values()) + list(s.masks.values())] + [s.copies, s.left, s.right]
        used = np.bincount(np.concatenate(cells), minlength=N * fixed) > 0
        s.plain = np.flatnonzero(~used)[:2946]
        used[s.plain] = True
        asked, need, have, squared = set(s.left[plain:] // N), sources + EACH * attempts, 0, []
        for c in range(fixed):
            empty = N - int(used[N * c:N * (c + 1)].sum())
            if c in asked or (empty >= 5461 and have < need):
                squared.append(c)
                have += empty
        squared += range(fixed, fixed + max(0, -(-(need - have) // N)))
        s.count = max(fixed, squared[-1] + 1)
        used = np.concatenate([used, np.zeros(N * (s.count - fixed), bool)])
        s.free = np.flatnonzero(~used & np.isin(np.arange(N * s.count) // N, squared))[:need]
        s.cells = cells + [s.plain]
        s.pairs = [(base[t] + l, base[t] + 3 + g) for t in range(len(wd)) for g in range(wd[t]) for l in range(3)]
        s.pairs += [(base[t] + 3 + g, base[-1] + 3 * (t // group) + g) for t in range(full) for g in range(3)]
        s.pairs = [(int(x), int(y)) for x, y in s.pairs + [(c, c + 1) for c in range(first, fixed, 2)] + [(c, c) for c in squared]]
        v = np.arange(need)
        s.opened = np.concatenate([s.left[plain:], s.free[(v < sources) | ((v - sources) % EACH < 764)]])              # slots whose squares open
        s.stacks = full, len(wd) - full


class Wire:
    def __init__(w, v, lat, rdy): w.v, w.lat, w.rdy = v, lat, rdy
    def __add__(w, o): return Wire(None if w.v is None else (w.v + o.v) % U(P), np.maximum(w.lat, o.lat), np.maximum(w.rdy, o.rdy))
    def __mul__(w, k): return Wire(None if w.v is None else mul(w.v, field(k)), w.lat, w.rdy)                         # a public constant
    def by(w, t): return Wire(None if w.v is None else mul(w.v, t.v), w.lat, np.maximum(w.rdy, t.rdy))                # an opened value
    def __getitem__(w, i): return Wire(None if w.v is None else w.v[i], w.lat[i], w.rdy[i])
    def shape(w, *d): return Wire(None if w.v is None else w.v.reshape(d), w.lat.reshape(d), w.rdy.reshape(d))


class Walk:
    def __init__(s, lay, tie, values, plant, scales):
        size = N * lay.count
        s.lay, s.tie, s.val, s.plant, s.scales, s.bad, s.count = lay, tie, values, plant, scales, set(), {}
        s.found, s.uses, s.role, s.open = (np.zeros(size, np.int8) for _ in range(4))
        s.open[lay.opened] = 1
        s.pair = np.full((lay.count, lay.count), -1)
        for i, (a, b) in enumerate(lay.pairs):
            s.pair[a, b] = s.pair[b, a] = i
        s.products, s.bare = 0, []

    def need(s, name, ok):
        if not ok:
            s.bad.add(name)

    def slot(s, i): return Wire(None if s.val is None else s.val[i], s.tie[i], np.zeros(np.shape(i), np.int8))
    def const(s, k, like): return Wire(None if s.val is None else np.full(like.lat.shape, k % P, U), np.zeros_like(like.lat), np.zeros_like(like.lat))

    def product(s, a, b):
        a, b = np.broadcast_arrays(a, b)
        s.products += a.size
        s.need("L4", (a % N == b % N).all() and (s.pair[a // N, b // N] >= 0).all())
        s.need("L3, an opened slot is read", not (s.open[a] & (a == b)).any())
        s.need("a cut pair holds both factors", ((a % N // 256 == b % N // 256) & (a % 256 == b % 256)).all())
        return Wire(None if s.val is None else mul(s.val[a], s.val[b]), np.maximum(s.tie[a], s.tie[b]), np.full(a.shape, 3, np.int8))

    def opens(s, entry, rnd, w, mask=None):
        s.count[entry] = s.count.get(entry, 0) + w.lat.size
        s.need("L5, a mask is read in its round or before", (w.lat < rnd).all())
        s.need("a factor is read before it opens", (w.rdy < rnd).all())
        s.need("item 6, a value with no mask opens", mask is not None or any(w is b for b in s.bare))
        if mask is not None:
            np.add.at(s.uses, mask, 1)
            s.found[mask] = rnd
        v = w.v if mask is None or s.val is None else (w.v + U(P) - s.val[mask]) % U(P)
        return Wire(v, np.zeros_like(w.lat), np.full(w.lat.shape, rnd, np.int8))

    def sign(s, a):
        """The sign of a source, with the root below P/2 of its opened square."""
        np.add.at(s.role, a, 1)
        s.count[1] = s.count.get(1, 0) + a.size
        s.need("L3, a source with no opened square", (s.pair[a // N, a // N] >= 0).all() and s.open[a].all())
        return Wire(None if s.val is None else np.where(s.val[a] < HALF, U(1), U(P - 1)), s.tie[a], np.full(a.shape, 3, np.int8))

    def carried(s, l, r, t, u): return t.by(u) + s.slot(r).by(t) + s.slot(l).by(u) + s.product(l, r)

    def both(s, entry, rnd, x, y, r):
        t = s.opens(entry, rnd, x + y, r)
        return (s.product(r, r) + (s.slot(r) * 2).by(t) + t.by(t) + (x + y) * -1) * HALF

    def spread(s, w, run, f):
        """A linear map whose outputs read all inputs of their run."""
        top = lambda x: np.repeat(x.reshape(-1, run).max(1), run).reshape(x.shape)
        return Wire(None if w.v is None else f(w.v).reshape(w.v.shape), top(w.lat), top(w.rdy))

    def same(s, name, w, want):
        if s.val is not None:
            s.need("item 5, " + name, np.array_equal(w.v, want() if callable(want) else want))


def lines(s, pt, own, public):
    """The two sums of each line, with their values over the integers."""
    l = np.arange(LINES)
    place, kind = l + 82 * (l >= 446906), (l >= 422512).astype(int) + (l >= 445897)
    a, i0, j0 = place // PRIME**2, place // PRIME % PRIME, place % PRIME
    lat, sums = [own[0].lat.copy(), own[1].lat.copy()], None if s.val is None else [40 * centred(own[0].v), 22 * centred(own[1].v)]
    if s.val is not None or pt.lat.any():
        signs = None if s.val is None else centred(pt.v).astype(np.int8)
        for m in range(LEVELS):
            at, w = (PRIME * m + (i0 + a * m) % PRIME) * PRIME + (j0 + a * a * m) % PRIME, WEIGHTS[kind, m]
            lat[m >= 4] = np.maximum(lat[m >= 4], pt.lat[at] * (w > 0))
            if sums:
                sums[m >= 4] += w * signs[at] * (1 - 2 * (public[a, 25 * (PRIME * m + i0) + j0 // 8] >> (j0 % 8) & 1).astype(np.int64))
    s.need("item 5, both sums are even", not sums or not ((sums[0] | sums[1]) & 1).any())
    short, long = (Wire(None if s.val is None else field(sums[k]), lat[k], own[k].rdy) for k in (0, 1))
    return short * pow(4, -1, P), long, sums and sums[0] * sums[1] // 4


def mixer(en):
    """Paley's matrix times an integer vector, by a transform in floating point that a few direct sums check."""
    p = LINES - 1
    chi = -np.ones(p, np.int64)
    chi[np.arange(1, p // 2 + 1) ** 2 % p], chi[0] = 1, 0
    lin = np.fft.irfft(np.fft.rfft(en[1:].astype(float), 2**21) * np.fft.rfft(chi[-np.arange(p) % p].astype(float), 2**21), 2**21)
    sums = lin[:p] + lin[p:2 * p]
    out = np.concatenate([[en.sum()], en[1:] - en[0] + np.rint(sums).astype(np.int64)])
    assert abs(sums - np.rint(sums)).max() < 0.01 and all(out[r] == en[r] - en[0] + en[1:] @ chi[(np.arange(1, LINES) - r) % p] for r in (1, 2, 4097, COORDS - 1))
    return out


def conjugate_product(x, y):
    """x times y(1/X) modulo X^256 + 1, from the definition."""
    k, i = np.arange(256)[:, None], np.arange(256)
    terms = mul(x[(k + i) % 256], y[i])
    return np.where(k + i < 256, terms, (U(P) - terms) % U(P)).sum(1) % U(P)


def less(s, bits, pairs, k):
    one, out = s.const(1, pairs[0]), []
    for i in reversed(range(len(pairs))):
        form = lambda c: one * c[0] + bits[2 * i + 1] * c[1] + bits[2 * i] * c[2] + pairs[i] * c[3]
        d = k >> 2 * i & 3
        out.append((form([(0, 0, 0, 0), (1, -1, -1, 1), (1, -1, 0, 0), (1, 0, 0, -1)][d]), form([(1, -1, -1, 1), (0, 0, 1, -1), (0, 1, 0, -1), (0, 0, 0, 1)][d])))
    return out


def play(lay, tie, values=None, public=None, plant=None, scales=(5, 20)):
    s, K, M, A = Walk(lay, tie, values, plant, scales), lay.keys, lay.masks, BLOCK
    free = lay.free.copy()
    if plant == "a point is also an own sign":
        free[POINTS] = free[0]
    cells = np.concatenate(lay.cells + [free])
    s.need("L2", np.bincount(cells).max() == 1)
    # Round 3: the squares of all sources.
    pt, own = s.sign(free[:POINTS]), (s.sign(free[POINTS:POINTS + LINES]), s.sign(free[POINTS + LINES:POINTS + 2 * LINES]))
    out, runs = s.sign(lay.left[LINES:]), free[POINTS + 2 * LINES:].reshape(A, EACH)
    bit = s.sign(runs[:, :764])
    bit = (bit + s.const(1, bit)) * HALF
    masks = iter(runs[:, 764 - (plant == "a source is a square mask"):].T)
    numbers = [[bit[:, 46 * u + j] for j in range(46)] for u in range(12)] + [[bit[:, 676 + 44 * c + j] for j in range(44)] for c in (0, 1)]
    # Round 4.
    link = {n: s.opens(3, 4, s.slot(np.broadcast_to(k[:, :1], k[:, 1:].shape)), k[:, 1:]) for n, k in K.items() if k.shape[1] > 1 and not (plant == "a later key has no tie" and n == "cell")}
    mkey, m = K["product"][0, 0], s.slot(M["key"][:, :3].ravel())
    s.opens(9, 4, s.slot(np.broadcast_to(mkey, (982, 3))), M["key"][:, 3:6])
    tied = s.opens(10, 4, m, M["product"][0])
    S = s.spread(m[:2816], 256, ntt)
    met = lay.met + (plant == "a copy carries another entry") * (np.arange(len(lay.met)) == 7)
    copied = s.opens(11, 4, S[met // 256 * 256 + 255 - met % 256], lay.copies)
    short, long, entries = lines(s, pt, own, public)
    en = s.carried(lay.left[:LINES], lay.right[:LINES], s.opens(12, 4, short, lay.left[:LINES]), s.opens(12, 4, long, lay.right[:LINES]))
    s.same("entries", en, lambda: field(entries))
    s.opens(13, 4, s.slot(np.broadcast_to(M["key"][:, :3].ravel()[2816:2944], (A, 128))), M["test"][:, 3072:3200])
    cover, j = M["cover"].reshape(A, 429), np.arange(3 if plant == "a bare mask carries a value" else 4, 430)
    phi = [s.slot(np.repeat(cover[:, i:i + 1], len(j), 1)) for i in range(3)]
    s.opens(13, 4, phi[0] * ((j - 2) * (j - 3) // 2) + phi[1] * (-(j - 1) * (j - 3)) + phi[2] * ((j - 1) * (j - 2) // 2), cover[:, j - 1])
    pairs = [[s.both(14, 4, b[2 * i + 1], b[2 * i], next(masks)) for i in range(len(b) // 2)] for b in numbers]
    # Round 5.
    mu, beside, zero = M["product"][0], np.repeat(K["product"][0], 3, 0), np.zeros(3, U)
    keyed = []
    for l in range(3):
        t = link["product"][0, :, l]
        t = Wire(None if values is None else np.concatenate([zero, np.repeat(t.v, 3)]), np.zeros(2946, np.int8), np.full(2946, 4, np.int8))
        keyed.append((s.product(beside[:, l], mu) + s.slot(mu).by(t) + s.slot(np.full(2946, mkey[l])).by(tied)).shape(982, 3))
    for c in range(3):
        mac = keyed[0][:, c] + keyed[1][:, (c - 1) % 3] * (7 if c < 1 else 1) + keyed[2][:, (c - 2) % 3] * (7 if c < 2 else 1)
        s.same("the key's products", mac, lambda: sum(mul(mul(values[mkey[a]], m.v.reshape(982, 3)[:, (c - a) % 3]), 7 if a > c else 1) for a in range(3)) % U(P))
        s.opens(17, 5, mac + s.slot(lay.plain[c::3]) * -1, M["key"][:, 6 + c])
    mix = s.spread(en, LINES, lambda v: field(mixer(centred(v))))[:COORDS]
    right, a = lay.right[LINES:].copy(), lay.left[LINES:]
    if plant == "the mask of a short sum serves twice":
        right[0] = lay.left[0]
    x = s.slot(a).by(s.opens(18, 4 if plant == "the mixer opens with the sums" else 5, mix, right)) + s.product(a, right)
    if values is not None:                                                                                             # x holds the root times the value
        want = centred(out.v) * centred(mix.v)
        s.same("nonces", x, mul(field(want), np.minimum(values[a], U(P) - values[a])))
        s.need("item 5, size of the nonces", abs(want).max() <= 5886040578)
        x.v, s.variance = field(want), (want.astype(float) ** 2).mean()
    lists = [less(s, numbers[min(r, 11)], pairs[min(r, 11)], TH[r]) for r in range(13)] + [less(s, numbers[c], pairs[c], P) for c in (12, 13)]
    mono = [{**{1 << i: numbers[c][37 + i] for i in range(7)}, 6: pairs[c][19], 24: pairs[c][20], 96: pairs[c][21]} for c in (12, 13)]
    for rnd in range(5, 10):
        if rnd == (5 if plant == "the nonces open with the mixer" else 6):
            X = s.spread(x, 256, ntt).shape(A, 2816)
            if plant == "an attempt takes the slice of another":
                X = X[np.r_[0, 0, 2:A]]
            xt = s.opens(19, rnd, X, M["test"][:, :2816])
            s.same("slices", s.slot(M["test"][:, :2816]) + xt, lambda: ntt(field(want)).reshape(A, 2816))
        if rnd == 7:
            u = s.carried(M["test"][:, :2816], lay.copy, xt, copied[np.searchsorted(lay.copies, lay.copy)]).shape(A, 11, 256)
            g = [scales[b >= 5] for b in range(11)]
            u = sum((u[:, b] * g[b] for b in range(1, 11)), u[:, 0] * g[0])
            s.opens(20, 7, u, M["test"][:, 2816:3072])
            s.same("u in slots", u, lambda: sum(mul(mul(X.v.reshape(A, 11, 256)[:, b], S.v.reshape(11, 256)[b, ::-1]), g[b]) for b in range(11)) % U(P))
            for at in range(0, A, 12):
                s.same("u by its definition", u[at], lambda: ntt(sum(mul(conjugate_product(x.v.reshape(A, 11, 256)[at, b], m.v[256 * b:256 * b + 256]), g[b]) for b in range(11)) % U(P))[0])
        for n, seg in enumerate(lists):
            new = []
            for i in range(0, len(seg) - 1, 2):
                lt = seg[i][0] + s.both(21, rnd, seg[i][1], seg[i + 1][0], next(masks))
                new.append((lt, s.both(21, rnd, seg[i][1], seg[i + 1][1], next(masks)) if i + 2 != len(seg) else None))
            lists[n] = new + seg[len(seg) // 2 * 2:]
        for sets in mono:
            for left, rest in {5: ((96, 24), (6, 1)), 6: ((120, 7),)}.get(rnd, ()):
                sets.update({p | q: s.both(22, rnd, sets[p], sets[q], next(masks)) for p in range(1, 128) if not p & ~left for q in range(1, 128) if not q & ~rest})
    s.need("the square masks are spent", next(masks, None) is None)
    # Rounds 10 and 11, on both candidates.
    s.bare = [lists[c][0][0] for c in (13, 14)]                                                                        # the range bits
    ranges = [s.opens(23, 10, w) for w in s.bare]
    if plant == "five more values open with no mask":
        s.opens(23, 10, bit[:5, 552])
    E = sum((lists[r][0][0] * 2 ** (31 + min(r, 11)) for r in range(13)), s.const(0, ranges[0]))
    E = sum((bit[:, 552 + i] * 2 ** (i % 31) for i in range(124)), E)
    number = lambda b: sum(w.v.astype(object) << i for i, w in enumerate(b))
    masked, hot = [], []
    for c in (0, 1):
        masked.append(sum((w * 2**i for i, w in enumerate(numbers[12 + c])), E))
        sets = dict(mono[c], **{}) | {0: s.const(1, E)}
        for i in range(7):
            sets.update({p: sets[p] + sets[p | 1 << i] * -1 for p in range(128) if not p >> i & 1})
        hot.append(sets)
        s.same("range bits", ranges[c], lambda: (number(numbers[12 + c]) < P).astype(U))
        s.same("E + r", masked[c], lambda: ((sum((number(numbers[min(r, 11)]) < TH[r]) * 2 ** (31 + min(r, 11)) for r in range(13)) + sum(number([bit[:, 552 + 31 * v + i] for i in range(31)]) for v in range(4)) + number(numbers[12 + c])) % P).astype(U))
        for cell in range(120):
            s.same("cells", sets[cell], lambda: (number(numbers[12 + c][37:]) == cell).astype(U))
    s.opens(25, 11, masked[0] + masked[1], M["test"][:, 3200])
    for cell in range(120):
        s.opens(25, 11, hot[0][cell] + hot[1][cell], M["cell"][:, cell])
    s.live = None if values is None else int(((ranges[0].v == 1) | (ranges[1].v == 1)).sum())
    # What a party keeps, and the values that no tie may take as its mask.
    for n in K:
        for l in range(3):
            s.product(np.repeat(K[n][:, :, l], M[n].shape[1] // K[n].shape[1], 1), M[n])
    s.need("L5, a mask serves twice", s.uses.max() == 1)
    s.need("a source has two roles", s.role.max() == 1)
    s.need("L3, opened slots are the squares of sources", np.array_equal(s.role > 0, s.open > 0))
    never = [k[:, 0].ravel() for k in K.values()] + [M["key"][:, :3].ravel(), M["digit"].ravel(), cover[:, :3].ravel(), lay.plain, np.flatnonzero(s.role)]
    s.need("L5, a source, first key or bare value is a mask", not s.uses[np.concatenate(never)].any())
    s.need("item 4", all((s.found[k[:, 1:]] == 4).all() for k in K.values()))
    carrying = [M["key"][:, 3:], M["test"], M["cell"], M["product"], cover[:, 3:], lay.copies, lay.left[:LINES], lay.right]
    s.need("each other mask of a row, copy or twin carries a value", all(s.uses[c].all() for c in carrying))
    return s


def walk(lay, seed=None, plant=None, scales=(5, 20)):
    """Two passes. With a seed the second one plays values."""
    rng = np.random.default_rng(seed)
    first = play(lay, np.zeros(N * lay.count, np.int8), plant=plant)
    if seed is None:
        return play(lay, first.found, plant=plant)
    return play(lay, first.found, rng.integers(1, P, N * lay.count).astype(U), rng.integers(0, 256, (18, 468025), np.uint8), plant, scales)
