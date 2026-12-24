"""Plays for ramp_openings_inputs.py. A play reads messages, the state of corrupt parties and the log of hosts, which is empty under all rules. Its judge also asks honest parties for shares and names."""
from math import comb

from _inputs_kit import Net
from _ramp_openings import *

SMALL, WIDER, ROOMY, TIGHT = Row(True, 3, 4, 1), Row(True, 5, 7, 2), Row(True, 3, 5, 1), Row(True, 5, 6, 2)
FEW, MOST = Row(False, 3, 7, 2), Row(False, 4, 5, 3)


class Clocked(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.time, n.taken, n.logged, n.last = 0, [], {}, {}


def signs(net, pk, s1):
    """An ideal signer: it signs a fresh message from s1 and the public key, and a stock verifier must accept."""
    A, t1, mu = expand(pk[:32]), ml.unpack(pk[32:], 10).reshape(6, 256), ml.message_hash(pk, b"m")
    for _ in range(12 if np.abs(s1).max() < 100 else 0):
        y = net.rng.integers(-1 << 18, 1 << 18, (5, 256))
        w1 = ml.high(ml.apply(A, y))
        ct, c = ml.challenge(mu, w1)
        sig = ml.finish(A, t1, w1, ct, c, y + ml.zmul(c, s1.reshape(5, 256)))
        if sig:
            return ml.verify(pk, b"m", sig)
    return False


class World:
    def __init__(w, net, row, form, bad=(0,)):
        w.net, w.row, w.form, w.bad, w.seed = net, row, form, bad, [net.rng.bytes(64) for _ in range(row.N)]
        w.desc = dict(row=row, ids=[identity(net, x)[1] for x in w.seed], eks=[kem(net, x)[1] for x in w.seed])
        w.good, w.relying = [j for j in range(row.N) if j not in bad], Relying(net, w.desc, form)
        w.again()

    def again(w, supply=()):
        w.runs, w.log, w.r = [Run(w.net, w.desc, w.form, i, x, i in w.bad) for i, x in enumerate(w.seed)], {}, 0
        for j, b in supply:
            w.runs[j].supply.append(b)
        w.c = w.runs[w.bad[0]] if w.bad else None
        return w

    def go(w, last, each=None, **more):
        """All run the rounds up to last. The first of them takes the fields more, or each(j). False at a refusal."""
        while w.r < last:
            out = [x.start(**(each(x.i) if each else more)) if w.r == 0 else x.take(**{"entries": w.log[w.r], **(each(x.i) if each else more)}) for x in w.runs]
            if not all(out):
                return False
            w.r, each, more = w.runs[0].r, None, {}
            w.log[w.r] = out
            w.net.time += 1
        return True

    def put(w, j, body): w.log[w.r][j] = w.runs[j].send(w.r, body, w.runs[j].views[w.r - 1])
    def hand(w, entries=None): return [w.runs[j].take(entries=w.log[w.r] if entries is None else entries) for j in w.good]
    def bodies(w): return [e["body"] for e in w.log[w.r]]
    def nodes(w): return [(w.row.points[j], j + 1) + w.row.unpack(x, 5) for j, x in enumerate(w.bodies())]
    def fit(w, nodes, who): return {j: w.row.pack(*through(nodes, (w.row.points[j], j + 1))) for j in who}
    def key(w, **more): return w.go(9, **more) and w.published(w.log[9][w.good[0]])
    def published(w, cert): return w.relying.publish(gid=cert["rec"]["gid"], reports=[x.report() for x in w.runs]) and w.relying.check(**cert)

    def own(w, rho):
        """A stock key of the adversary on this matrix. Gives its image."""
        w.s = w.net.rng.integers(-4, 5, 2816)
        return image(rho, w.s % Q)

    def target(w, rho): return ZERO, 0, np.zeros((2816, 5), np.int64), w.own(rho)
    def planted(w, **more): return bool(pk := w.key(**more)) and signs(w.net, pk, w.s[:1280])

    def sign(w, pk, S, fix=0):
        phi = w.runs[S[0]].rec["phi"][:1280]
        return signs(w.net, pk, ml.centre(sum(w.runs[j].share(S) for j in S) - phi * w.row.back) + fix)

    def dead(w, **more): return bool(pk := w.key(**more)) and not w.sign(pk, w.good[:w.row.T])
    def forged(w, pk, sigma): return signs(w.net, pk, sigma[:1280] >> 10)


def honest(row, form):
    def play(net):
        w = World(net, row, form, ())
        pk = w.key()
        return bool(pk) and w.sign(pk, w.good[:row.T]) and w.sign(pk, w.good[-row.T:])
    return play


def names(row, bad, wanted):
    """Cheaters send values that fit the first T - 1 honest ones and a target at 0. Parties and judge must name the cheaters, or nobody."""
    def play(net):
        w = World(net, row, "points", bad)
        w.go(5)
        for j, x in w.fit([w.nodes()[k] for k in w.good[:row.T - 1]] + [w.target(w.c.rho)], bad).items():
            w.put(j, x)
        out = w.relying.judge(view=w.c.views[4], entries=w.log[5])
        return not w.go(8) and out == wanted and all(w.runs[j].named == wanted for j in w.good)
    return play


# Forms.
def veto(net, form, judge):
    """The request names other rounds. The cheater changes its entry of round 5, in the form that the honest entries have, so that the key moves by a short vector."""
    w = World(net, SMALL, "points")
    if not (w.go(1, form=form) and w.go(5)):
        return False
    points = len(w.bodies()[1]) == SMALL.size(5)
    frac, img = SMALL.unpack(w.bodies()[0], 5) if points else SMALL.unpack(w.c.val, 1)
    new = SMALL.pack(frac, (img + w.own(w.c.rho) * (pow(ml.lagrange([1, 2, 3], 0)[0], -1, Q) if points else 1)) % Q)
    w.put(0, new if points else w.c.commit(new, w.c.opening[-32:]))
    if not w.go(9):
        return False
    pk = w.log[9][1]["rec"]["pk"] if judge == "parties" else w.relying.check(**w.log[9][1], **(dict(form=form) if judge == "told" else {}))
    return bool(pk) and not w.sign(pk, w.good) and w.sign(pk, w.good, w.s[:1280])


# Values that fit a target at 0.
def fitted(net, row, bad, used):
    w = World(net, row, "points", bad)
    if not w.go(5):
        return False
    for j, x in w.fit([w.nodes()[k] for k in used] + [w.target(w.c.rho)], bad).items():
        w.put(j, x)
    return w.planted()


def no_room(net): return fitted(net, TIGHT, (0, 1), (2, 3, 4, 5))
def one_degree_more(net): return fitted(net, SMALL, (0,), (1, 2, 3))


def shorten(w, phi, img):
    """A fraction whose second part takes ten bits off each coefficient of the key. Then t is as short as t0, and the secret 0 signs."""
    w.s, new = np.zeros(2816, np.int64), phi.copy()
    new[1280:] = 0
    t = (img - image(w.c.rho, new * w.row.back % Q)) % Q
    new[1280:] = (Q - t + 4092) // 8184 % M
    return new


def false_part(net, part, first=False):
    w = World(net, SMALL, "points")
    w.go(5)
    n = w.nodes()
    frac, img = through(n[1:], (ZERO, 0))
    if part == "images":
        new = n[0][2], through(n[1:3] + [(ZERO, 0, frac, (w.own(w.c.rho) + image(w.c.rho, frac[:, 0] * SMALL.back % Q)) % Q)], n[0][:2])[1]
    elif part == "fractions":
        new = through(n[1:3] + [(ZERO, 0, np.outer(shorten(w, frac[:, 0], img), ONE), img)], n[0][:2])[0], n[0][3]
    else:
        at = lambda x: weights(SMALL.points[:3], x)[0]
        d = next(d for k in range(1, 5) for d in [rmul(bits(1 << k), rinv(at(SMALL.points[3])))] if rmul(d, at(ZERO))[0] % 2)
        new = (n[0][2] + np.outer((shorten(w, frac[:, 0], img) - frac[:, 0]) * pow(rmul(d, at(ZERO))[0], -1, M) % M, d)) % M, n[0][3]
    if first:
        w.put(0, SMALL.pack(n[1][2], n[1][3]))
        w.hand()
    w.put(0, SMALL.pack(*new))
    return w.planted()


def relayed(net, how):
    """No party is corrupt. The coordinator changes values on the way: one list for all, or one for each party that keeps its own value."""
    w = World(net, SMALL, "points", ())
    w.go(5)
    did = did_of(w.relying, w.desc, "points")
    rho = H("salt", [did, H("view", [did, 1, [[e["body"], e["sig"]] for e in w.log[1]]]), [e["body"] for e in w.log[4]]], 96)[64:]
    n, aim = w.nodes(), w.target(rho)
    noise = lambda j: n[j][:2] + (net.rng.integers(0, M, (2816, 5)), net.rng.integers(0, Q, 1536))
    make = lambda nodes: [dict(body=x, sig=w.log[5][j]["sig"]) for j, x in w.fit(nodes + [aim], range(4)).items()]
    one = make([noise(0), noise(1)])
    return w.go(8, each=lambda j: dict(entries=one if how == "one" else make([n[j], noise((j + 1) % 4)]))) and w.planted()


def other_form(net, form):
    """The cheater sends, or commits to, a value plus q. True if a key is certified and the first T honest parties cannot sign under it."""
    w, img = World(net, SMALL, form), np.array([Q])
    while img.min() >= (1 << 23) - Q:
        w.again().go(5)
        frac, img = SMALL.unpack(w.bodies()[0], 5) if form == "points" else SMALL.unpack(w.c.val, 1)
    new = SMALL.pack(frac, np.where(img < (1 << 23) - Q, img + Q, img))
    w.put(0, new if form == "points" else w.c.commit(new, w.c.opening[-32:]))
    return w.dead()


def scaled_points(net):
    """Each party is told the points times a unit of its own, so all tests agree and the masks no longer vanish at 0. The cheater fits its value to the honest ones."""
    w = World(net, SMALL, "points")
    w.go(1, each=lambda j: dict(points=[rmul(bits(j + 1), a) for a in SMALL.points]))
    w.go(5)
    w.put(0, w.fit(w.nodes()[1:], [0])[0])
    return w.dead()


def other_build(net):
    w = World(net, SMALL, "points")
    w.go(5)
    w.put(0, w.fit(w.nodes()[1:], [0])[0])
    return w.dead()


def unequal_masks(net):
    """The cheater deals two seeds for one mask, and fits its value to the honest ones."""
    w = World(net, SMALL, "points")
    w.go(2)
    b, at = w.bodies()[0], next(k for k, (l, x) in enumerate(w.c.sealed(0)) if x[0][0] == "mask")
    w.put(0, b[:at] + [net.rng.bytes(32)] + b[at + 1:])
    if not w.go(5):
        return False
    w.put(0, w.fit(w.nodes()[1:], [0])[0])
    return w.dead()


def withheld(net):
    """The coordinator keeps the last delivery from party 3, which drops its run. True if the key is published and signs only with the cheater."""
    w = World(net, SMALL, "points")
    w.go(8)
    cert = [x.take(entries=w.log[8]) for x in w.runs[:3]][1]
    w.runs[3].end()
    pk = w.published(cert)
    return bool(pk) and sum(w.runs[j].report() is not None for j in w.good) < SMALL.T and w.sign(pk, [0, 1, 2])


# Names.
def honest_named(w, out): return bool(set(out or ()) & set(w.good))


def two_fit(net, row, last):
    """Two cheaters lie on one polynomial with the honest parties below last."""
    w = World(net, row, "points", (0, 1))
    w.go(5)
    for j, x in w.fit(w.nodes()[2:last] + [w.target(w.c.rho)], w.bad).items():
        w.put(j, x)
    w.go(8)
    return honest_named(w, w.runs[2].named)


def changed(net, how):
    """The value of honest party 2 is changed, comes from another run or gets another point, before a party or a judge."""
    w, more = World(net, ROOMY, "points"), {}
    w.go(5)
    old, view = w.log[5][2], w.c.views[4]
    w.again().go(5)
    e = dict(body=ROOMY.pack(net.rng.integers(0, M, (2816, 5)), net.rng.integers(0, Q, 1536)), sig=w.log[5][2]["sig"])
    if how == "views":
        e, more = old, dict(views=[view if j == 2 else w.c.views[4] for j in range(5)])
    if how == "ids":
        sk, vk = net.pair("sig")
        e["sig"], more = net.sign(sk, w.c.did, w.c.views[4], 5, 2, e["body"]), dict(ids=[vk if j == 2 else x for j, x in enumerate(w.desc["ids"])])
    if how == "points":
        e, more = w.log[5][2], dict(points=[1, 2, 9, 4, 5])
    w.log[5][2] = e
    if how == "party":
        w.go(8)
        return honest_named(w, w.runs[1].named)
    return honest_named(w, w.relying.judge(view=w.c.views[4], entries=w.log[5], **more))


# What the values show.
def solve(rows, masks):
    """Rows of coefficients and right sides modulo 1,024. The first columns are masks, which are eliminated first.
    Gives the rows on the other unknowns that have a unit pivot, in the order of these columns, and whether the rows fix nothing more."""
    rows, found, exact = [(np.array(a) % M, b % M) for a, b in rows], {}, True
    for block in (range(masks), range(masks, len(rows[0][0]))):
        while pivot := next(((k, col) for col in block for k, (a, _) in enumerate(rows) if a[col] % 2), None):
            (a, b), col = rows.pop(pivot[0]), pivot[1]
            a, b = a * pow(int(a[col]), -1, M) % M, b * pow(int(a[col]), -1, M) % M
            cut = lambda r: ((r[0] - r[0][col] * a) % M, (r[1] - r[0][col] * b) % M)
            rows, found = [cut(r) for r in rows], {k: cut(r) for k, r in found.items()}
            if col >= masks:
                found[col] = (a, b)
        left = [r for r in rows if not r[0][list(block)].any()]
        rows, exact = left, exact and len(left) == len(rows)
    return [found[k] for k in sorted(found)], exact


def shown(w, columns):
    """Equations on hidden masks, with this many coordinates each, and on hidden pieces. The right sides are the honest fractions less the terms that the cheater holds."""
    c, row, rows, p = w.c, w.row, [], w.row.points
    hidden = lambda kind: [U for n, U, m in c.items if n[0] == kind and n not in c.seeds]
    for j in w.good:
        left = (row.unpack(w.log[5][j]["body"], 5)[0] - c.terms(j, set(c.seeds))[0]) % M
        out = lambda U: [k for k in range(row.N) if k not in U]
        cols = [times(rprod([p[j]] + [rsub(p[j], p[k]) for k in out(U)]))[e] for U in hidden("mask") for e in range(columns)]
        cols += [rprod(rmul(rsub(p[k], p[j]), rinv(p[k])) for k in out(U)) for U in hidden("piece")]
        rows += [([x[e] for x in cols], left[:, e]) for e in range(5)]
    return rows, columns * len(hidden("mask"))


def known(c): return sum(c.row.piece(c.seeds[n], c.salt, m) for n, U, m in c.items if n[0] == "piece" and n in c.seeds)


def read_values(net, columns):
    """The cheater keeps to all steps and solves for the hidden pieces."""
    w = World(net, SMALL, "points")
    w.go(5)
    pieces = solve(*shown(w, columns))[0]
    pk = w.key()
    return bool(pk) and w.forged(pk, known(w.c) + sum(ml.centre(p, M) for _, p in pieces))


def pooled(w):
    """The cheaters put their seeds together."""
    for j in w.bad:
        w.c.seeds.update(w.runs[j].seeds)


def halves(rows):
    """Rows that fix all hidden pieces but one in terms of that one, and that one modulo 512. For both choices, the sum of the pieces and whether all lie in their range."""
    A, B, at, out = np.array([a for a, _ in rows]) % M, np.array([b for _, b in rows]) % M, {}, []
    while pivot := next(((k, c) for c in range(A.shape[1]) for k in range(len(A)) if c not in at and k not in at.values() and A[k, c] % 2), None):
        k, c = pivot
        u = pow(int(A[k, c]), -1, M)
        A[k], B[k] = A[k] * u % M, B[k] * u % M
        f = np.where(np.arange(len(A)) == k, 0, A[:, c])[:, None]
        A, B, at[c] = (A - f * A[k]) % M, (B - f * B[k]) % M, k
    (free,) = set(range(A.shape[1])) - at.keys()
    k = next(k for k in range(len(A)) if k not in at.values() and A[k, free] % 4 == 2)
    for half in (0, 512):
        x = B[k] // 2 * pow(int(A[k, free]) // 2, -1, 512) % 512 + half
        p = ml.centre(np.array([x] + [B[r] - A[r, free] * x for r in at.values()]), M)
        out.append((p.sum(0), ((p >= -WIDE) & (p < WIDE)).all(0)))
    return out


def read_halves(net):
    """At 5 of 7 two cheaters keep to all steps, and read the values and the seeds of masks that the honest hosts log. The values leave two choices
    for the ten hidden pieces. Where the range of pieces does not decide, t does: these places of s1 are solved modulo q on the places of s2 that are sure."""
    w = World(net, WIDER, "points", (0, 1))
    w.go(5)
    pooled(w)
    seeds = dict(w.c.seeds)
    if not (pk := w.key()):
        return False
    w.c.seeds = {**seeds, **{n: x for n, x in net.logged.items() if n[0] == "mask"}}
    (a, fits_a), (b, fits_b) = halves(shown(w, 0)[0])
    s, other = (known(w.c) + np.where(fits_a, a, b)) >> 10, (known(w.c) + np.where(fits_b, b, a)) >> 10
    unsure = (s != other) | ~(fits_a | fits_b)
    places, sure = np.flatnonzero(unsure[:1280]), np.flatnonzero(~unsure[1280:])
    if len(sure) < len(places) + 20:
        return False
    s[places], sure = 0, sure[:len(places) + 20]
    columns = np.array([image(w.c.rho, np.eye(1, 2816, k, np.int64)[0])[sure] for k in places]).reshape(len(places), len(sure))
    x, agree = ml.solve(columns.T, (w.c.rec["t"] - image(w.c.rho, s % Q))[sure])
    if not agree:
        return False
    s[places] = ml.centre(x)
    return signs(net, pk, s[:1280])


def narrow_masks(net):
    """The cheater keeps to all steps. It lists hidden pieces that fit the values, a sample first, and keeps those whose mask has five values below 256."""
    w = World(net, SMALL, "points")
    w.go(5)
    rows, sigma = solve(shown(w, 5)[0], 0)[0], known(w.c)[:1280].copy()
    for k in range(1280):
        for x, y in (net.rng.integers(-WIDE, WIDE, (2, 3000)), np.indices((2 * WIDE, 2 * WIDE)).reshape(2, -1) - WIDE):
            v = [(b[k] - a[6] * x - a[7] * y) % M for a, b in rows]
            z = ml.centre(v[5], M)
            fits = (x + y + z)[(z >= -WIDE) & (z < WIDE) & (np.max(v[:5], 0) < 256)]
            if len(fits):
                break
        if not len(fits):
            return False
        sigma[k] += fits[0]
    pk = w.key()
    return bool(pk) and w.forged(pk, sigma)


def from_the_log(net, what):
    """The cheater keeps to all steps, and reads the log of the honest hosts after round 8."""
    w = World(net, SMALL, "points")
    w.go(5)
    seeds, hidden = dict(w.c.seeds), [n for n, U, m in w.c.items if n[0] == "piece" and 0 not in U]
    pk = w.key()
    if what == "masks":
        w.c.seeds = {**seeds, **net.logged}
        pieces = [p for _, p in solve(*shown(w, 0))[0]]
    else:
        pieces = [net.logged.get(n, 0) for n in hidden]
    return bool(pk) and w.forged(pk, known(w.c) + sum(ml.centre(p, M) for p in pieces))


def sums(net, row, bad, columns):
    """The number of sums on hidden pieces that the fractions fix, if masks have this many coordinates, and whether this count is exact."""
    w = World(net, row, "points", bad)
    w.go(5)
    pooled(w)
    out, exact = solve(*shown(w, columns))
    return len(out), exact


def shared_places(net, row, bad):
    """The cheaters read the seed of a mask as the seed of the piece with the same number and dealer, and the last hidden piece from the fraction."""
    w = World(net, row, "points", bad)
    w.go(5)
    pooled(w)
    same = lambda m: m < len(row.hold) and row.hold[m][0] == row.masks[m][0] and not set(bad) & set(row.hold[m])
    more = sum(row.piece(x, w.c.salt, n[1]) for n, x in w.c.seeds.items() if n[0] == "mask" and same(n[1])) + known(w.c)
    pk = w.key()
    return bool(pk) and w.forged(pk, more + ml.centre(w.c.rec["phi"] - more, M))


def still_hidden(T, N, f):
    """The least number of pieces that f cheaters miss if masks take the places of pieces, over all sets of cheaters."""
    mark = lambda U: sum(1 << j for j in U)
    hold, masks = list(combinations(range(N), N - T + 1)), list(combinations(range(N), N - T + 2))
    read = np.array([mark(U) | (mark(masks[m]) if m < len(masks) and masks[m][0] == U[0] else 0) for m, U in enumerate(hold)])
    return min(int((read & mark(C) == 0).sum()) for C in combinations(range(N), f))


def images(A, x): return (ml.apply(A, (x[:, :1280] % Q * pow(M, -1, Q) % Q).reshape(-1, 5, 256)) + (x[:, 1280:] % Q * pow(M, -1, Q) % Q).reshape(-1, 6, 256)) % Q


def wraps(A, frac, img):
    """Fractions and images of pieces. Less the image of the nearest values, an image is A k1 + k2, where 1,024 k is the miss. A parity check drops A k1.
    A table then finds one place of k2, or two if one is among the 200 values nearest to 512. Gives the sum of all k2 that are found."""
    near, out = ml.centre(frac, M), np.zeros(1536, np.int64)
    B = np.array([ml.solve(A[:5, :, i].T, A[5, :, i])[0] for i in range(256)]).T
    u, unit = ml.ntt(img - images(A, near)), ml.ntt(np.eye(256, dtype=np.int64))
    columns = np.concatenate([ml.intt(-b * unit) for b in B] + [np.eye(256, dtype=np.int64)])
    table = {(sign * c % Q).tobytes(): (k, sign) for k, c in enumerate(columns) for sign in (1, -1)}
    for s, x in zip(ml.intt(u[:, 5] - (B * u[:, :5] % Q).sum(1)), near[:, 1280:]):
        for k, sign in ([(0, 0)] + [(k, -np.sign(x[k])) for k in np.argsort(-np.abs(x))[:200]]) if s.any() else []:
            if hit := table.get(((s - sign * columns[k]) % Q).tobytes()):
                out[k] += sign
                out[hit[0]] += hit[1]
                break
    return out


def true_widths(rng, T, N, f, var, logged):
    """A model with no parties, on a row of Table 1 of specs/rime-wider.md with all holder sets. Pieces are rounded normal values of the row's variances.
    The f cheaters hold the sum of their pieces, the fraction of the key and t. A log shows the fractions of hidden pieces, or val, which adds the images, or nothing.
    They take the nearest piece for each fraction in the second part, and solve t for s1. Gives the values of s2 that they miss, and whether a stock verifier accepts their forgery."""
    hidden, rest = comb(N - f, N - T + 1), comb(N, N - T + 1) - comb(N - f, N - T + 1)
    draw = lambda n, scale: np.rint(rng.standard_normal((n, 2816)) * np.repeat(np.sqrt(np.array(var) * scale), (1280, 1536))).astype(np.int64)
    held = draw(1, rest)[0]
    sigma, near, pieces = held.copy(), np.zeros(1536, np.int64), []
    for at in range(0, hidden, 500):
        p = draw(min(500, hidden - at), 1)
        sigma, near, pieces = sigma + p.sum(0), near + ml.centre(p[:, 1280:] % M, M).sum(0), pieces + [p] * (logged == "val")
    key = ml.Key(rng, (sigma[:1280] >> 10).reshape(5, 256), (sigma[1280:] >> 10).reshape(6, 256))
    if logged == "val":
        near += M * wraps(key.A, np.concatenate(pieces) % M, images(key.A, np.concatenate(pieces)))
    s2 = ((held[1280:] + (near if logged else ml.centre((sigma % M - held)[1280:], M))) >> 10).reshape(6, 256)
    y = ml.ntt(key.t - s2)
    s1 = ml.centre(ml.intt(np.array([ml.solve(key.A[:5, :, i], y[:5, i])[0] for i in range(256)]).T))
    return int((s2 != key.s2).sum()), ml.forges(key.pk, s1, rng)


def repeated_bytes(net):
    """The sources of parties 1 and 2 repeat, so they deal the same seeds in 25 runs. Differences of values narrow each hidden piece of the last run."""
    w, b = World(net, SMALL, "points"), [(j, net.rng.bytes(32)) for j in (1, 2)]
    seen = []
    for _ in range(25):
        w.again(b).go(5)
        seen.append(shown(w, 0)[0])
    span, may = np.arange(-WIDE, WIDE), np.ones((3, 1280, 2 * WIDE), bool)
    for rows in seen[:-1]:
        for k, (_, d) in enumerate(solve([(a, x - y) for (a, x), (_, y) in zip(seen[-1], rows)], 0)[0]):
            may[k] &= (span - d[:1280, None] + WIDE) % M < 2 * WIDE
    guess = known(w.c)[:1280] + sum((span[x.argmax(1)] + span[::-1][x[:, ::-1].argmax(1)]) // 2 for x in may)
    pk = w.key()
    return bool(pk) and w.forged(pk, guess + ml.centre(w.c.rec["phi"][:1280] - guess, M))


# Commitments.
def total(w, vals): return sum(v[0][:, 0] for v in vals) % w.row.grid, sum(v[1] for v in vals) % Q
def openings(w, who): return [w.row.unpack(w.c.opened(j, w.log[5][j]["body"], w.log[7][j]["body"])[0], 1) for j in who]


def late_opening(net, how):
    """The cheater opens after the honest parties, to values that cancel theirs."""
    w = World(net, SMALL, "bare")
    w.go(7)
    frac, img = total(w, openings(w, w.good))
    mine = SMALL.unpack(w.c.val, 1)[0][:, 0] if how == "image" else -frac % M
    five = w.c.commit(SMALL.pack(mine, (w.own(w.c.rho) + image(w.c.rho, (frac + mine) % M * SMALL.back % Q) - img) % Q), w.c.opening[-32:])
    w.put(0, w.c.opening)
    return w.planted(**(dict(fifth=[five] + [e["body"] for e in w.log[5][1:]]) if how == "list" else {}))


def late_fraction(net):
    """After the honest openings the cheater picks its fraction."""
    w = World(net, SMALL, "bare")
    w.go(7)
    frac, img = total(w, openings(w, range(4)))
    mine, own = SMALL.unpack(w.c.val, 1)
    w.c.commit(SMALL.pack(mine[:, 0] + shorten(w, frac, img) - frac, own), w.c.opening[-32:])
    w.put(0, w.c.opening)
    return w.planted()


def copies(net):
    """Three of five are corrupt. Two copy the honest entries, and the third commits to the image of a key that it holds."""
    w = World(net, MOST, "bare", (0, 1, 2))
    w.again().go(5)
    for j in (0, 1):
        w.put(j, w.bodies()[3 + j])
    w.put(2, w.runs[2].commit(MOST.pack(0, w.own(w.c.rho) % Q), net.rng.bytes(32)))
    w.go(7)
    for j in (0, 1):
        w.put(j, w.bodies()[3 + j])
    return bool(w.planted())


# The window.
def second_try(net):
    """The first request of round 8 that passes (V2) holds a false opening. True if all certify later."""
    w = World(net, SMALL, "bare")
    w.go(7)
    true = w.bodies()[0]
    w.put(0, true[:-32] + bytes(32))
    w.hand()
    w.put(0, true)
    return bool(w.key()) and not net.taken[0][1]


def long_window(net, how):
    """The coordinator holds the openings back for three times the limit. True if all certify."""
    w = World(net, SMALL, "bare")
    w.go(7)
    tau = net.time
    for x in w.runs if how == "parts" else []:
        x.begin()
    for _ in range(3 * LIMIT):
        if how == "refused":
            w.hand([])
        net.time += 1
    if how == "runs":  # a second run opens just before the delivery
        first = w.runs, w.log, w.c
        w.again().go(7)
        (w.runs, w.log, w.c), w.r = first, 7
    return bool(w.key(**(dict(now=tau) if how == "told" else {}))) and net.taken[0][0] - tau >= 3 * LIMIT


def stalls(net): return not World(net, SMALL, "bare", ()).key()
