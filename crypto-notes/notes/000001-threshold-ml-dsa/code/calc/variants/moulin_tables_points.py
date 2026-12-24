"""Frazil from Commit on, on real seeds, points, pads, chains, locks, tables, rows and bundles (proofs/frazil.md).

Run:  python3 moulin_tables_points.py   (about three minutes)

Part 1 signs for a stock verifier in both forms, with signer sets that change. Part 2 plays moves of the coordinator and one cheater
among four holders (five in one row). Each must fail under all rules and work with one rule dropped, but for the last, whose showing is taken under all rules.
The gates and the check of a batch are ideal. Digests hash no kid, challenge or offset, an approval serves many lists, and a false showing closes nothing. No move needs these departures.
A picked challenge has five chosen bits in its hash. The moves on the form of a request use what Python lets pass: a count of -1, a third entry, a pair of attempts and an array of another shape.
The name "order" also drops a test of the mark at Mask, "forget" the erasure of spent items, and "kinds" the tests that items are held and that signers are holders. Under "hidden coin" the coordinator is handed the coin.
"""
from _moulin_tables_points import *

bad, KEY, S0 = [], Key(np.random.default_rng(77)), (1, 2, 3)
s1 = KEY.s[:1280]


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(form, drop, seed, M=4):
    W = World(form, M, 1, 3, {1}, seed, drop, KEY)
    for p in W.p.values():
        p.approved |= {b"m%d" % i for i in range(400)}
    return W, Coordinator(W)


def play(c, S_, pos, upto=None, kappa=None, msg=b"m0", coin=None):
    """Lists, sends all bodies and opens positions in order. Gives the run and the outcomes."""
    R = c.start(S_, msg, pos, coin)
    if R is None:
        return None, None
    R["kappa"] = kappa(R) if kappa else R["kappa"]
    if c.W.form == 3:
        c.step(R, len(pos))
    c.step(R, len(pos) if c.W.form == 2 else 0)
    return R, [c.open(R, i) for i in range(len(pos) if upto is None else upto)]


def until(c, want, n, S_=S0, same=False):
    """Fresh lists of n positions until the outcomes are these."""
    for _ in range(60):
        pos = c.prepare(n if not same else 5)
        R, out = play(c, S_, pos if not same else [pos[0], pos[4]], len(want))
        if R is None or out == want:
            return R


def key_from(c, R, i, z, R2, i2, z2):
    if z is None or z2 is None:
        return 0
    p, p2 = c.pick(R, i), c.pick(R2, i2)
    return int((centre(divide((z - p[0] - z2 + p2[0]) % Q, p[3] - p2[3]), Q) == s1).sum())


def true_z(c, R, i, z):
    """Whether z is the response of this position: its distance from the step times x plus c s1 is noise."""
    return z is not None and abs(z - c.W.C.d1 * c.W.truth[R["pos"][i][0]]["x"][:1280]).max() < 12 * c.W.C.d1


def again(c, R, i):
    """Lists an answered attempt once more and opens its response by the accept keys that are known."""
    R2, _ = play(c, S0, [R["pos"][i]], 1, msg=b"m1")
    return key_from(c, R, i, R["z"][i], R2, 0, c.response(R2, 0, R["keys"][i])) if R2 else 0


def both(c, a, K, D):
    """The accept keys that all rows offer, from the two vectors of each garbler."""
    C, out = c.W.C, {}
    for v in range(0, C.m0, C.m0 // 97):
        seeds = c.seeds_of(a, C.arc(C.walk(v)), c.walk(a, v, {g: [(K[g][t] + v * D[g][t]) % p for t, p in enumerate(C.primes)] for g in K}))
        out[tuple(seeds.values())] = c.keys_of(a, seeds, 1)
    return list(out.values())


def first(c, R, i, offers): return next(((z, k) for k in offers for z in [c.response(R, i, k)] if z is not None), (None, None))


def absent(drop):
    W, c = world(2, drop, 1)
    rows, sums = [], []
    for _ in range(2):
        R = until(c, [1], 1)
        old = sum(lagrange(j, S0, Q, 4) * p % Q for j, p in R["points"].items()) % Q
        coin = W.new("coin")
        assert W.p[2].start((1, 2, 4), b"m2", coin, R["pos"]) is None      # the common honest party refuses
        R2 = c.start((1, 2, 4), b"m2", R["pos"], coin, only=(4,))
        c.step(R2, 1)
        z = c.unwrap(R2, 0, 4)[1]
        new = np.frombuffer(xor(z, flow(len(z), "lock", R2["bodies"][0]["d"], 0, 4, R["keys"][0][4])), np.int64) % Q
        dc, m, rest = c.pick(R2, 0)[3] - c.pick(R, 0)[3], 0, (new - old) % Q
        for t, at in enumerate(W.lanes):
            l = lagrange(at, W.lanes, Q, 4)
            m = (m + rotations(dc)[t::2] * (l * lagrange(at, (at, 1), Q, 4) % Q)) % Q
            rest = (rest - times_q(dc, W.p[1].lanes[t])[t::2] * (l * lagrange(1, (at, 1), Q, 4) % Q)) % Q
        rows.append(m)
        sums.append(rest.reshape(5, 128).T)
    return int((centre(solve(np.concatenate(rows), np.concatenate(sums)).T.ravel(), Q) == s1).sum())


def sizes(drop):
    W, c = world(3, drop, 2, 5 if drop else 4)
    for _ in range(40):
        (a, k), = c.prepare(1)
        (R, x), (R2, y) = play(c, S0, [(a, k)]), play(c, (1, 4, 5) if drop else (1, 2, 4), [(a, W.new("kit"))], msg=b"m1")
        if R2 is None or x == y == [1]:
            return key_from(c, R, 0, R["z"][0], R2, 0, R2["z"][0]) if R2 else 0


def repeated(drop):
    W, c = world(2, drop, 3)
    for _ in range(40):
        R, out = play(c, S0, c.prepare(1) * 2)
        if R is None:
            return 0
        if out[0] == 0 and all((R["v"][0][0] - R["v"][1][0]) % p for p in W.C.primes):
            (v, x), (v2, y) = R["v"][0], R["v"][1]
            D = {g: [(x[g][t] - y[g][t]) * pow(v - v2, -1, p) % p for t, p in enumerate(W.C.primes)] for g in x}
            z, keys = first(c, R, 0, both(c, R["pos"][0][0], {g: [(x[g][t] - v * D[g][t]) % p for t, p in enumerate(W.C.primes)] for g in x}, D))
            return key_from(c, R, 0, z, R, 1, c.response(R, 1, keys))


def no_showing(drop):
    W, c = world(2, drop, 4)
    R = until(c, [0, 1], 2)
    return again(c, R, 1) if all([W.p[j].reclaim(R["coin"], 0, 0) for j in S0]) else 0


def second_reclaim(drop):
    W, c = world(2, drop, 5)
    for _ in range(40):
        R = until(c, [1], 2)
        show = lambda: all([W.p[j].reclaim(R["coin"], 0, R["keys"][0][j]) for j in S0])
        assert show()
        R2, out = play(c, S0, R["pos"][1:])
        if out == [1]:
            return again(c, R2, 0) if show() else 0


def no_reject_key(drop):
    W, c = world(2, drop, 6)
    for _ in range(12):
        R = until(c, [1], 2)
        if c.open(R, 1):
            assert all([W.p[j].reclaim(R["coin"], 0, R["keys"][0][j]) for j in S0])
            return again(c, R, 1)
    return 0


def shown(c, R, i):
    """Whether the keys that the coordinator read are true ones."""
    return i in R["keys"] and all(R["keys"][i][j] in c.W.p[j].keys(R["pos"][i][1] or R["pos"][i][0]) for j in (2, 3))


def false_coin(form):
    def move(drop):
        W, c = world(form, drop, 7)

        def grind(R):
            while True:
                R["kappa"] = [int(W.rng.integers(2 ** 62)), 0]
                if c.pick(R, 0)[2][0] < 8:
                    return R["kappa"]
        for _ in range(8):
            R, out = play(c, S0, c.prepare(1), kappa=grind)
            if out == [1] and W.K.finish(b"m0", R["z"][0], *c.pick(R, 0)[1:4]):
                return 1
            assert shown(c, R, 0) == bool(drop)
        return 0
    return move


def false_number(drop):
    W, c = world(3, drop, 8)
    C, refused, opened = W.C, 0, 0
    for _ in range(30):
        R = c.start(S0, b"m0", c.prepare(1))
        c.step(R, 1)
        if not W.truth[R["pos"][0][1]]["bits"][C.first(R["D"][0])]:
            refused += 1
            c.step(R, 0, [(R["D"][0] - int(C.P * 0.8 * C.lam / C.L)) % C.P])
            c.open(R, 0)
            opened += true_z(c, R, 0, R["z"][0])
    return f"{opened} of {refused}" if opened else 0


def one_mask(c, R, i, R2, i2):
    """Whether the difference of two masked numbers is the difference of the two log-ratios."""
    W, C = c.W, c.W.C
    th = [C.theta(W.truth[r["pos"][n][0]]["x"], times(c.pick(r, n)[3], W.K.s)) for r, n in ((R, i), (R2, i2))]
    return abs((((R["D"][i] - R2["D"][i2]) % C.P / C.P + (th[0] - th[1]) / C.L + .5) % 1 - .5) * C.L) < 2.0 ** -30


def kit_twice(drop):
    """One list names a kit six times."""
    W, c = world(3, drop, 9)
    for _ in range(40):
        pos = c.prepare(6)
        R, out = play(c, S0, [(a, pos[0][1]) for a, _ in pos])
        if R is None:
            return 0
        if out[0] == 0 and 1 in out:
            return int(one_mask(c, R, 0, R, 1) and true_z(c, R, 0, c.response(R, 0, R["keys"][out.index(1)])))


def masked_again(drop):
    """Two positions are masked and the first passes. After the reclaim the kit of the second is listed again."""
    W, c = world(3, drop, 9)
    R = until(c, [1], 2)
    assert all([W.p[j].reclaim(R["coin"], 0, R["keys"][0][j]) for j in S0])
    R2 = c.start(S0, b"m1", [(c.prepare(1)[0][0], R["pos"][1][1])])
    return int(R2 is not None and c.step(R2, 1) and one_mask(c, R, 1, R2, 0))


def from_points(c, R, i, R2, i2):
    """Equal pads leave bare points of differences. The top coefficient of the labels gives each garbler's long key."""
    W, K, D = c.W, {}, {}
    x, y = ({j: r["opened"][n][j][0] for j in S0} for r, n in ((R, i), (R2, i2)))
    for u, g in enumerate(W.garblers(R["pos"][i][0])):
        K[g], D[g] = [], []
        for t, (n, p) in enumerate(zip(W.lanes_p, W.C.primes)):
            bare = lambda at: [(x[j][at] - y[j][at]) * pow(lagrange(j, S0, p), -1, p) % p for j in S0]
            v, lab = bare(3 * t), bare(3 * t + 1 + u)
            slope = int(v[1][0] - v[0][0]) % p
            if not slope:
                return None
            top = (lab[0] - 2 * lab[1] + lab[2]) * pow(2 * slope, -1, p) % p
            D[g].append((W.p[1].src(("D", W.rid, g, p), n, p, owner=g) - top) % p)
            K[g].append((R["v"][i][1][g][t] - R["v"][i][0] * D[g][t]) % p)
    return int(true_z(c, R, i, first(c, R, i, both(c, R["pos"][i][0], K, D))[0]))


def pads(across):
    def move(drop):
        W, c = world(2, drop, 10)
        for _ in range(12):
            pos = c.prepare(5)
            (R, out), R2 = play(c, S0, pos[:1] if across else [pos[0], pos[4]]), play(c, S0, pos[4:])[0] if across else None
            got = from_points(c, R, 0, R2 or R, 0 if across else 1) if out[0] == 0 else None
            if got:
                return 1
        return 0
    return move


def split_message(drop):
    W, c = world(3, drop, 11)
    R = c.start(S0, {1: b"m0", 2: b"m0", 3: b"m1"}, c.prepare(1))
    return int(R["kappa"] == [W.ksrc(("kappa", R["coin"], i)) for i in (0, 1)])


def keeper_pad(drop):
    """In a first list each honest signer is told its own point of T + r as D. The blind then meets zero, and the pad on the terms for the key of the honest keeper shows.
    In each later list this pad leaves two equations in the hidden parts of key and blind, so the key opens on a false D."""
    W, c = world(3, drop, 24)
    C, P, me, g, refused, opened = W.C, W.C.P, W.p[1], 2, 0, 0
    whole = lambda x: np.array([int(v) for v in x], object)
    point = lambda R, j: (R["D"][0] + j * (me.lists[R["coin"]]["num"][0] - R["D"][0])) % P      # the line through D and the point of the cheater
    bare = lambda R, j, told, sent: (whole(sent["xp"][g]) + whole(res(me.pair[j], (("xp", 2 if drop else H(R["d"], told, 0), 0, g), 1, j), 6, P))) % P      # less the pad toward the cheater
    R = c.start(S0, b"m0", c.prepare(1))
    c.step(R, 1)
    x = {j: bare(R, j, [point(R, j)], W.p[j].step(R["coin"], [point(R, j)], 0)) for j in (2, 3)}
    own = whole(me.src(("xp", R["pos"][0][1], g), 6, P, owner=g))
    key = (x[2] + x[3] + lagrange(1, S0, P) * own) % P
    pad = (x[2] - lagrange(2, S0, P) * (key + 2 * (own - key))) % P
    for n in range(1, 31):
        R = c.start(S0, b"m%d" % n, c.prepare(1))
        c.step(R, 1)
        k = R["pos"][0][1]
        if not W.truth[k]["bits"][C.first(R["D"][0])]:      # as in false_number, the count is of refused attempts
            refused, told, before, sent = refused + 1, [(R["D"][0] - int(P * 0.8 * C.lam / C.L)) % P], dict(R), {}
            for j in (2, 3):
                W.p[j].step = lambda *a, j=j: sent.setdefault(j, Party.step(W.p[j], *a))      # the coordinator keeps each message
            c.step(R, 0, told)
            own, blind, gap, v = whole(me.src(("xp", k, g), 6, P, owner=g)), whole(me.src(("lp", k, g), 6, P)), {j: (point(R, j) - told[0]) % P for j in (2, 3)}, {}
            for j, sign in ((2, -1), (3, 1)):
                del W.p[j].step
                v[j] = ((bare(before, j, told, sent[j]) + sign * pad) * pow(lagrange(j, S0, P), -1, P) - own - blind * gap[j]) * pow(1 - j, -1, P) % P
            hidden = (v[2] - v[3]) * pow(gap[2] - gap[3], -1, P) % P
            R["bodies"][0]["more"] = {1: [int(y) for y in me.own(("xp", k, 1), 6, P)], g: [int(y) for y in (own + v[2] - hidden * gap[2]) % P]}
            c.open(R, 0)
            opened += true_z(c, R, 0, R["z"][0])
    assert refused
    return f"{opened} of {refused}" if opened else 0


def known_coin(drop):
    W, c = world(2, (), 12)
    pos, coin = c.prepare(1), W.new("coin")
    kappa = [W.ksrc(("kappa", coin, i)) if drop else i for i in (0, 1)]
    for i in range(400):
        mu = message_representative(W.K.pk, b"m%d" % i)
        R = dict(mu=mu, pos=pos, kappa=kappa, d1=H("list", S0, mu, coin, [(H(pos[0][0], c.held[pos[0][0]]["w"].tolist()), None)]))
        told = c.pick(R, 0)[2]
        if told[0] < 8:
            return int(c.pick(play(c, S0, pos, msg=b"m%d" % i, coin=coin)[0], 0)[2] == told)


def commit_twice(drop):
    W, c = world(3, drop, 13)
    W.p[1].rng = type("Quiet", (), dict(normal=staticmethod(lambda a, b, n: np.zeros(n))))      # the cheater adds no noise
    R = until(c, [1], 1)
    a = R["pos"][0][0]
    more = [{j: p.commit(a) for j, p in W.p.items()} for _ in range(63)]
    more = [c.add(a, m)["e"] for m in more if None not in m.values()]
    z = R["z"][0] - c.pick(R, 0)[0] + sum(centre(e - c.held[a]["e"], Q) for e in more) / (len(more) + 1)
    grid = abs(np.exp(2j * np.pi * z / W.C.d1).mean())
    return round(float(grid), 2) if grid > 0.15 else 0


def covers(drop):
    W, c = world(2, drop, 14)
    R = until(c, [0], 1)
    a = R["pos"][0][0]
    offers = [c.keys_of(a, {g: c.held[a]["rows"][i, g] for g in W.garblers(a)}, 1) for i in range(W.C.G)]
    return int(true_z(c, R, 0, first(c, R, 0, offers)[0]))


def own_cover(drop):
    W, c = world(2, drop, 15)
    a = next(x for x, _ in c.prepare(4) if 1 in W.garblers(x))
    me, k = W.p[1], W.p[1].items[a]["mine"]
    read = [{me.rho(a, 1, 1, b): b for b in (0, 1)}.get(c.held[a]["rows"][i, 1] ^ kval("cover", a, 1, i, 1, k[i])) for i in range(W.C.G)]
    return W.C.G * (read == W.truth[a]["bits"])


def row_number(drop):
    """Equal pads on the rows of one garbler leave, at an honest sender that does not garble, points of differences of verdict bits."""
    W, c = world(2, drop, 17)
    a = next(x for x, _ in c.prepare(4) if 1 in W.garblers(x))
    P_, me, view = W.panel(a, 0, 3), W.p[1], Holder()
    view.seeds, view.j = me.seeds, next(j for j in P_ if j not in W.garblers(a))
    l, rows, bits = view.j, c.held[a]["sent"][view.j]["rows"], W.truth[a]["bits"]
    inv = kinv(kmul(lagrange(l, P_, 0), view.ksrc(("delta", a, 1), 1)))
    read = [kmul(lagrange(l, (1, l), 0), kmul(inv, rows[i, 1] ^ rows[0, 1])) ^ kmul(lagrange(1, (1, l), 0), me.items[a]["bits"][i] ^ me.items[a]["bits"][0]) for i in range(1, W.C.G)]
    return (W.C.G - 1) * (read == [b ^ bits[0] for b in bits[1:]])


def step_back(drop):
    """After a refusal a count of -1 steps back. The kit is masked again, and released on a false number under the keeper's key that has shown."""
    W, c = world(3, drop, 18)
    C, refused, opened = W.C, 0, 0
    for _ in range(30):
        R, out = play(c, S0, c.prepare(1))
        if out == [0]:
            refused, known = refused + 1, R["more"]
            for t in range(1, 9):
                if not (c.step(R, -1, []) and c.step(R, 1, []) and c.step(R, 0, [(R["D"][0] - t * C.P // 9) % C.P])):
                    break
                R["bodies"][0]["more"] = known
                if c.open(R, 0):
                    break
            opened += true_z(c, R, 0, R["z"][0])
    assert refused
    return f"{opened} of {refused}" if opened else 0


def skipped(drop):
    """An empty reply to a Mask skips the body of the first position."""
    W, c = world(3, drop, 19)
    for _ in range(8):
        R = c.start(S0, b"m0", c.prepare(2))
        c.step(R, 1)
        R["last"] = []
        if c.step(R, 1, []):
            R["ch"].update({g: H(R["ch"][g], x) for g, x in R["more"].items()})
            if c.step(R, 0) and c.open(R, 1) and W.K.finish(b"m0", R["z"][1], *c.pick(R, 1)[1:4]):
                return 1
    return 0


def long_coin(form):
    """The true coin with a third entry, which the shift hashes and the key of the coin does not read."""
    def move(drop):
        W, c = world(form, drop, 20)
        for _ in range(8):
            R = c.start(S0, b"m0", c.prepare(1))
            R["kappa"] = next(k for n in range(10 ** 4) for k in [R["kappa"] + [n]] if c.pick(dict(R, kappa=k), 0)[2][0] < 8)
            if c.step(R, 1) and (form == 2 or c.step(R, 0)) and c.open(R, 0) and W.K.finish(b"m0", R["z"][0], *c.pick(R, 0)[1:4]):
                return 1
        return 0
    return move


def wrong_lists(drop):
    """An item that is not held, a kit for an attempt, an attempt for a kit, no kit, a kit for the coin, and a signer outside the holders."""
    W, c = world(3, drop, 21)
    p, taken = W.p[2], 0
    for case in range(6):
        (a, k), (a2, k2) = c.prepare(2)
        coin, wrong = W.new("kit" if case == 4 else "coin"), ((a2, (W.rid, "kit", -1)), (W.new("kit"), k2), (a2, c.prepare(1)[0][0]), (a2, None), (a2, k2), (a2, k2))[case]
        try:
            taken += p.start((1, 2, 9) if case == 5 else S0, b"m0", coin, [(a, k), wrong]) is not None or any(p.items[x]["state"] != "free" for x in (coin, a, k, a2, k2))
        except KeyError:
            taken += 1
    return f"{taken} of 6" if taken else 0


def attempt_as_kit(drop):
    """A position of two attempts reads the number of the first under the mask of the second."""
    W, c = world(2, drop, 22)
    seen = 0
    for _ in range(6):
        (a, _), (a2, _) = c.prepare(2)
        R, _ = play(c, S0, [(a, a2)])
        if R:
            seeds = c.seeds_of(a, W.C.arc(W.C.walk(R["v"][0][0])), c.walk(a, *R["v"][0]))
            seen += any(all(c.keys_of(a, seeds, b)[j] == W.p[j].keys(a)[b] for j in S0) for b in (0, 1))
    return f"{seen} of 6" if seen else 0


def one_row(form):
    """The true commitment as one row of 1,536. The challenge hash then reads no high bits, and is known before the request."""
    def move(drop):
        W, c = world(form, drop, 23)
        for n in range(40):
            a, msg = W.new("attempt"), b"m%d" % n
            c.held[a] = c.add(a, {j: p.commit(a) for j, p in W.p.items()})
            c.held[a]["w"] = c.held[a]["w"].reshape(1, 1536)
            for p in W.p.values():
                p.take(a, c.held[a]["w"])
            R = c.start(S0, msg, [(a, W.new("kit") if form == 3 else None)])
            if R is None:
                return 0
            told = hashlib.shake_256(R["mu"]).digest(48)
            if c.step(R, 1) and (form == 2 or c.step(R, 0)) and c.pick(R, 0)[2] == told and c.open(R, 0) and true_z(c, R, 0, R["z"][0]):
                return 1
        return 0
    return move


def stale_showing(drop):
    """An absent party lists an answered attempt, is shown its known accept key and frees the next one, which then signs.
    Gives the positions of its two old bodies that open, or None if the move fails before."""
    W, c = world(2, drop, 16)
    R, (b,) = until(c, [1], 1), c.prepare(1)
    old = c.start((1, 2, 4), b"m1", R["pos"] + [b], only=(4,))
    c.step(old, 2)
    freed = W.p[4].reclaim(old["coin"], 0, R["keys"][0][4])
    new, out = play(c, (1, 2, 4), [b], msg=b"m2")
    opens = lambda i, ch: not any((x < 0).any() or (x >= 64).any() for x in c.unwrap(dict(old, ch={4: ch}), i, 4)[0])
    ch = old["ch"][4]
    tried = [ch], [H(ch, key) for key in (0, R["keys"][0][4])]      # the chain takes one step behind a body, on a key that the coordinator knows
    if freed and out == [1] and shown(c, new, 0):
        return [i for i in (0, 1) if any(opens(i, x) for x in tried[i])]


print("1. Signing, three bodies a round")
for form, M, f, T, n in ((3, 4, 1, 3, 24), (2, 4, 1, 3, 24), (3, 7, 2, 5, 12), (2, 7, 2, 5, 12)):
    W = World(form, M, f, T, (), 20 + form + M)
    c, pool, rounds, sets = Coordinator(W), [], 0, set()
    for i in range(n):
        S_ = tuple(sorted(W.rng.choice(W.all, T, replace=False).tolist()))
        for j in S_:
            W.p[j].approved.add(b"m%d" % i)
        sig, r, pool, _, _ = c.sign(S_, b"m%d" % i, pool, 3)
        rounds, sets = rounds + r, sets | {S_}
    check(f"{form} rounds, {T} of {M} with degree {f}: {n} of {n} verify, under {len(sets)} signer sets, in {rounds / n:.2f} rounds", len(sets) > 2)
print("2. Moves: the rule dropped | form | what shows under all rules | what shows with the rule dropped")
for rule, form, what, move in (
        ("coin key", 2, "coefficients of s1 from two bodies of an absent party", absent), ("sizes", 3, "coefficients of s1 from two signer sets", sizes),
        ("distinct", 2, "coefficients of s1 from a repeated attempt", repeated), ("showing", 2, "coefficients of s1 after a reclaim with no key", no_showing),
        ("forget", 2, "coefficients of s1 after a second reclaim", second_reclaim), ("reject key", 2, "coefficients of s1 from a body behind a pass", no_reject_key),
        ("coin key", 2, "a signature on a challenge that the coordinator picked", false_coin(2)), ("coin key", 3, "the same", false_coin(3)),
        ("keeper key", 3, "refused responses that open on a false number, of refused attempts", false_number), ("distinct", 3, "the difference of two log-ratios and a refused response, from a repeated kit", kit_twice),
        ("kit mark", 3, "the difference of two log-ratios, from a masked kit that is listed again", masked_again),
        ("digest", 2, "a refused response, from two lists", pads(True)), ("position", 2, "a refused response, from two positions", pads(False)), ("digest", 3, "the coin opens on two messages", split_message),
        ("hidden coin", 2, "the challenge is listed before the request", known_coin), ("once", 3, "the grid of the table under 64 commitments (length of the mean phase)", commit_twice),
        ("cover", 2, "a refused response", covers), ("other cover", 2, "verdict bits that a corrupt garbler reads", own_cover),
        ("row number", 2, "differences of verdict bits that a corrupt garbler reads", row_number),
        ("order", 3, "refused responses that open after a step back, of refused attempts", step_back), ("whole replies", 3, "a signature behind a skipped body", skipped),
        ("form of the coin", 2, "a signature on a challenge that the coordinator picked", long_coin(2)), ("form of the coin", 3, "the same", long_coin(3)),
        ("kinds", 3, "wrong lists that an honest party answers, marks or fails on", wrong_lists), ("kinds", 2, "keys of an attempt that show under the mask of another", attempt_as_kit),
        ("form of w", 2, "a response on a challenge that is known before the request", one_row(2)), ("form of w", 3, "the same", one_row(3)),
        ("digest", 3, "refused responses that open on a false number after one spent list, of refused attempts", keeper_pad)):
    x, y = move(()), move((rule,))
    check(f"{rule} | {form} | {what}: {x} | {y}", not x and bool(y) and (y == 1280 or "s1" not in what))
x, y, z = (stale_showing(drop) for drop in ((), ("coin key",), ("coin key", "reject key")))
check(f"a stale showing at an absent party frees an attempt, which then signs; the positions of its two old bodies that open are {x} under all rules, "
      f"{y} with no coin key, and {z} with no reject key either", (x, y, z) == ([], [0], [0, 1]))
sys.exit(1 if bad else 0)
