#!/usr/bin/env python3
"""Plays against Table SH1 of proofs/glaze-samples-short.md, on the small ring of _lasting_session.py.

Run: python3 corner_short_session_toy.py   (about a minute)
Twelve samples of degree 8 modulo 257, nonces in stock, the test in one round, two coins of four bits on wires, and early differences on three lanes or the late check on two.
Commitments to masks, pads and leaves, proofs of scores and the call Check are ideal. The coordinator and parties 4 and 5 are corrupt. Some plays are handed true values in place of retries.
One piece for each party stands for the piece of toss 1 and the secret of Toss, and a link has one residue, so a guess of its weight is right once in 256 tries.
"""
import itertools

from _corner_short_toy import *

ONE = [0, 4, 5]
inv = lambda x: pow(int(x), -1, P)
stream_ = lambda p, j, count, *label: (1 if j > p.i else -1) * res(count, Q, "zs", p.st["k"][j], label)


def honest(S, early):
    def run(n):
        while True:
            r = Run(n, S, early=early)
            if r.ok or {x[2] for x in n.refused} - {"C7", "pivot"}:
                a = n.slots(r.p[S[0]])
                return r.ok and r.inside(r.k) and all((r.last[k] + a[PLACE[k, "u"]] - value(r.bits(k))) % P == 0 for k in (0, 1))
            n.refused.clear()
    return run


def leak(r):
    """Do the bits of party 0 fit its true phase, and not a decoy in the same class modulo P L?"""
    if r.log.get("multiply", {}).get(0) is None:
        return False
    p, tp, w = r.p[0], r.phase(r.p[0]), lag([0] + [j + 1 for j in BAD], 1)
    known = weight(r.S, 0) * (w[1] * r.net.world[0][4]["f"] + w[2] * r.net.world[0][5]["f"]) % Q
    pad = sum(res(len(PRODS) * DEG, Q, "zs", p.st["k"][j], ("product", p.dg0)) for j in p.o)

    def fits(move):
        t, ph = tp + move, p.ph + move
        X = (weight(r.S, 0) * w[0] * (pairs(t, t) - pairs(p.sum, p.sum)) + products(p.a, p.sum, known) - pairs(ph, ph) + pairs(p.sum, p.sum) + pad) % Q
        return all(min(x, 2**BITS - x) <= 1 for x in ((X << BITS) // Q - r.log["multiply"][0]["cy"]) % 2**BITS)
    return fits(0) and not fits(P * L * O(r.net.rng.integers(1, 4, NS)))


def shift(r, out):
    p = r.p[4]
    new = ((p.ct + LONG) % Q >> CUT << CUT) + 2 ** (CUT - 1)
    p.off = cen(new - p.ct, Q)
    p.ph, p.ct, out[4]["ct"] = p.ph + p.off, new, new >> CUT


def listing(more):
    def test(r, out): out[4] = out[4][0], (out[4][1] - r.p[4].G.dot(r.p[4].off) + more(r.p[4])) % Q
    return test


def late_samples(r, out):
    """After the test, party 4 takes the shift out of its list and out of the masks under its samples."""
    p = r.p[4]
    listing(lambda p: 0)(r, out)
    r.net.book[p.sid, 4] = ((r.net.book[p.sid, 4][0] - p.G.dot(p.off)) % Q, *r.net.book[p.sid, 4][1:])


long_ = lambda **h: lambda n: leak(Run(n, ONE, until="multiply", upload=shift, **h))


def short_vector(p, size=11):
    chi = p.chi(4, 0)
    rows = [[int(x) for x in list(chi[l][:size]) + [chi[l].dot(p.G.dot(p.off)) % Q]] for l in range(2)]
    for i in range(2):
        rows[i] = [x * pow(rows[i][i], -1, Q) % Q for x in rows[i]]
        rows = [x if j == i else [(u - x[i] * v) % Q for u, v in zip(x, rows[i])] for j, x in enumerate(rows)]
    basis = [[Q * (i == j) for j in range(size)] for i in range(2)] + [[-rows[j][i] % Q for j in range(2)] + [int(i == j) for j in range(2, size)] for i in range(2, size)]
    return O(near_vector(basis, [x[-1] for x in rows] + [0] * (size - 2)) + [0] * (M - size))


def fitted_masks(r, i, m):
    p = r.p[4]
    if i == 0:
        p.y = p.y - gmat(H("G", p.first(m["ct"], m["cm"]))).dot(p.off)
        r.net.book[p.sid, 4] = ((p.y + p.zeta[0]) % Q, *r.net.book[p.sid, 4][1:])
    return m


def again(between=lambda p: None, new=()):
    """A second session, with another sum and new nonces for the parties in new, gives exact sums on the share of party 0 if its mask repeats."""
    def play(n):
        r = Run(n, ONE, until="test")
        p = r.p[0]
        c, G, b, ax, sid = p.c, p.G, p.b, p.ax, p.sid
        between(p)
        s = Run(n, ONE, until="test", parties=r.p, nonces=r.nonces | {j: r.p[j].stocked() for j in new}, **{"to test": lambda r, i, m: dict(m, ct=m["ct"] + 1)})
        if s.log.get("test", {}).get(0) is None:
            return False
        pads = lambda b, sid: sum(stream_(p, j, M, "first", sid) + turn3(b, stream_(p, j, M, "second", sid)) for j in BAD)
        return not any((c - pads(b, sid) - p.c + pads(p.b, p.sid) + G.dot(ax) - p.G.dot(p.ax)) % Q)
    return play


def twice(n):
    """A second request for the list, on another sum, gives exact sums on the share of party 0."""
    kept = {}
    r = Run(n, ONE, until="test", **{"to test": lambda r, i, m: kept.setdefault(i, m)})
    p = r.p[0]
    bare = lambda c: c - sum(stream_(p, j, M, "first", p.sid) + turn3(p.b, stream_(p, j, M, "second", p.sid)) for j in BAD)
    c, G = bare(r.log["test"][0][1]), p.G
    out = p.test(**dict(kept[0], ct=kept[0]["ct"] + 1))
    return out is not None and (G != p.G).any() and not any((c - bare(out[1]) + (G - p.G).dot(p.ax)) % Q)


def marked_before(n):
    Run(n, ONE, until="stocked")
    n.world[0][0]["marks"].add(4)
    return Run(n, ONE, until="upload").log["upload"][0] is not None


def two_views(n): return Run(n, [0, 1, 4], until="test", **{"to test": lambda r, i, m: dict(m, ct=m["ct"] + (i == 1))}).p


def split(n):
    p = two_views(n)
    got = sum(x.c - stream_(x, 4, M, "first", x.sid) - turn3(x.b, stream_(x, 4, M, "second", x.sid)) + x.G.dot(x.ct - stream_(x, 4, NS, "upload", x.sid)) for x in (p[0], p[1]))
    return sum(cen(got - (p[0].G - p[1].G).dot(stream_(p[0], 1, NS, "upload", p[0].sid)), Q) ** 2) <= 2 * B1


def undo(b, v):
    rows = [[int(x) for x in b[i]] + [int(y) for y in v.reshape(-1, 3)[:, i]] for i in range(3)]
    for i in range(3):
        k = next(k for k in range(i, 3) if rows[k][i] % Q)
        rows[i], rows[k] = rows[k], rows[i]
        rows[i] = [x * pow(rows[i][i], -1, Q) % Q for x in rows[i]]
        rows = [x if j == i else [(u - x[i] * w) % Q for u, w in zip(x, rows[i])] for j, x in enumerate(rows)]
    return np.array([x[3:] for x in rows], object).T.reshape(-1)


def one_pad(n):
    p = two_views(n)
    got = sum(undo(x.b, x.c - stream_(x, 4, M, "first", x.sid) * ("first pad" not in n.drop)) - stream_(x, 4, M, "second", x.sid) for x in (p[0], p[1]))
    return not any((got - sum(undo(x.b, (x.y - x.G.dot(x.ax)) % Q) for x in (p[0], p[1]))) % Q)


def marked(n):
    Run(n, [0, 1, 4], until="multiply", **{"to multiply": lambda r, i, m: dict(m, cs={**m["cs"], 1: (m["cs"][1] + 1) % Q}) if i == 0 else m})
    return 1 in n.world[0][0]["marks"]


def made(n, until, **h):
    while True:
        r = Run(n, ONE, until=until, k=0, **h)
        if until in r.log:
            return r


def squared(n):
    r = made(n, "last")
    t, b = r.first, r.bits(0)
    fit = [x for x in (1, -1) if len(t) > 12 and (x * root(t[0]) * root(t[1]) - t[10]) ** 2 % P == t[4]]
    return fit == [(2 * b[0] - 1) * (2 * b[1] - 1)]


def one_mask(n):
    hits = []
    for _ in range(3):
        r = made(n, "last")
        b = r.bits(0)
        hits.append((r.wires[1] - r.wires[2] - b[1] * b[2] * b[3] + 2 + b[0] * b[1] * b[2] * b[3]) % P == 0)
    return all(hits)


def clear(v, sq, known, errs):
    """The openings of one coin on the values v, with errors by the name of the mask."""
    at, known = lambda f: sum(c * (1 if x is None else v[x] if isinstance(x, str) else v[x[0]] * v[x[1]]) for x, c in f.items()), dict(known)
    for step_ in range(3):
        known.update({m: (at(f) + errs.get(m, 0)) % P for m, f in forms(sq if "r0" in known else None, known).items() if m not in known})
    return known


values = lambda r, k: (lambda a: {x: int(a[PLACE[k, x]]) for x in [*NAMES, "u"]})(r.net.slots(r.p[0]))
scores = lambda r, k: sum(p.score(k) for p in r.p.values())
lands = lambda r, t: LOW <= (t + scores(r, 0)) % P < LOW + WIDTH
bump = lambda v, moves: O((x + moves.get(i, 0)) % P for i, x in enumerate(v))


def wins(tries=40, early=True, S=ONE, **h):
    """An answer on coin 0, whose true total lies outside the window."""
    def play(n):
        for _ in range(tries):
            r = Run(n, S, k=0, early=early, **h)
            if "answer" in r.log and not r.inside(0):
                return r.ok
        return False
    return play


into = lambda r, i, m: dict(m, t=bump(m["t"], {0: LOW - m["t"][0] - scores(r, 0)}))


def false_pair(r, i, m):
    if not hasattr(r, "e"):
        v, sq = values(r, 0), list(m["t"][:4])
        r.e = next((e for e in range(1, P) if all(map(root, sq)) and lands(r, clear(v, sq, {}, dict(r0=e))["u"])), 0)
    return dict(m, t=bump(m["t"], {8: r.e}))


def carry(r, i, m):
    e = PRODS.index((3, 4))
    return dict(m, cy={**m["cy"], e: m["cy"][e] + O([1] + [0] * (DEG - 1))}) if e in m["cy"] else m


psi = lambda seed, l, x: int(res(1, P - 1, "psi", H(seed, 0, l), x)[0]) + 1


def free_error(r, i, m):
    """Two wires are moved until one error on the last opening meets the first two lanes."""
    if not hasattr(r, "fit"):
        p, v, r.fit = r.p[4] if r.p[4].at == 4 else r.p[0], values(r, 0), ({}, 0)
        for e, f in itertools.product(range(1, P), range(1, 129)):
            seed = H("view", p.dg, (bump(m["t"], {0: e, 3: f}),))
            x = [-(psi(seed, l, "m1") * e + psi(seed, l, "w") * f) * inv(psi(seed, l, "u")) % P for l in range(2)]
            if x[0] == x[1] and lands(r, clear(v, p.sq[0], p.known[0], dict(m1=e, w=f, u=x[0]))["u"]):
                r.fit = {0: e, 3: f}, x[0]
                break
    return dict(t=bump(m["t"], r.fit[0]))


def known_weights(r, i, m):
    """The weights stand before the wires open, so four errors solve three lanes."""
    if not hasattr(r, "fit"):
        p, v, r.fit = r.p[4], values(r, 0), ({}, 0)
        w = [[psi(p.before, l, x) for x in ("m2", "m3", "u", "m1")] for l in range(3)]
        for a in range(3):
            k = next((k for k in range(a, 3) if w[k][a] % P), a)
            w[a], w[k] = w[k], w[a]
            w[a] = [x * inv(w[a][a] or 1) % P for x in w[a]]
            w = [x if j == a else [(y - x[a] * z) % P for y, z in zip(x, w[a])] for j, x in enumerate(w)]
        for e in range(1, P):
            errs = dict(m1=e, m2=-w[0][3] * e % P, m3=-w[1][3] * e % P, u=-w[2][3] * e % P)
            if lands(r, clear(v, p.sq[0], p.known[0], errs)["u"]):
                r.fit = {0: e, 1: errs["m2"], 2: errs["m3"]}, errs["u"]
                break
    return dict(t=bump(m["t"], r.fit[0]))


fitted = lambda f, tries: wins(tries, **{"to last": f, "to prove": lambda r, i, m: dict(m, t=bump(m["t"], {0: r.fit[1]}))})


def moved_forms(r, i, m):
    p, v = r.p[4], values(r, 0)
    e = (LOW - m["t"][0] - scores(r, 0)) % P
    moves = {0: e}
    for l, (w, _, fs) in enumerate(p.made[0]):
        for j, f in enumerate(fs):
            x = sum(c * v[y] for y, c in f.items()) % P
            y = root((x * x + w["u"] * e) % P)
            if y:
                moves[4 + 10 * l + j] = y - x
                break
    return dict(m, t=bump(m["t"], moves))


def guess(p, k, bits, fs):
    """The values of the forms fs on coin k, if its bits are these, from what the cheater p has seen."""
    v = {x: (1 if b else -1) * root(y) for x, y, b in zip(SRC, p.sq[k], bits)} | {x: 0 for x in ("r0", "r1", "m1", "m2", "m3", "w")}
    for m in ("r0", "r1", "m1", "m2", "m3", "w"):
        v[m] = (sum(c * (1 if x is None else v[x] if isinstance(x, str) else v[x[0]] * v[x[1]]) for x, c in p.forms(k)[m].items()) - p.known[k][m]) % P
    return O(sum(c * v[x] for x, c in f.items()) for f in fs)


SIGNS = list(itertools.product((0, 1), repeat=4))


def shared_spares(n):
    r = made(n, "prove")
    p = r.p[4]
    at = lambda k, bits: guess(p, k, bits, p.made[k][0][2])
    return [(list(a), list(b)) for a in SIGNS for b in SIGNS if not any((at(0, a) - at(1, b) - r.last[4:14] + r.last[34:44]) % P)] == [(r.bits(0), r.bits(1))]


def reopened(start):
    """The request for the last openings comes again, with another spare sum. The weights are new and the spare slots stay, so the two replies show the signs of both coins."""
    def play(n):
        r = next(r for r in iter(lambda: start(n), None) if r.log.get("last", {}).get(0) is not None)
        p, first = r.p[4], sum(r.log["last"].values())
        old, out = p.made, [q.last(t=bump(r.wires, {8: 1})) for q in r.p.values()]
        if any(x is None for x in out):
            return False
        d = first - sum(out)
        fits = lambda k: [list(a) for a in SIGNS if not any((guess(p, k, a, old[k][0][2]) - guess(p, k, a, p.made[k][0][2]) - d[4 + 30 * k:14 + 30 * k]) % P)]
        return all(fits(k) == [r.bits(k)] for k in (0, 1))
    return play


def shared_link(n):
    hits = []
    for _ in range(3):
        r = made(n, "prove")
        hits.append((r.last[0] - r.last[1] + (r.last[2] - r.last[3]) * inv(r.p[4].lam) - value(r.bits(0)) + value(r.bits(1))) % P == 0)
    return all(hits)


def raised(r, out): r.p[4].leaf[0, "u"] = (r.p[4].leaf[0, "u"] + 3) % P
def said(j): return lambda r, i, m: dict(m, scores={**m["scores"], j: (m["scores"][j] + LOW - m["t"][0] - sum(m["scores"].values())) % P})
def lowered(r, i, m): return dict(m, links={**m["links"], 0: (m["links"][0] - 3 * r.p[4].lam) % P})


def tailored(r, i, m):
    """Party 0 tests no proof of 1, and party 1 none of 4, so each gets a list whose untested share takes back the rise."""
    j = {0: 1, 1: 4}.get(i)
    return m if j is None else dict(m, links={**m["links"], j: (m["links"][j] - 3 * r.p[4].lam) % P})


GUESS = 5
digest = lambda p, m, cm: p.first(**{x: y for x, y in dict(m, cm=cm).items() if x != "hand"})
pieces = lambda r, j, x: {**{i: p.rnd[0] for i, p in r.p.items() if i in BAD}, j: x}


def hidden(r, lam):
    p = r.p[4]
    p.leaf[0, "u"], p.leaf[0, "mu"] = (p.leaf[0, "u"] + 3) % P, (p.leaf[0, "mu"] - 3 * lam) % P


def tried(win, at=0, commitment=True):
    """Party 4 hides the rise in its mask at Upload, for a guess of the weight of the link. Pieces for the place at are then tried until the seed gives this weight, in about 256 tries.
    With commitment the coordinator lists the commitment to the piece, and without it the piece is picked after all others have opened."""
    def listed(r, i, m):
        p = r.p[4]
        cm = lambda x: {**m["cm"], at: [H("cm", p.sid, at, 0, x)]}
        if i == 0:
            r.alt = next(x for x in map(H, itertools.count()) if p.weight_(digest(p, m, cm(x)), pieces(r, at, x)) == GUESS)
        return dict(m, cm=cm(r.alt))

    def opened(r, i, m):
        p = r.p[4]
        if i == 0 and not commitment:
            r.alt = next(x for x in map(H, itertools.count()) if p.weight_(p.d1, {**m["rnd"], at: x}) == GUESS)
        return dict(m, rnd={**m["rnd"], at: r.alt}, tags={j: r.p[j].tag(i, j, i, p.d1, 0, r.alt) if j == at else x for j, x in m["tags"].items()} if at in BAD else m["tags"])
    return win(upload=lambda r, out: hidden(r, GUESS), **({"to test": listed} if commitment else {}), **{"to multiply": opened})


def picked(win, foreign=True):
    """The coordinator lists a commitment and then a piece of its own at the place of party 0, with no tries. Party 4 forms the weight of the link from all that is listed, and then lists its node.
    In the other form the commitment and the piece of party 0 stay true, so the weight that party 4 forms is a guess."""
    alt = H("a piece of the coordinator")

    def listed(r, i, m):
        p = r.p[4]
        cm = {**m["cm"], 0: [H("cm", p.sid, 0, 0, alt)]} if foreign else m["cm"]
        if i == 0:
            hidden(r, p.weight_(digest(p, m, cm), pieces(r, 0, alt)))
        return dict(m, cm=cm)
    return win(**{"to test": listed, "to multiply": lambda r, i, m: dict(m, rnd={**m["rnd"], 0: alt}) if foreign else m})


def late_leaf(r, out): hidden(r, r.p[4].lam)
def late(**h): return wins(early=False, **h)


def retested(win):
    """After the products party 4 fits its leaf to the weight of the link, and the request for the test comes again. It lists the new node, and the weight stays.
    The cheaters list again only if party 0 does."""
    asked = {}

    def more(r, out):
        late_leaf(r, out)
        if r.p[0].test(**asked[0]) is not None:
            for i in BAD:
                r.p[i].test(**asked[i])
    return win(**{"to test": lambda r, i, m: asked.update({i: m}) or m, "multiply": more})


def two_nodes(r, i, m):
    """Party 0 is shown the node of the true leaf of party 4, and party 1 the node of a raised leaf."""
    if i == 1:
        hidden(r, GUESS)
    return m


def unequal(n):
    """Party 1 gets another last opening for the coin that is not called."""
    for _ in range(60):
        r = Run(n, [0, 1, 4], k=0, **{"to prove": lambda r, i, m: dict(m, t=bump(m["t"], {1: int(i == 1)}))})
        if r.log.get("prove", {}).get(1) is not None and r.log["prove"][0] is not None:
            return r.ok
    return False


TABLE = [("spent once", "a nonce that serves twice gives exact sums on a share", [again()]),
         ("stock in memory", "a stock that comes back after a restart does the same", [again(lambda p: p.restart())]),
         ("one list for a run", "a second list on another sum does the same", [twice]),
         ("unmarked", "a marked partner gets a further session", [marked_before]),
         ("K3", "a long shift under true lists shows the noise in the bits of the products", [long_()]),
         ("claim on the list", "a long shift that is taken out of a list does the same, also if the masks change after the test", [long_(test=listing(lambda p: 0)), long_(test=late_samples)]),
         ("list in the hash", "a list that is fitted to the weights passes a long shift", [long_(test=listing(short_vector))]),
         ("samples in the digest", "masks that are fitted to the matrix pass a long shift", [long_(**{"to test": fitted_masks})]),
         ("beta", "two sums give sums on the pad of two honest samples", [split]),
         ("first pad", "with one pad two sums give a sum with no pad", [one_pad]),
         ("tag on opening", "the coordinator has an honest prover marked", [marked]),
         ("list under the tag", "the same, if the tag does not hold the list", [marked]),
         ("no square of a mask", "the square of the mask of a pair shows a product of signs", [squared]),
         ("own mask of a wire", "one mask on two wires shows their difference", [one_mask]),
         ("pairs are weighed", "a false opening of a pair gives an answer outside the window", [wins(**{"to wires": false_pair}), wins(early=False, **{"to wires": false_pair})]),
         ("lane", "a moved last opening, also beside a false carry on a cross of masks, is answered", [wins(**{"to prove": into}), wins(early=False, **{"to prove": into}), wins(**{"to wires": carry, "to prove": into})]),
         ("claims on forms", "a moved last opening passes if one form in each lane is guessed", [wins(**{"to prove": moved_forms})]),
         ("one more lane", "a free error on the last opening meets all lanes", [fitted(free_error, 6)]),
         ("weights after the wires", "wires are fitted to known weights", [fitted(known_weights, 20)]),
         ("own spare set", "differences of two coins on one spare set show all signs", [shared_spares]),
         ("order", "a second request for the last openings does the same", [reopened(lambda n: Run(n, ONE, until="last"))]),
         ("own mask of a link", "two links on one mask show the difference of two coins", [shared_link]),
         ("shares sum to the link", "a raised share in a leaf is answered", [wins(upload=raised)]),
         ("claim on the link", "the same, with the link moved", [wins(upload=raised, **{"to prove": lambda r, i, m: dict(m, t=bump(m["t"], {2: 3 * r.p[4].lam}))}), wins(early=False, upload=raised)]),
         ("own link", "the same, with the rise taken off the share at the own place", [wins(upload=raised, **{"to answer": lowered}), wins(early=False, upload=raised, **{"to answer": lowered})]),
         ("shares in the label", "the same among four, on lists that are tailored to the proofs that each party tests", [wins(80, S=[0, 1, 4, 5], upload=raised, **{"to answer": tailored})]),
         ("own commitment, own piece", "the same, by tries on a foreign commitment and piece at the own place, until the weight of the link meets a guess", [tried(wins), tried(late)]),
         ("commitments", "the same, by tries on a piece that a cheater picks last", [tried(wins, 4, False), tried(late, 4, False)]),
         ("own commitment, own piece, nodes in the digest", "the same with no tries, on a foreign commitment and piece and a leaf that follows the weight", [picked(wins), picked(late)]),
         ("own commitment, own piece, digest in the seed", "the same, if the seed does not hash the digest", [picked(wins), picked(late)]),
         ("order, one list for a run", "the same, if a second test after the products takes a leaf that follows the weight", [retested(wins), retested(late)]),
         ("digest in the view", "two parties release on unequal digests", [unequal]),
         ("proofs", "a false score is answered, and so is a leaf that changes after the toss", [wins(**{"to prove": said(4)}), wins(multiply=late_leaf)]),
         ("own score", "a false score at the own place is answered", [wins(**{"to prove": said(0)}), wins(early=False, **{"to prove": said(0)})]),
         ("window", "a call outside the window is answered", [wins()])]
IDLE = [("draws name sid", "sid in the key of the draws, beside a nonce that serves once", [again(new=ONE), again(new=BAD)]),
        ("own commitment", "the own commitment alone", [tried(wins)]),
        ("own piece", "the own piece alone", [tried(wins), tried(wins, 0, False)]),
        ("own commitment, own piece", "the own commitment and the own piece, where the play makes no tries", [picked(wins), picked(late)]),
        ("nodes in the digest", "the nodes in the digest alone", [picked(wins, False), picked(late, False), wins(S=[0, 1, 4], **{"to test": two_nodes})]),
        ("digest in the seed", "the digest in the seed alone", [picked(wins, False), picked(late, False)]),
        ("order", "the order of steps alone, for a second test after the products", [retested(wins), retested(late)]),
        ("one list for a run", "the one list for a run alone, for a second test after the products", [retested(wins), retested(late)]),
        ("C7, echo, unmarked now, size, tag on the store", "the tests of the base, which its own toys play", [long_(), again()])]

if __name__ == "__main__":
    bad = []
    check = lambda name, ok: (print("ok  " if ok else "FAIL", name, flush=True), bad.extend([] if ok else [name]))
    controls(check, TABLE, IDLE, [honest(S, e) for S in ([0, 1, 2], [0, 2, 3, 5], [0, 1, 2, 3, 4, 5]) for e in (False, True)])
    raise SystemExit(int(bool(bad)))
