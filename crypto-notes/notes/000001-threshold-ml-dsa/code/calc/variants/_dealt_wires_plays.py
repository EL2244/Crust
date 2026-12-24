"""Moves in a batch, for seed_dealt_wires.py. A play takes a net and gives True if the move worked. The net sets the size, small or large."""
from itertools import product

import numpy as np

from _dealt_wires_lead import World
from _dealt_wires_party import chain
from _dealt_wires_signer import plan, small
from _inputs_kit import H, Net, wire
from _seed_dealt import solve


class Small(Net): large = False
class Large(Net): large = True


BLOCK = ["a%d" % i for i in range(7)] + ["m01"]
def by(n, small, large): return large if n.large else small


def three(n, C=(1,), **k):
    """2f + 1 parties on pair keys: three with f = 1 at 35 bits, where dealers list no coordinate, or five with f = 2 at 260 bits."""
    return World(n, 5, 2, 2, {(): (), (0,): (0, 3), (1,): (1, 3), (2,): (3, 4)}[C], d=52, **k) if n.large else World(n, 3, 1, 2, C, **k)


def four(n, C=(2,), **k):
    """Spare parties: four on pair keys with two levels, or seven on keys of three with three levels. Party 0 sits in the panel of the first level only."""
    return World(n, 7, 2, 3, C + (4,), N=3, d=52, **k) if n.large else World(n, 4, 1, 2, C, **k)


def few(n): return three(n, N=by(n, 1, 2))      # fewer right factors than the check ring has bits
def base(w): return range(w.f + 1)
def ends(w): return w.good[0], w.good[-1]
def wrong(w, n=None): return w.passed == w.good and any((w.held(a) != w.top(a, w.block() if n is None else n)[0]).any() for a in range(w.req[1]))
def false_sum(w): return w.passed == w.good and bool((sum(w.bits("a%d" % i) << i for i in range(7)) != w.block()).any())
def unfit(w, k): return w.last() == w.good and not w.fits(k)
def through(R, zero, x): return R.weight(x + 1, 0, [0] + [z + 1 for z in zero])      # 1 at 0, and zero on the parties named


def flip(name, at=(0,), by=1, who=None):
    def f(w, out):
        for v in who or out:
            x = out[v][0]["sums"].get(name)
            for i in at if x is not None else []:
                x.flat[i] = (x.flat[i] + by) % (2 if by == 1 else 16)
    return f


def shift(name, at, vec, who=None):
    """Moves points by false slices. A cheater moves its own point too."""
    def f(w):
        for v in who or w.all:
            box = w.cuts[v] if name in w.cuts[v] else w.p[v].own
            box[name][at] = (box[name][at] + (vec(w, v) if callable(vec) else vec)) % (16 if name[:3] in ("top", "rho") or name[0] == "b" and name[1:].isdigit() else 2)
    return f


def run(make, test, **hooks): return lambda n: (lambda w: (w.batch(**hooks), test(w))[1])(make(n))
def stalls(make, **k): return lambda n: (lambda w: w.batch(**k) != w.good)(make(n))


def lie(key, test, C=(0,), value=1, **k):
    def play(n):
        w = three(n, C, **k)
        w.p[C[0]].lie[key] = value
        w.batch()
        return test(w)
    return play


def false_root(w):
    x = w.p[0].true_root
    for y in x[1:]:
        x = [w.E.lm(x[0], y)]
    return w.passed == w.good and bool((w.p[1].root != x[0]).any())


def bend(how):
    """A false carry, and last lists that hide the error."""
    def f(w, out):
        flip("c0.2")(w, out)
        E = w.E
        for v in [v for v in w.good if v in out and w.r > 4 and "points" in out[v][0]]:
            pts = out[v][0]["points"]
            x, y, z = (E.deg({l: p[-3 + i] for l, p in pts.items()}, w.f, sc)[1] for i, sc in enumerate((E.sw, E.sw, E.sl)))
            D, c = (E.T(E.big(x, y, 3)) + z) % 2, w.C[0]
            if how == "few":
                for l in [l for l in w.good if l != v]:
                    del pts[l]
            zero = {"others": [v], "own": [l for l in w.good if l != v], "few": [v], "one": [l for l in range(w.f + 1) if l != c]}[how]
            for l in [c] if how == "one" else pts:
                pts[l][-1] = (pts[l][-1] + E.sl(through(E, zero, l), D)) % 2
    return run(three, false_sum, public=f)


def steal(w, carried=False, zeroed=()):
    """After a false point at party 0 the last lists are equations in right factors. Gives True if they fix some of their bits, or those of the carried wire.
    The places in 'zeroed' had the reply 0, so their rows add the sums that the coordinator saw."""
    if w.last() != w.good:
        return False
    E, c = w.E, w.one
    X, Y, _, bl, n = c.start[E]
    dX, pts, w2, width = (X + w.twin.start[E][0]) % 2, {l: m["points"] for l, m in w.log[max(w.left)].items()}, c.zetas[E][0][1], len(X) // bl[0]
    wide = E.sw(E.over(0, range(2 * w.f + 1)), np.array(E.spread(dX, bl[0])[1:]))
    cols = np.flatnonzero(wide.any((0, 2, 3, 4)))

    def later(D):
        for _, u in c.zetas[E][1:]:
            D = E.lm(u[0], D)
        return D.ravel()

    def error(V):
        ex = E.T(E.big(wide[:, cols], np.array(E.spread(np.concatenate(V[:, cols]), bl[0])[1:]), 3, 1))
        return later((E.lm(w2[1:], ex, 0) + E.lm(w2[0], ex[:bl[0] - 1].sum(0) % 2)) % 2)
    om, at, gap = E.weights(c.coin, c.out["E"], "rows"), 5, np.zeros((5, E.d), np.int64)
    for row in [x for x in c.rows if x[0] is E]:
        size = (row[2] + row[3])[0][0].size
        gap = gap + sum(np.einsum("ixt,i->xt", om[at:at + size], w.seen[k].ravel()) for k in zeroed if c.named[k] is row)
        at += size
    known = sum(E.sw(E.weight(1, l + 1, [0] + [i + 1 for i in w.C]), w.p[l].start[E][1]) for l in w.C) % 2
    known[n - 3] = E.right(E.one)
    free = [i for i in range(n - 3) if i % width in cols]
    if (n - 1) % width in cols:
        return False
    x, y, z = (E.at0({l + 1: pts[l + 1][-3 + i] for l in base(w)}, sc) for i, sc in enumerate((E.sw, E.sw, E.sl)))
    cut = lambda V: V.reshape((bl[0], width) + V.shape[1:])
    A = np.array([error(cut(unit(w, i, E.mul(through(E, w.C, 0), E.IN[s])))) for i in free for s in range(3)])
    b = ((E.T(E.big(x, y, 3)) + z).ravel() + error(cut(known)) + later(E.lm(w2[0], gap % 2))) % 2
    got, sure = solve(A, b)
    if (got @ A % 2 != b).any():
        return False
    true = (w.value(lambda p: p.start[E][1], E, E.sw)[free][:, :, 0, 0] @ E.OUT % 2).ravel()
    first = 3 * free.index(c.entry["car"]) if c.entry["car"] in free else None
    if carried:
        return first is not None and all(first + s in sure and got[first + s] == w.car[0, s] for s in range(3))
    return len(sure) > 0 and all(got[i] == true[i] for i in sure)


def delta(w): return w.E.inv(w.E.mul(w.E.over(0, range(2 * w.f + 1)), through(w.E, w.C, 0)))
def source(w, name): return next((n, w.E, *x) for n, _, *x in plan(w.pro, "new", 1) if n == name)
def whole(w, name): return np.flatnonzero(w.one.takes(source(w, name), 0))      # where party 0 takes a whole element


def step_at(w, name, at): return delta(w) if at in whole(w, name) else w.E.rest[0]


def point(name="lf0", lists=None, late=False):
    """One false point at party 0, among spare parties. It moves by a whole element where party 0 takes one, and else by a part off the domain."""
    def play(n):
        w = four(n)
        move = np.zeros((source(w, name)[3], 5), np.int64)
        if name == "xyE":
            move[whole(w, name)[:3]] = w.E.mul(delta(w), w.E.theta)
        else:
            move[int(name == "mask")] = step_at(w, name, int(name == "mask"))
        def again(w, out):
            if w.r == 4:
                out[0][1]["slices"] = {name: (w.cuts[0][name] + move) % 2}
        def show(w, out):
            for v in out if w.r == 4 and "points" in out[0][0] else []:
                pts = out[v][0]["points"]
                if lists == "omit":
                    del pts[0]
                if lists == "mend":
                    pts[0][0] = w.E.at0({l + 1: pts[l + 1][0] for l in base(w)}, w.E.sl, 1)
        w.batch(shadow=(0, name, move, 4 if late else 1), public=show, **({"private": again} if late else {"slices": shift(name, slice(None), move, [0])}))
        return steal(w, name == "lf0" and not late)
    return play


def ahead(note, replace=False):
    """The coordinator fixes the reply to round 2 before the slices, and cancels a false point on masks of tags, which no row reads."""
    def play(n):
        w = four(n, form="binary")
        kept, move = ["and0", "plain"] + ["c%d.0" % k for k in range(w.f)], np.zeros((w.N, 5), np.int64)
        move[0] = step_at(w, "lf0", 0)
        def fixed(w): return {"sums": {k: np.zeros((1, 1) if k == "plain" else (w.N, 3), np.int64) for k in kept + ["J0"]}, "lists": {l: note(w, l) for l in w.all}}
        def slices(w):
            names = [x for x in w.one.src if x[1] is w.E and x[0] != "byE"]
            at = lambda k: sum(x[3] for x in names[:[x[0] for x in names].index(k)])
            om, free = w.E.weights(chain(2, w.g1[0], fixed(w)), sum(x[3] for x in names), "form"), whole(w, "zeta0")[:w.E.d + 8]
            A = w.E.sl(np.eye(5, dtype=np.int64)[None], om[at("zeta0") + free][:, None]).reshape(5 * len(free), -1)
            shift("lf0", slice(None), move, [0])(w)
            shift("zeta0", free, solve(A, w.E.sl(move[0], om[at("lf0")]).ravel())[0].reshape(-1, 5), [0])(w)
        def public(w, out):
            for v in out if w.r == 2 else []:
                sent = {} if replace else {l: w.log[2][l]["lists"] for l in w.good}
                out[v] = (wire({**fixed(w), "lists": {**fixed(w)["lists"], **sent}}), out[v][1])
        w.batch(shadow=(0, "lf0", move, 1), slices=slices, public=public)
        return steal(w, True, kept)
    return play


def sources(w, p): return np.concatenate([p.w[n] for n, Q, *_ in p.src if Q is w.E and n != "byE"])
def form(w, om): return w.E.sl(w.value(lambda p: sources(w, p)), om).sum(0) % 2


def two_coins(n):
    """Two coins for the test of form. The sum still holds x0, y0 and the masks of levels, which nothing reads after the stop in round 4."""
    w = three(n)
    def split(w, out):
        if w.r == 2:
            out[w.good[-1]][0]["lists"][1]["note"] = b"other"
    def keep(w, msg):
        if w.r == 3:
            g2.update(w.g)
    g2 = {}
    w.batch(public=split, sent=keep)
    if w.left.get(4) != w.good:
        return False
    seen = sum(w.E.at0({j: w.log[4][j]["points"][0], **{c: w.p[c].blend(w.E, g2[j])[1] for c in w.C}}, w.E.sl) for j in ends(w)) % 2
    return bool((seen == form(w, sum(w.one.blend(w.E, g2[j])[0] for j in ends(w)) % 2)).all() and seen.any())


def folded(w, X, j, R=None):
    """The folds under the coins of party j. They are hashes of replies that the coordinator gave, which the toy reads from the party."""
    R = R or w.E
    for b, (w1, _) in zip(w.one.start[R][3], w.p[j].zetas[R]):
        X = R.fold(X, b, w1)
    return X[0]


def unit(w, i, v, R=None):
    R = R or w.E
    return np.array([R.right(v) * (k == i) for k in range(len(w.one.start[R][0]))])


def right_factors(w, seen, f):
    """A value that has shown is f of the right factors. Gives True if these equations hold together and fix the first carried wire."""
    E, n = w.E, w.one.start[w.E][4] - 3
    A = np.array([f(unit(w, i, E.IN[s])).ravel() for i in range(n) for s in range(3)])
    b = (seen.ravel() + f(unit(w, n, E.one)).ravel()) % 2
    got, sure = solve(A, b)
    at = 3 * w.one.entry["car"]
    return bool((got @ A % 2 == b).all()) and all(at + s in sure and got[at + s] == w.car[0, s] for s in range(3))


def two_levels(n):
    """Two coins at the last level. A sum of the two lists of Y has no y0."""
    w = few(n)
    a, b = ends(w)
    w.batch(public=lambda w, out: flip("levelE", who=[b])(w, out) if hasattr(w.one, "zetas") and len(w.one.zetas[w.E]) == len(w.one.start[w.E][3]) - 1 else None)
    if w.last() != w.good:
        return False
    E = w.E
    u = {j: folded(w, unit(w, w.one.start[E][4] - 1, E.one), j)[0] for j in (a, b)}
    seen = sum(E.lm(u[a + b - j], E.at0({j: w.log[max(w.left)][j]["points"][-2], **{c: folded(w, w.p[c].start[E][1], j) for c in w.C}}, E.sw)) for j in (a, b)) % 2
    return right_factors(w, seen, lambda V: sum(E.lm(u[a + b - j], folded(w, V, j)) for j in (a, b)) % 2)


def shown(w, i, R=None): return (R or w.E).at0({j: w.log[max(w.left)][j]["points"][i] for j in base(w)}, (R or w.E).sw)
def bare_y(w): return w.last() == w.good and right_factors(w, shown(w, -2), lambda V: folded(w, V, w.one.j))


def kernel(A):
    """A nonzero row vector over GF(2) that kills A."""
    A, n = np.c_[A % 2, np.eye(len(A), dtype=np.int64)], A.shape[1]
    r = 0
    for c in range(n):
        at = np.flatnonzero(A[r:, c])
        if len(at):
            A[[r, r + at[0]]] = A[[r + at[0], r]]
            A[(A[:, c] == 1) & (np.arange(len(A)) != r)] ^= A[r]
            r += 1
    return A[r:, n:].sum(0) % 2


def early_weights(n):
    """Masks leave the image, chosen so that the weights of round 1 kill their rows. A dry run of the public program gives the places of these rows."""
    k = by(n, {}, {"N": 7, "spares": 8})      # the masks have more bits off the image than the check ring has bits
    dry, w = three(type(n)(99, n.drop), **k), three(n, (), **k)
    dry.batch()
    def slices(w):
        at, k = dry.one.out["mask"], len(w.cuts[0]["mask"])
        m = kernel(w.E.weights(w.g1[0], dry.one.out["E"], "rows")[at:at + 2 * k].reshape(2 * k, -1))
        shift("mask", slice(None), m.reshape(k, 2) @ w.E.rest % 2)(w)
    w.batch(slices=slices)
    return false_sum(w)


def inside_by_parts(w, zero=()):
    """The honest points of a polynomial of degree f that is zero on the parties named, lies off the domain at the other honest parties, and has a nonzero value in the domain."""
    E, free = w.E, [l for l in w.good if l not in zero]
    every = ({**{l: 0 * E.one for l in zero}, **{l: np.array(x[2 * i:2 * i + 2]) @ E.rest % 2 for i, l in enumerate(free)}} for x in product((0, 1), repeat=2 * len(free)))
    return next(pts for pts in every if (z := E.at0(pts, E.mul)).any() and not (z @ E.off["wire"] % 2).any())


def honest_digit(w):
    """Digit 4 of the first unit that owner 0 does not skip moves by a polynomial that is zero at the owner."""
    at, pts = 4 * (w.N + w.pro["spares"]) + w.one.units(w.log[1][0]["lists"]["skip"])[0], inside_by_parts(w, [0])
    shift("num0", at, lambda w, v: w.E.at0(pts, w.E.mul, v + 1), w.all[1:])(w)


def in_domain(n):
    """Under all rules false slices move a drawn wire inside its domain. A second world on the same coins, with true slices, gives the value before the move."""
    true, w = three(type(n)(7)), three(type(n)(7))
    true.batch()
    pts = inside_by_parts(w)
    w.batch(slices=shift("lf0", 0, lambda w, v: w.E.at0(pts, w.E.mul, v + 1)))
    return w.passed == w.good and not wrong(w) and bool(((w.bits("lf0") + true.bits("lf0")) % 2 == [w.E.at0(pts, w.E.mul) @ w.E.OUT % 2, [0, 0, 0]]).all())


def early_square(n):
    """A point of rho moves off its polynomial. The move works if the square that opens on it rules out a value of the three bits under it.
    By the argument of Lemma 5 all eight values fit. A dry run gives the panel."""
    dry, w = four(type(n)(99, n.drop)), four(n)
    dry.batch()
    R, pan = w.R, [l for m in dry.log.values() for l in m if "sqC0" in m[l].get("terms", {})]
    v, d = next(l for l in pan if l in w.good), R.rest[0]
    w.batch(slices=shift("rho0", 0, -d, [v]))
    if "sqC0" not in w.seen:
        return False
    x = np.array(list(product(range(16), repeat=3)))
    rho = x @ R.IN % 16
    pt = (sum(R.mul(R.weight(v + 1, c + 1, [0] + [i + 1 for i in w.C]), w.p[c].w["rho0"][0]) for c in w.C) + R.mul(through(R, w.C, v), rho)) % 16
    square = (R.mul(rho, rho) + rho + R.mul(R.over(v, pan), (2 * R.mul(d, pt) + R.mul(d, d) + d) % 16)) @ R.OUT % 16
    fit = {tuple(y) for y in x[(square == w.seen["sqC0"][0]).all(1)] % 2}
    assert fit
    return len(fit) < 8


def two_seeds(n):
    w = four(n, (0,))
    w.p[0].lie["seed", 3] = H("another seed")
    w.batch()
    return unfit(w, "a0")


def plain_off(n):
    w = three(n, (0,))
    w.batch(slices=shift("pl", slice(0, 2), np.eye(5, dtype=np.int64)[[1, 4]]))
    x = w.value(lambda p: p.w["pl"])
    return w.passed == w.good and w.value(lambda p: p.w["plain"])[0, 0] != x[0, 0] * x[1, 0]


def outside(n):
    """In one of eight batches, a number of an honest owner that lies outside its subset is on the wires at a pass."""
    w = three(n, (2,))
    bits = lambda o: np.array([w.value(lambda p: p.nums[o][i]) @ w.E.OUT % 2 for i in range(4)])
    return any(w.batch() == w.good and any((small(bits(o)) * w.one.use).any() for o in base(w)) for _ in range(8))


def false_traces(w): return w.passed == w.good and bool((w.p[w.good[0]].traces != w.value(lambda p: p.w["ow"])).any())
def false_coin(w): return w.passed == w.good and bool((w.p[w.good[0]].opened != w.E.two(w.value(lambda p: p.w["coin"]))[0]).any())


def swapped(n):
    w = three(n)
    w.batch()
    b = w.block()
    w.batch("again", 3, [(w.rid, ["a2", "a1", "a0"] + BLOCK[3:])])
    return wrong(w, b)


def other_name(w, asks): asks[2]["salts"][1] = bytes(32)
def many_skips(w, out): [out[v][0]["lists"][1].update(skip=[0, 1, 2, 3, 4, 5, 9]) for v in out if w.r == 1]
def no_tags(w, out): [out[v][1].update(loose={}) for v in out]


def repeat(r, again=True):
    """A carry is false. The reply to round r + 1 bears the number r, and honest parties get the bytes of round r again or the bytes of round r + 1."""
    def play(n):
        w, old = three(n), {}
        def private(w, out):
            if w.r == r:
                old.update(wire({v: out[v] for v in w.good}))
            if w.r == r + 1 and again:
                out.update(old)
        w.batch(public=flip("c0.2"), private=private, number=lambda w: r if w.r == r + 1 else w.r)
        return false_sum(w)
    return play


def at_node(n):
    """The first coin on bits is set to a node whose block lacks x0 and y0."""
    n.by_hand = {(0, "E")}
    w = three(n)
    w.batch()
    return bare_y(w)
