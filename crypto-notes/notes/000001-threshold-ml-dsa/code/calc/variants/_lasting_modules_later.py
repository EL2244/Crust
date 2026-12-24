"""Plays on sharings, rows and the tie of the toy for proofs/glaze-lasting-setup-modules.md."""
from _lasting_modules_plays import *

TWO = (5, 2, (2,))
lag = lambda xs, z, x: functools.reduce(lambda o, l: o * (x - l) * inv(z - l) % Q, [l for l in xs if l != z], 1)
batches = lambda r: -(-NV // r.c.m)


def seen(r, d, j):
    """The value of dealer d at party j, as far as messages and the keys of cheaters give it. A cover of an honest pair stays on."""
    p = r.ps[j]
    if j in r.ps[d].after(d):
        return res(batches(r), Q, p.keys[d], p.under, "point", d, j) if j in r.bad else None
    return add(r.up[d]["points"][j], -p.stream("cover", d, batches(r), p.over, "cover", p.way(d, j))) if j in r.bad else r.up[d]["points"][j]
def drawn(r, constants): return add(*[Member.weigh(r.c.m)(d, x) for d, x in constants.items()])
def own_constant(r, d):
    xs = [d + 1] + [j + 1 for j in r.ps[d].after(d)]
    at_ = lambda j: res(batches(r), Q, r.ps[d].keys[j], r.ps[d].under, "point", d, j)
    return add(mul(lag(xs, d + 1, 0), r.ps[d].own), *[mul(lag(xs, j + 1, 0), at_(j)) for j in r.ps[d].after(d)])


def no_constants(net): return watch(Run(net), "products", lambda r: same(mid(add(r.dealt[0], drawn(r, {d: own_constant(r, d) for d in r.bad}))[:NSK]), mid(r.key())))


def bare_points(net):
    def look(r):
        out = {d: own_constant(r, d) for d in r.bad}
        for d in r.good:
            got = {j + 1: seen(r, d, j) for j in r.ps[d].others if seen(r, d, j) is not None}
            xs = list(got)[:r.t]
            out[d] = add(*[mul(lag(xs, x, 0), got[x]) for x in xs])
        return same(mid(add(r.dealt[0], drawn(r, out))[:NSK]), mid(r.key()))
    return watch(Run(net), "products", look)


def bare_deal(net):
    """Three of four, with cheaters 1 and 2: the honest dealer 0 has points at both and sends its value to the honest 3."""
    def look(r):
        p = r.ps[1]
        one, three = res(NV, Q, p.keys[0], p.under, "point", 0, 1), r.prod[0]["points"][3]
        slope = lag([0, 2, 3], 0, 4)
        guess = add(three, -mul(lag([0, 2, 3], 2, 4), one), -mul(lag([0, 2, 3], 3, 4), res(NV, Q, r.ps[2].keys[0], r.ps[2].under, "point", 0, 2)))
        return same(mid(mul(inv(slope), guess)[:NSK]), r.ps[0].s)
    return watch(Run(net, (4, 3, (1, 2))), "products", look)


def repeat(net, places, replay=False):
    """One run stops and the next stores. The two show the difference of their keys and squares, which is linear in the key.
    For an honest dealer, places names T parties at which the difference of its values is read. An honest point is taken to repeat, and so is the cover of an honest pair."""
    a = Run(net)
    a.go(stop="products")
    b = Run(net, after=a)
    def look(r):
        out = {d: add(own_constant(r, d), -own_constant(a, d)) for d in r.bad}
        for d in r.good:
            js = places(r, d)
            moved_ = lambda j: 0 if seen(r, d, j) is None else add(seen(r, d, j), -seen(a, d, j))
            out[d] = add(*[mul(lag([x + 1 for x in js], j + 1, 0), moved_(j)) for j in js])
        opened = lambda x: np.concatenate([np.zeros(NSK, np.int64), red(near(mid(read(x.o, x.f["open"], x.n)), UP1))])
        g = add(r.dealt[0], -a.dealt[0], drawn(r, out), opened(r), -opened(a))
        u, v, zero = g[:DEG], g[DEG:NSK], np.zeros((DEG, DEG), np.int64)
        rows = np.vstack([np.hstack(x) for x in ((mul(2, neg(u)), zero), (neg(v), neg(u)), (zero, mul(2, neg(v))))])
        found.append(same(solve(rows, add(g[NSK:], np.concatenate([ringmul(u, u), ringmul(u, v), ringmul(v, v)]))) or [], r.key()))
    found = []
    return b.go(products=look, nonces=(lambda r: setattr(r, "nonces", a.nonces)) if replay else (lambda r: None)) and found[0]
def same_sid(net): return repeat(net, lambda r, d: r.ps[d].others[:r.t], True)
def same_points(net): return repeat(net, lambda r, d: r.ps[d].after(d) + [j for j in r.up[d]["points"] if j in r.bad][:1])      # no cover of an honest pair is read
def same_covers(net): return repeat(net, lambda r, d: [j for j in r.ps[d].others if seen(r, d, j) is not None][:r.t])      # no honest point is read


def repeat_deal(net, d):
    """Three of four, with cheaters 1 and 2. Two deals of the honest dealer d show the difference of its pieces. Dealer 3 has a point at the honest 0 and sends to 2. Dealer 0 has points at 1 and 2 and sends to the honest 3."""
    a = Run(net, (4, 3, (1, 2)))
    a.go(stop="products")
    def value(r, j):
        p = r.ps[j]
        if j in r.ps[d].after(d):
            return res(NV, Q, p.keys[d], p.under, "point", d, j) if j in r.bad else 0
        return add(r.prod[d]["points"][j], -p.stream("cover", d, NV, p.over, "cover", p.way(d, j)) if j in r.bad else 0)
    def look(r):
        js = r.ps[d].others
        x = add(*[mul(lag([y + 1 for y in js], j + 1, 0), add(value(r, j), -value(a, j))) for j in js])
        return same(x[:NSK], add(red(r.ps[d].s), -red(a.ps[d].s)))
    return watch(Run(net, (4, 3, (1, 2)), after=a), "products", look)
def dealt_points(net): return repeat_deal(net, 3)
def dealt_covers(net): return repeat_deal(net, 0)


def one_stream(net):
    """Two of five: honest parties two places apart send to each other, and one stream covers both messages."""
    def look(r):
        c, good, found = r.bad[0], r.good, []
        line = lambda d, j: (lag([0, c + 1], 0, j + 1), mul(lag([0, c + 1], c + 1, j + 1), seen(r, d, c)))      # the value at j is slope times constant plus known
        both = [(i, j) for i in good for j in good if i < j and j in r.up[i]["points"] and i in r.up[j]["points"]]
        rows = [[(line(i, j)[0] if d == i else -line(j, i)[0] if d == j else 0) % Q for d in good] for i, j in both]
        right = [add(r.up[i]["points"][j], -r.up[j]["points"][i], -line(i, j)[1], line(j, i)[1]) for i, j in both]
        base = add(r.dealt[0], drawn(r, {c: own_constant(r, c)}))
        power = [[pow(d + 1, e, Q) for d in good] for e in range(4)]
        for b in range(NSK // 4):
            fits = []
            two = [solve(rows + [power[1]], [x[b] for x in right] + [g]) for g in (0, 1)]
            if None in two:
                return False
            at0, at1 = ([sum(u * v for u, v in zip(w, x)) % Q for w in power] for x in two)
            for g in range(-20, 21):
                t = (g - int(base[4 * b + 1])) % Q
                v = mid([(int(base[4 * b + e]) + at0[e] + t * (at1[e] - at0[e])) % Q for e in range(4)])
                fits += [list(v)] * (max(abs(v)) <= 20)
            found += fits[0] if len(fits) == 1 else [None] * 4
        return None not in found and same(found, mid(r.key()))
    return watch(Run(net, TWO), "products", look)


slope = lambda r, j: lag([0] + [i + 1 for i in r.bad], 0, j + 1)
def known_r(r, j): return add(*[mul(lag([0] + [i + 1 for i in r.bad], i + 1, j + 1), r.ps[i].r) for i in r.bad])
def bare_move(net):
    def look(r):
        lam = lambda j: weight(j, range(r.n))
        m = {j: add(r.prod[j]["move"], -known_pad(r, j, "move pad", NV, "move"), mul(lam(j), known_r(r, j))) for j in (0, 1)}
        a, b = lam(0) * slope(r, 0) % Q, lam(1) * slope(r, 1) % Q
        x = add(mul(b, m[0]), -mul(a, m[1]))[:NSK]
        return same(x, add(mul(b, red(r.ps[0].s)), -mul(a, red(r.ps[1].s))))
    return watch(Run(net), "products", look)


def one_pad(net):
    """One pad under the move and the term: their difference shows each term, up to small values and the cut."""
    def look(r):
        lam, label = weight(0, range(r.n)), "move" if r.c.forms("two pads") else "product"
        d = add(r.prod[0]["move"][:NSK], -known_pad(r, 0, "move pad", NV, label)[:NSK], -red(read(r.prod[0]["sum"], r.f["open"]))[:NSK], known_pad(r, 0, "product pad", NV - NSK, "product")[:NSK], mul(lam, known_r(r, 0))[:NSK])
        star = lambda t, v: (v - int(r.dealt[0][t])) % Q      # the drawn value, if the key has the entry v
        return all(any(abs(int(mid([-lam * slope(r, 0) * star(t, v) - int(d[t]) - int(r.ps[0].term[t])])[0])) < 160 for v in range(-20, 21)) for t in range(NSK))
    return watch(Run(net), "products", look)


def more_powers(net, absent=0):
    """One power more than there are honest dealers: a sum of the drawn values is zero, so the move shows this sum on the key. No test refuses, and the run stores."""
    found = []
    def look(r):
        m = r.c.m
        k = [int(x) for x in vanish([d + 1 for d in r.good])]
        found.append(len(k) == m and dot(arr(k), add(r.dealt[0], drawn(r, {d: own_constant(r, d) for d in r.bad}))[:m]) == dot(arr(k), r.key()[:m]))
    return Run(net, absent=absent).go(products=look) and found[0]
def one_absent(net): return more_powers(net, 1)      # five of six places run, and the count of powers is that of the key


def two_pieces(net):
    """Another piece in the right samples leaves an error in the square that is a multiple of the key."""
    r = Run(net, FOUR)
    r.c.bend["s2"] = lambda x: x + (np.arange(NSK) == 0)
    return r.go() and same(mid(add(*[mul(weight(j, range(4)), r.ps[j].share[NSK:NSK + DEG]) for j in range(4)])) - square(r)[:DEG], mid(r.key()[:DEG]))


def mixed_d(net):
    """A polynomial in place of D: the value of a transfer reads the choice of its neighbour."""
    r = Run(net, FOUR)
    r.c.bend["gy"] = lambda y: [x + (np.arange(W) == 1) for x in y]
    def look(r):
        h, c = r.ps[0], r.c
        return ((h.zz[c.i] - c.K[0] - np.outer(c.D, h.hx[c.i][:DEG]))[0, 1:] % PR == h.hx[c.i][:DEG - 1] % PR).all()
    return watch(r, "honest rows", look)


# The second matrix.
def small_fit(weights_, value):
    left = {sum(a * int(w) for a, w in zip(g, weights_[:2])) % Q: g for g in itertools.product(range(-6, 7), repeat=2)}
    return [left[k] + g for g in itertools.product(range(-6, 7), repeat=2) for k in [(value - sum(a * int(w) for a, w in zip(g, weights_[2:]))) % Q] if k in left]
def column(r, x): return tuple(int(v) for v in r.ps[0].s[x::8])
def bare_q0(net): return watch(Run(net, FOUR), "tie", lambda r: all(small_fit(r.c.gamma2[:4], at(r.ans2[0][0], x + 1)) == [column(r, x)] for x in range(2, 8)))
def bare_q1(net): return watch(Run(net, FOUR), "tie", lambda r: all(small_fit(r.c.w2[x:NSK:8], at(r.ans2[0][1], x + 1)) == [column(r, x)] for x in range(2, 8)))
def two_answers(net):
    def look(r):
        first, p = r.c.gamma2, r.ps[0]
        again = p.tie(opened=[r.ta[0]] + [(r.ps[j].secret[4], r.ps[j].echo(4)) for j in r.bad])
        gamma = res(5, Q, seed(r.c.dg, 4, [x[0] for x in r.ta]), "gamma")
        return again and all(small_fit(add(first, -gamma)[:4], (at(r.ans2[0][0], x + 1) - at(again["answer"][0], x + 1)) % Q) == [column(r, x)] for x in range(2, 8))
    return watch(Run(net, FOUR), "tie", look)
def bare_lines(net):
    def look(r):
        ext = code(r.f["k2"])[1][:8, r.c.where].T
        return same(mid(sum([solve(ext, [v[l] for _, v, _ in r.leaves2[0]]) or [0] * 8 for l in range(4)], [])), r.ps[0].s)
    return watch(Run(net, FOUR), "last", look)
def opens_again(net):
    """Further openings of the second matrix, on new places, until these fix each line."""
    def look(r):
        got = dict(zip(r.c.where, r.leaves2[0]))
        while len(got) < r.f["k2"]:
            out = [p.reveal2(opened=opened) for opened in [[r.tb[0]] + [(r.ps[j].secret[5], r.ps[j].echo(5)) for j in r.bad]] for p in r.ps]
            if None in out:
                return False
            got.update(zip(r.c.where, out[0]))
        ext = code(r.f["k2"])[1][:, list(got)].T
        return same(mid(sum([solve(ext, [v[l] for _, v, _ in got.values()])[:8] for l in range(4)], [])), r.ps[0].s)
    return watch(Run(net, FOUR), "last", look)
def bare_leaf(net):
    """A guess of the piece, the listed residues, the opened places and the answer give every value of the second matrix. The hash of an unopened leaf, which stands in a path, must fit the true piece among seven guesses, and no other."""
    def look(r):
        c, k, t, xs, (q0, q1) = r.c, r.f["k2"], r.f["t"], r.leaves2[0], r.ans2[0]
        places, ext = code(k)[:2]
        bare = lambda v: lines(v, k, t, lambda n: np.zeros((n, t), np.int64))
        u = next(u for u, x in enumerate(c.where) if x ^ 1 not in c.where)
        x, w = c.where[u] ^ 1, mm(bare(c.w2), ext)
        def fits(g):
            head = bare(arr([*g, r.claims[0][-1] - dot(c.om1, g), r.tied[0][2] - dot(c.om, g)]))
            base = mm(head, ext[:, c.where])
            spare = [solve(ext[k - t:, c.where].T, [int(v[l]) - int(base[l, y]) for y, (_, v, _) in enumerate(xs)]) for l in range(len(head))]
            full = mm(np.hstack([head[:, :k - t], np.array(spare, np.int64)]), ext)[:, x]
            return leaf(c.names(0, 1), x, b"", arr([*full, at(q0, places[x]) - dot(c.gamma2, full), at(q1, places[x]) - dot(w[:, x], full)])) == xs[u][2][0]
        return [by for by in range(-3, 4) if fits(red(r.ps[0].s + by * (np.arange(NSK) == 0)))] == [0]
    return watch(Run(net, FOUR), "last", look)
def bare_rho(net): return watch(Run(net), "tie", lambda r: r.tied[0][2] == dot(r.c.om, red(r.ps[0].s)))
def one_mask(net): return watch(Run(net), "tie", lambda r: (r.tied[0][2] - r.claims[0][-1]) % Q == dot(add(r.c.om, -r.c.om1), red(r.ps[0].s)))


# Offsets in the committed shares.
def off(r, xi=5):
    """Cheaters commit shares whose value at 0 is sk + xi, on a polynomial that vanishes at the honest points."""
    for j in r.bad:
        r.ps[j].bend["share"] = lambda x, j=j: add(x, (np.arange(NSK) == 0) * (xi * lag([0] + [i + 1 for i in r.good], 0, j + 1) % Q))
    return r
def stands(r, **lie): return r.go(**lie) and not r.tied_true()
def miss(r): return sum(c - total(b, r.f["k"]) for _, b, c in r.tied) % Q
def fit(r, i, zero=(1,)): a, b, c = r.tied[i]; r.tied[i] = (a, plus(b, scale(miss(r) * inv(total(zero, r.f["k"])), zero)), c)
def false_rho(r, zero=(1,)):
    i, by = r.c.i, -miss(r) % Q
    r.tied[i] = (*r.tied[i][:2], (r.tied[i][2] + by) % Q)
    r.ans2[i] = (r.ans2[i][0], moved(r.ans2[i][1], r.f["k2"], by, zero))


def offset(net): return stands(off(Run(net, FOUR)))
def moved_sum(net): return stands(Run(net), products=lambda r: [x.__setitem__(0, (int(x[0]) + 5) % Q) for x in r.dealt])
def bent_points(net):
    """A cheater sends a value off its polynomial to one receiver, so a drawn sharing has a higher degree."""
    r = Run(net)
    r.c.bend["points"] = lambda x: {j: add(v, (np.arange(len(v)) == 0) * (j == min(x))) for j, v in x.items()}
    return stands(r)
def false_r(net): return stands(off(Run(net, FOUR)), tie=lambda r: fit(r, r.c.i))
def other_place(net): return stands(off(Run(net, FOUR)), tie=lambda r: fit(r, 0))
def other_rho(net): return stands(off(Run(net, FOUR)), tie=lambda r: r.tied.__setitem__(0, (*r.tied[0][:2], (r.tied[0][2] - miss(r)) % Q)))
def longer_r(net): return stands(off(Run(net, FOUR)), tie=lambda r: fit(r, r.c.i, vanish(cols(r.f))))
def moved_rho(net): return stands(off(Run(net, FOUR)), tie=false_rho)
def others_store(net): return stands(off(Run(net), 5), tie=lambda r: (false_rho(r), setattr(r, "lenient", (3,))))


def other_second(net):
    r = off(Run(net, FOUR))
    r.c.bend["second"] = lambda x: add(x, (np.arange(len(x)) == 0) * 5)
    return stands(r)


def late_second(net):
    """A second matrix that comes after toss 1 holds another piece, and a mask that fits the listed residue to it."""
    r = off(Run(net, FOUR))
    def project(r):
        c = r.c
        c.second = add(c.second, 5 * (np.arange(NSK + 2) == 0), mul(-5 * (np.arange(NSK + 2) == NSK), c.om1[0]))
        c.mats[1] = Matrix(c.second, r.f["k2"], r.f["t"], c.names(c.i, 1), c.fresh)
        r.late = dict(roots=[c.mats[1].root if j == c.i else x[0][1] for j, x in enumerate(r.lists)])
    return stands(r, project=project)


def one_label(net):
    """The weight on the link of the matrices is an entry of omega, so another mask in the second matrix pays for an offset in the rows."""
    r = off(Run(net, FOUR))
    r.c.bend["second"] = lambda x: add(x, (np.arange(len(x)) == len(x) - 2) * 5)
    r.c.bend["rho"] = lambda y: (y + 5 * r.c.link) % Q
    return stands(r)


def higher_degree(net):
    r = Run(net)
    a, b = r.bad
    for j, by in ((a, weight(b, range(5))), (b, -weight(a, range(5)))):
        r.ps[j].bend["share"] = lambda x, by=by: add(x, (np.arange(NSK) == 0) * (by % Q))
    return stands(r)


def early_a(net):
    """Rows stand beside the digest, so a cheater that knows toss A fits its mask to the offset."""
    r = off(Run(net, FOUR))
    def rows(r):
        x = r.ps[0].open(which=4)
        if x:
            r.first = x
            om = res(NSK, Q, seed(r.ps[0].dg, 4, [x[0]] + [r.ps[j].secret[4] for j in r.bad]), "omega")
            r.c.bend["Yrow"] = lambda y: (y - 5 * int(om[0])) % Q
    def held(r):
        if hasattr(r, "first"):
            r.early[4] = [r.first] + [r.ps[j].open(which=4) for j in r.bad]
    return stands(r, held=held, **{"honest rows": rows})


def early_b(net):
    def tie(r):
        x = r.ps[0].open(which=5)
        if x:
            i, by = r.c.i, -miss(r) % Q
            lists = list(r.tied)
            lists[i] = (*lists[i][:2], (lists[i][2] + by) % Q)
            where = pick(seed(H(r.c.dg, lists), 5, [x[0]] + [r.ps[j].secret[5] for j in r.bad]), r.f["k2"], r.f["t"])
            false_rho(r, places_of(r.f["k2"], where))
            r.ps[0].open = lambda which: x
    return stands(off(Run(net, FOUR)), tie=tie)


def flat_trees(net):
    r = off(Run(net, FOUR))
    for j in r.bad:
        r.ps[j].bend["trees"] = lambda t: [([], bytes(32), H([bytes(32)])) for _ in t]
    def rows(r):
        for j in r.bad:
            r.ps[j].tags[0] = [x * 0 for x in r.ps[j].tags[0]]
    return stands(r, rows=rows, tie=lambda r: fit(r, r.c.i))


def fraction_row(net):
    """The row of Y has a spare place, where all weights vanish, so a quotient by its factor passes the tie."""
    r = Run(net, FOUR)
    c, f, row_ = r.c, FORM, NSK // FORM["k"]
    c.bend["vecs"] = lambda v: np.array([add(x, arr([inv(y - 2) for y in cols(f)])) if u == row_ else x for u, x in enumerate(v)])
    c.bend["R"] = lambda p: plus(p, [at(c.wb(c.i)[row_], 3)])
    c.bend["Yrow"] = lambda y: (y + 2) % Q
    return r.go()


def skip(net):
    r, out = off(Run(net, FOUR)), []
    r.go(held=lambda r: (out.append(r.ps[0].store(tags={j: r.ps[j].echo("last")[0] for j in r.bad})), False)[1])
    return bool(out and out[0])


def same_place(net): return watch(Run(net), "rows", lambda r: all((int(d[0]) - int(d[1]) - int(r.ps[0].vecs[0][k]) + int(r.ps[0].vecs[1][k])) % Q == 0 for k, d in enumerate(r.rows[0][r.c.i][0][1])))
def bare_row(net): return watch(Run(net), "tie", lambda r: at(r.tied[0][0], 2) == dot(arr([w[0] for w in r.c.wa[:NSK // 2]]), r.ps[0].held[1::2]))
def bare_m(net):
    box = {}
    look = lambda r: (total(r.tied[0][1], r.f["k"]) - box["pad"] - r.tied[0][2]) % Q == (dot(r.c.ws(0), r.ps[0].held) - dot(r.c.om, red(r.ps[0].s))) % Q
    return watch(Run(net), "tie", look, rows=lambda r: box.update(pad=int(known_pad(r, 0, "pad in M", 1, "M")[0])))
def bad_tree(net):
    r = Run(net)
    r.c.bend["trees"] = lambda t: [([[bytes(32), bytes(32)]] + t[0][0][1:], *t[0][1:])] + t[1:]
    return r.go()
def twice(net): r = Run(net, FOUR); return r.go() and Run(net, FOUR, after=r).go()
def side_by_side(net):
    a, out = Run(net, FOUR), []
    return a.go(last=lambda r: out.append(Run(net, FOUR, after=a).go())) and out[0]


def all_store(r, **lie): return r.go(**lie) and all(len(p.host["stores"]) == 1 for p in r.ps)
def honest(n, t): return lambda net: (lambda r: all_store(r) and r.tied_true() and r.square_true() and r.fits())(Run(net, (n, t, ())))
def veto(net):
    """All parties are honest. The coordinator moves one opened product: all store, the tie holds, and the shares miss the square."""
    r = Run(net, (5, 3, ()))
    return all_store(r, products=lambda r: r.o.__setitem__(0, r.o[0] + (7 * UP1 >> r.f["open"]))) and r.tied_true() and not r.square_true()


def dealer_veto(net):
    """One cheater moves its part on the square. All honest parties store, the tie holds, and the shares miss the square."""
    r = Run(net, (5, 3, (2,)))
    r.c.bend["part"] = lambda x: add(x, 7 * (np.arange(NV) == NSK))
    return r.go() and r.tied_true() and not r.square_true()


def stopped(net):
    """One cheater moves its part on the key. All honest parties refuse at the sum of the tie, which names nobody."""
    r = Run(net, (5, 3, (2,)))
    r.c.bend["part"] = lambda x: add(x, 7 * (np.arange(NV) == 0))
    return not r.go() and net.refused == [(i, "tied", "tie sum") for i in r.good]
