"""Parts of glaze_tossed_inputs.py: a small argument in the shape of Glaze's, and members whose steps take messages (Table B of proofs/glaze-tossed-proof.md).

A block has two rows of four places over the prime 32003: kappa (three values) and nu, held; E, mu and two later entries, masked.
Five linear constraints say that the score is E plus c times kappa, and tie the row to the link and to the key block.
Stage 1 tosses the combinations, stage 2 the points and stage 3 the positions. Form II has the stages 2 and 3, and form III all three.
"""
from _inputs_kit import *

P, PLACES, LEAVES, OPEN, SPAN, LOW = PRIME, 4, 32, 3, 256, 16
FORMS = {"II": dict(first=2, masks=3, points=2), "III": dict(first=1, masks=2, points=2)}
INV = [0, 1]
for _i in range(2, P):
    INV.append(-(P // _i) * INV[P % _i] % P)


def words(count, mod, *a):
    b = flow(4 * count, *a)
    return [int.from_bytes(b[4 * i:4 * i + 4], "little") % mod for i in range(count)]


def distinct(count, mod, *a): return list(dict.fromkeys(words(64, mod, *a)))[:count]
def dot(a, b): return sum((y * x for x, y in zip(a, b, strict=True)), 0) % P
def at(f, x): return dot([pow(x, i, P) for i in range(len(f))], f)


@functools.cache
def basis(xs, x):
    out = []
    for a in xs:
        t = 1
        for b in xs:
            t = t if a == b else t * (x - b) * INV[(a - b) % P] % P
        out.append(t)
    return out


def times(a, f):
    """A polynomial with numbers, times one with numbers or forms."""
    out = [0] * (len(a) + len(f) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(f):
            out[i + j] = (out[i + j] + y * x) % P
    return out


def roots(xs): return functools.reduce(lambda f, x: times([-x % P, 1], f), xs, [1])


@functools.cache
def lagrange(n):
    xs = range(1, n + 1)
    return [[c * INV[at(f, a)] % P for c in f] for a in xs for f in [roots([b for b in xs if b != a])]]


def through(vals): return [dot([f[i] for f in lagrange(len(vals))], vals) for i in range(len(vals))]
def total(f): return sum((at(f, i) for i in range(1, PLACES + 1)), 0) % P
def spot(x): return 1000 + x
def cols(n): return tuple(range(1, n + OPEN + 1))


def weights(st, g):
    """The weight polynomials of both rows and the right side, for one combination g of the five constraints."""
    c, u = st["c"], st["tie"][0]
    r0 = [(-g[0] * c[i] + g[4] * u[i]) % P for i in range(3)] + [g[4]]
    r1 = [(g[2] + g[3] * st["lam"]) % P, g[3], (g[0] - g[1]) % P, (g[1] + g[2]) % P]
    return through(r0), through(r1), (st["score"] * g[2] + st["link"] * g[3] + st["tie"][1] * g[4]) % P


def seen(rows, one, width):
    """The rows as the constraints read them: the second takes the sent differences."""
    off = through(list(one["leaf"]) + list(one["later"]) + [0] * (width - PLACES))
    return rows[0], [(a + b) % P for a, b in zip(rows[1], off)]


class Block:
    """The committed table of one block, with its tree."""

    def __init__(b, draw, name, kappa, nu, form, spare):
        width, b.name = PLACES + form["points"], name
        b.u, fill = draw(PLACES, "u"), [0] * (form["points"] - spare)
        b.rows = [through(list(kappa) + [nu] + draw(spare, "r0") + fill), through(b.u + draw(spare, "r1") + fill)]
        b.masks = []
        for k in range(form["masks"]):
            m = draw(width + PLACES - 1, "m", k)
            b.masks.append([(m[0] - total(m) * INV[PLACES]) % P] + m[1:])
        b.layers = [[[f[i] for f in fs] + draw(OPEN, "t", z, i) for i in range(len(fs[0]))] for z, fs in enumerate((b.rows, b.masks))]
        b.leaves = [[[dot(basis(cols(len(row) - OPEN), spot(x)), row) for row in L] for L in b.layers] for x in range(LEAVES)]
        b.digests = [H("leaf", name, x, v) for x, v in enumerate(b.leaves)]
        b.root = H("root", name, b.digests)

    def polys(b, st, one, gamma):
        rows, out = seen(b.rows, one, len(b.rows[0])), []
        for g, m in zip(gamma, b.masks):
            w0, w1, _ = weights(st, g)
            out.append([(x + y + z) % P for x, y, z in zip(m, times(w0, rows[0]), times(w1, rows[1]))])
        return out

    def values(b, points):
        comb = lambda L, e, j: dot([pow(e, i, P) for i in range(len(L))], [row[j] for row in L])
        return dict(vals=[[comb(b.layers[0], e, j) for j in range(2)] for e in points],
                    masked=[[[comb(L, e, len(L[0]) - OPEN + j) for j in range(OPEN)] for L in b.layers] for e in points])


def holds(st, name, root, form, parts, ch, second):
    """The argument, on challenges that the caller gives."""
    one, Q, three, width, n = parts[1], parts[2], parts[3], PLACES + FORMS["II"]["points"], len(ch[2])
    if len(Q) != form["masks"] or any(len(f) != width + PLACES - 1 for f in Q) or len(three["vals"]) != n or len(three["masked"]) != n or len(second["leaves"]) != OPEN:
        return False
    if any(len(v) != 2 for v in three["vals"]) or any([len(x) for x in m] != [OPEN, OPEN] for m in three["masked"]) or [len(one["leaf"]), len(one["later"])] != [2, 2]:
        return False
    W = [weights(st, g) for g in ch[1]]
    if any(total(f) != w[2] for f, w in zip(Q, W)) or H("root", name, second["digests"]) != root:
        return False
    off = seen([None, [0] * width], one, width)[1]
    for e, vals, masked in zip(ch[2], three["vals"], three["masked"]):
        derived = [(at(f, e) - vals[0] * at(w[0], e) - (vals[1] + at(off, e)) * at(w[1], e)) % P for f, w in zip(Q, W)]
        for x, leaf in zip(ch[3], second["leaves"]):
            for z, claimed in enumerate((vals, derived)):
                if dot(basis(cols(len(claimed)), spot(x)), list(claimed) + list(masked[z])) != at(leaf[z], e):
                    return False
    return all(H("leaf", name, x, leaf) == second["digests"][x] for x, leaf in zip(ch[3], second["leaves"]))


class Member(Party):
    """A signer on one ready pool. Engine, Roots, early toss, degree test, key block, steering and approval are ideal."""

    def __init__(s, net, j, corrupt=False):
        super().__init__(net, j, corrupt)
        s.j, s.form, s.sym = j, FORMS[net.form], net.sym and not corrupt
        s.key = s.fresh()
        s.kappa = list(net.secret(3)) if s.sym else words(3, P, s.fresh())
        s.share = net.secret(1)[0] if s.sym else words(1, P, s.fresh())[0]
        s.nu, s.own, s.state = s.draw(s.key, 1, "nu")[0], {}, {}

    def draw(s, key, count, *label): return list(s.net.stream(key, count, *label)) if s.sym else words(count, P, key, label)
    def ctx(s, j, b): return (s.net.sid, j, b)
    def checked(s): return [(s.j - i) % s.net.size for i in range(1, s.net.T)]
    def tie(s): u = words(3, P, "upsilon", s.net.sid, s.j); return u, (s.nu + dot(u, s.kappa)) % P

    def secret(s, b, stage):
        key, name = (s.own[b]["seed"], s.ctx(s.j, b)) if s.keeps("block secret") else (s.key, s.j)
        return s.net.F(key, "call", name, stage if s.keeps("stage label") else 0)

    def half(s, j, b, root, leaf, salt): return H("half", 3, s.ctx(j, b), root, H("attempt", s.ctx(j, b), salt, leaf))
    def above(s, j, b, stage, r, half): return H("above", stage, s.ctx(j, b), half, H("commit", stage, s.ctx(j, b), r))

    def listing(s, coins, shift=0):
        """Roots and List: for each block its root and its node. The coins are the shares (E, mu) of the pool."""
        out = []
        for b, (E, mu) in enumerate(coins):
            o = s.own[b] = dict(seed=s.fresh(), E=(E + shift) % P, mu=mu)
            o["blk"] = Block(lambda n, *l: s.draw(o["seed"], n, *l), s.ctx(s.j, b), s.kappa, s.nu, s.form, s.form["points"] - (not s.corrupt and not s.keeps("random values")))
            o["salt"], o["y"] = s.net.F(o["seed"], "salt"), s.draw(o["seed"], 1, "nonce")[0]
            o["leaf"] = [(o["E"] - o["blk"].u[0]) % P, (mu - o["blk"].u[1]) % P]
            o["r"], o["half"] = {t: s.secret(b, t) for t in range(s.form["first"], 4)}, {3: s.half(s.j, b, o["blk"].root, o["leaf"], o["salt"])}
            for t in range(3, s.form["first"] - 1, -1):
                o["half"][t - 1] = s.above(s.j, b, t, o["r"][t], o["half"][t])
            out.append((o["blk"].root, o["half"][s.form["first"] - 1]))
            s.state[b] = "scored"
        return out

    def ready(s, lists, links, ties, lam, pairs): s.lists, s.links, s.ties, s.lam, s.pairs = wire(lists), wire(links), wire(ties), lam, pairs
    def score(s, b, c): s.own[b]["c"] = list(c); return (s.own[b]["E"] + dot(c, s.kappa)) % P
    def link(s, b): return (s.own[b]["mu"] + s.own[b]["E"] * s.lam) % P
    def statement(s, b, j, o): return dict(c=o["c"], lam=s.lam, score=o["scores"][j], link=o["shares"][j], tie=s.ties[j])

    def string(s, stage, j, b, root, st, parts):
        """The string m of a stage, on all parts up to it."""
        p = {t: dict(x) if isinstance(x, dict) else x for t, x in parts.items() if t <= stage}
        for rule, t, field in (("later in m1", 1, "later"), ("masked in m3", 3, "masked")):
            if stage == t and not s.net.kept(rule):
                del p[t][field]
        if stage == 2 and not s.net.kept("polynomials in m2"):
            del p[2]
        return H("m", stage, s.ctx(j, b), root, st if s.net.kept("statement in m") else None, p)

    def hashed(s, j, b, root, st, one): return [words(5, P, "combinations", s.ctx(j, b), root, st, one, k) for k in range(s.form["masks"])]

    def toss_of(s, stage, b, view, rs, j, points=None):
        """The challenge of a stage for member j."""
        k = s.net.kept
        a = ("toss", stage if k("stage in toss") else 0, s.net.sid, b, view if k("view in toss") else None, rs if k("all secrets") else rs[j], j if k("member in toss") else 0)
        if stage == 1:
            return [words(5, 32, *a, i) for i in range(s.form["masks"])]
        if stage == 2:
            return [x + (LOW if k("range") else 1) for x in distinct(s.form["points"] if points is None else points, SPAN, *a)]
        return sorted(distinct(OPEN, LEAVES, *a))

    def view(s, o, stage, strings):
        before = H("first", s.net.sid, o["b"], o["c"], *[o[x] if s.net.kept(x + " in view") else None for x in ("scores", "shares")]) if stage == s.form["first"] else o["view"][stage - 1] if s.net.kept("chain of views") else None
        return H("view", stage, before, strings if s.net.kept("strings in view") else None)

    def take(s, b, state, again=(), rule="spent"):
        """The step takes the state of the block first."""
        was = s.state.get(b)
        if was != state and (was not in again or s.keeps("once")):
            raise Refused("once" if was in again else "state")
        if s.keeps(rule):
            s.state[b] = "spent"
        return s.own[b]

    def sent(s, o, stage):
        o["m"][stage] = s.string(stage, s.j, o["b"], o["blk"].root, o["st"], o["parts"])
        s.state[o["b"]] = ("fixed", stage)
        return dict(m=o["m"][stage]) | ({} if s.keeps("view first") else dict(r=o["r"][stage]))

    @step("b", "scores")
    def fix(s, b, scores):
        if len(scores) != s.net.size:
            raise Refused("fields")
        o = s.take(b, "scored")
        if not s.corrupt and (scores[s.j] != s.score(b, o["c"]) or not s.net.window(scores)):
            raise Refused("call")
        phi, u = dot(o["c"], s.kappa), o["blk"].u
        o |= dict(b=b, scores=scores, shares={s.j: s.link(b)}, m={}, view={}, strings={}, ch={j: {} for j in range(s.net.size)}, up={j: L[b][1] for j, L in enumerate(s.lists)})
        o["st"], o["parts"] = s.statement(b, s.j, o), {1: dict(leaf=o["leaf"], salt=o["salt"], y=s.fresh(8), later=[(phi - u[2]) % P, (phi - u[3]) % P])}
        if s.form["first"] == 2:
            o["parts"][2] = o["blk"].polys(o["st"], o["parts"][1], s.hashed(s.j, b, o["blk"].root, o["st"], o["parts"][1]))
        return dict(l=s.link(b)) | s.sent(o, s.form["first"])

    @step("b", "stage", "strings", "shares?")
    def toss(s, b, stage, strings, shares=None):
        now, o, ring = stage, s.own[b], lambda x: isinstance(x, Lin) or 0 <= x < P
        if len(strings) != s.net.size or (shares is None) != (now > s.form["first"]) or len(shares or strings) != s.net.size:
            raise Refused("fields")
        if now in o["r"] and now not in o.get("m", {now}):
            s.need(order=False)
            return dict(r=o["r"][now], half=o["half"][now])
        s.take(b, ("fixed", now), again=(s.state.get(b),) if now in o.get("view", {}) and s.state.get(b) != "spent" else ())
        if not all(map(ring, shares or ())):
            raise Refused("ring")
        s.need(own_string=strings[s.j] == o["m"][now])
        if shares is not None:
            s.need(own_share=shares[s.j] == s.link(b), sum=sum(shares, 0) % P == s.links[b])
            o["shares"] = shares
        o["strings"][now], o["view"][now] = strings, s.view(o, now, strings)
        s.state[b] = ("called", now)
        return dict(r=o["r"][now], half=o["half"][now])

    @step("b", "stage", "pairs", "copy?", "points?")
    def next(s, b, stage, pairs, copy=None, points=None):
        if len(pairs) != s.net.size:
            raise Refused("fields")
        now, o = stage, s.take(b, ("called", stage))
        o.setdefault("ups", {}).setdefault(now, dict(o["up"]))
        opens = lambda js: all(s.above(j, b, now, *pairs[j]) == o["ups"][now][j] for j in js)
        s.need(own_pair=opens([s.j]), tested_pairs=opens(s.checked()), other_pairs=opens(set(range(s.net.size)) - {s.j, *s.checked()}))
        o["up"], rs = {j: p[1] for j, p in enumerate(pairs)}, [p[0] for p in pairs]
        for j in [s.j] + s.checked():
            role = "prover" if j == s.j else "verifier"
            o["ch"][j][now] = s.toss_of(now, b, o["view"][now], rs, j, None if points is None or j not in points or s.keeps(role + " counts") else points[j])
            if copy is not None and j in copy and not s.keeps(role + " forms"):
                o["ch"][j][now] = copy[j]
        ch, blk = o["ch"][s.j][now], o["blk"]
        if blk is None:
            raise Refused("wipe at open")
        if now < 3:
            o["parts"][now + 1] = blk.polys(o["st"], o["parts"][1], ch) if now == 1 else blk.values(ch)
            return s.sent(o, now + 1)
        s.state[b] = "opened"
        if s.keeps("wipe at open"):
            o["blk"] = None
        return dict(parts=o["parts"], second=dict(digests=blk.digests, leaves=[blk.leaves[x] for x in ch]))

    @step("b", "proofs")
    def answer(s, b, proofs):
        o = s.take(b, "opened")
        if len(proofs) != s.net.T - 1:
            raise Refused("fields")
        for j, pi in zip(s.checked(), proofs):
            st, root, parts = s.statement(b, j, o), s.lists[j][b][0], pi["parts"]
            for t in range(s.form["first"], 4):
                s.need(**{"string_%d" % t: s.string(t, j, b, root, st, parts) == o["strings"][t][j]})
            s.need(last_half=s.half(j, b, root, parts[1]["leaf"], parts[1]["salt"]) == o["up"][j])
            ch = dict(o["ch"][j]) | ({} if s.form["first"] == 1 else {1: s.hashed(j, b, root, st, parts[1])})
            if not holds(st, s.ctx(j, b), root, s.form, parts, ch, pi["second"]):
                raise Refused("argument")
        s.state[b] = "spent"
        o["label"] = H("label", o["view"][3] if s.keeps("last view in label") else (s.net.sid, b, o["c"]))
        return (o["y"] + s.share * o["c"][0] + sum((s.mask(l, o["label"]) for l in s.pairs), 0)) % P

    def mask(s, l, label):
        v = s.net.stream(s.pairs[l], 1, label)[0] if s.net.sym else words(1, P, s.pairs[l], label)[0]
        return v if l > s.j else -v
