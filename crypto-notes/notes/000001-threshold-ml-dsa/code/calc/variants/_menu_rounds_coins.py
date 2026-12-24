"""The session of a ready pool on messages: a plan in stacks under the folded check, on an ideal engine that gives shares of slots and of the listed products and tests claims.
The prime, the field of degree five and the plan (a chain of six with its inverse, a comb of 16) are true ones, on eight slot numbers. Two blocks of two coins, bundles of eight samples, four parties."""
import _menu_rounds_stacks as st
from _inputs_kit import H, Net, Party, Refused, step
from _lasting_late import residue, words
from _menu_rounds_stacks import DEG, P, fold, obj

st.TABLES[16] = [1000 * j + 7 for j in range(16)]
C, K, B, WIDTH, COLS, S = st.Plan(6, 16, "3d"), 2, 2, 8, 8, [0, 1, 2, 3]
R, INVERSE, COINS = C.sources, C.sources + 1, range(K * B)
draw = lambda net, n: obj(net.rng.integers(1, P, n))


class Engine:
    def __init__(e, net, honest, fix):
        e.place, n, e.prods, _, e.read = st.layout(C, K, B, 2, WIDTH, COLS)
        if net.met.add("a slot for each value") or "a slot for each value" in net.drop:
            e.place["z", 0], e.place["s", 0, R + 3] = e.place["s", 0, R + 3], e.place["s", 0, R + 2]
        e.honest, e.a, e.calls = honest, draw(net, n), {}
        e.bits = lambda k: [int(e.a[e.place["s", k, i]] <= P // 2) for i in range(C.sources)]
        e.total = lambda k: sum(w * x for w, x in zip(st.wired.SUMS[C.n]["weights"], e.bits(k)))
        for v, x in fix(e).items():
            e.a[e.place[v]] = x
        split = lambda v: (lambda x: x + [(v - sum(x)) % P])([draw(net, len(v)) for _ in S[1:]])
        cut = lambda j: e.a[COLS * j:COLS * j + COLS]
        e.sh, e.ps = split(e.a), list(zip(*[split(cut(a) * cut(b) % P) for a, b in e.prods]))
        e.keys = {(i, j): net.rng.bytes(32) for i in S for j in S if i < j}

    def check(e, i, vw, claims):
        cx = H("cx", vw, [(sorted(f.items(), key=repr), t) for f, t in claims])
        e.calls.setdefault(cx, set()).add(i)
        return cx, all(sum(c * (1 if v is None else e.a[e.place[v]]) for v, c in f.items()) % P == t % P for f, t in claims)


class Maker(Party):
    def __init__(s, net, i, e, corrupt):
        super().__init__(net, i, corrupt)
        s.i, s.e, s.ready, s.index, s.known, s.forms, s.dg = i, e, False, {x: n for n, x in enumerate(e.prods)}, {}, {}, b""
        s.step, s.dead, s.wait = None, False, {}

    def uses(s, rule): return s.net.met.add(rule) or rule not in s.net.drop
    def pad(s, n, *label): return sum((1 if j > s.i else -1) * obj(words(s.e.keys[min(s.i, j), max(s.i, j)] + H(*label), "pad", n)) for j in S if j != s.i)
    def slot(s, v): return s.e.sh[s.i][s.e.place[v]]

    def shares(s, forms, *label):
        pair = lambda a, b: s.e.ps[s.i][s.index[min(a, b) // COLS, max(a, b) // COLS]][a % COLS]
        own = lambda v: s.i == 0 if v is None else pair(s.e.place[v[1]], s.e.place[v[2]]) if v[0] == "x" else s.slot(v)
        return (obj(sum(c * own(v) for v, c in f.items()) for f in forms) + s.pad(len(forms), label, s.dg)) % P

    def stage(s, was, now, due=True):
        """Steps come once and in order. A request out of turn changes nothing, and a refusal after this act ends the pool."""
        if s.step != was or s.dead or not due:
            raise Refused("order")
        s.step, s.dead = now, True

    def sends(s, reply):
        s.dead = False
        return reply

    def take(s, sums):
        if len(sums) != len(s.wait) or any(not 0 <= int(t) < P for t in sums) or any(x[0] == "sq" and not (t and residue(int(t))) for (_, x), t in zip(s.wait, sums)):
            raise Refused("fields")
        for (k, x), t in zip(s.wait, sums):
            s.known[k][x] = int(t)
        s.forms.update(s.wait)
        s.dg = H("view", s.dg, sums)
        for k in s.known:
            s.need(**C.tests(s.known[k]))

    def more(s):
        s.wait = {(k, x): st.named(k, f) for k in s.known if "last" not in s.known[k] for x, f in C.open(s.known[k]).items()}
        return s.shares(list(s.wait.values()), "program") if s.wait else "done"

    @step("sid", "blocks")
    def opens(s, sid, blocks):
        s.need(all_blocks_before_the_check=blocks == list(range(B)) and not s.known)
        s.stage("ready" if s.known else None, "program")
        s.dg = H(s.dg, sid)
        s.known.update({k: {} for k in COINS if k // K in blocks and k not in s.known})
        return s.sends(s.more())

    @step("sums")
    def program(s, sums):
        s.stage("program", "program", s.wait)
        s.take(sums)
        return s.sends(s.more())

    @step()
    def points(s):
        s.stage("program", "points", not (s.wait or s.ready))
        psi, s.head = fold.weights(s.dg, len(s.forms))
        kind = lambda x: "iv" if x == (0, R) else "t" if x == (1, 0) else "the wires of round 0" if x[0] == 0 else "later wires" if x[0] in (1, 2, 3) else None
        for n, (_, x) in enumerate(s.forms):
            psi[n] *= kind(x) is None or s.uses("a weight on " + kind(x))
        s.fold = st.Stacked(s.e.place, COLS, WIDTH, s.e.read, list(s.forms.values()), [s.known[k][x] for k, x in s.forms], psi)
        return s.sends((s.fold.points(lambda a, b: s.e.ps[s.i][s.index[a, b]], s.slot) + s.pad(2 * WIDTH * DEG, "points", s.dg)) % P)

    @step("sums")
    def values(s, sums):
        s.stage("points", "values")
        if len(sums) != 2 * WIDTH * DEG:
            raise Refused("fields")
        s.dg, s.h = H(s.dg, sums, s.head), sums
        s.r = fold.point(s.dg)
        s.f = s.fold.forms(s.r)
        return s.sends(s.shares(s.f, "values"))

    @step("sums")
    def check(s, sums):
        s.stage("values", "check")
        if len(sums) != len(s.f):
            raise Refused("fields")
        total, at = s.fold.claims(s.r, s.h, sums)
        s.cx = s.e.check(s.i, H(s.dg, sums), list(zip(s.f, map(int, sums))) + total + at)
        return s.sends(True)

    @step()
    def accept(s):
        s.stage("check", "ready")
        if not (s.cx[1] and s.e.calls[s.cx[0]] >= set(s.e.honest)) and not s.corrupt:
            raise Refused("check")
        s.ready = True
        return s.sends(True)


def pool(net, lie=lambda x, t: t, fix=lambda e: {}, first=range(B), bad=(2, 3)):
    """It gives the engine and party 0, if the pool gets ready and all coins open. lie(label, value) changes an opened value of coin 2."""
    e = Engine(net, [i for i in S if i not in bad], fix)
    p = {i: Maker(net, i, e, i in bad) for i in S}
    each = lambda name, **m: (lambda out: None if any(out[i] is None for i in e.honest) else out)({i: getattr(p[i], name)(**m) for i in S})

    def program(blocks):
        got = each("opens", sid=net.rng.bytes(16), blocks=blocks)
        while got and not isinstance(got[0], str):
            got = each("program", sums=obj(lie(x, int(t)) % P if k == 2 else t for (k, x), t in zip(p[0].wait, sum(got.values()) % P)))
        return got
    got = program(list(first)) and each("points")
    for name in ("values", "check"):
        got = got and each(name, sums=sum(got.values()) % P)
    later = [b for b in range(B) if b not in first]
    return (e, p[0]) if got and each("accept") and (not later or program(later)) else None


true = lambda x, k: (x[0].a[x[0].place["u", k]] + x[1].known[k]["last"] - C.value(x[0].bits(k))) % P == 0
false = lambda **k: lambda n: (lambda x: x and not true(x, 2))(pool(n, **k))
moved = lambda at: lambda x, t: t + (x == at)


def one_mask(n):
    """The squares of r and of its inverse open under one mask. The opened values then leave one sum of the bits."""
    x = pool(n)
    c, u, v, t = (x[1].known[0][y] for y in ((0, R), (0, R + 1), (0, R + 2), (1, 0)))
    return [s for s in range(12) if ((s - t) ** 2 - c * c * pow(s - t, -2, P) - u + v) % P == 0] == [x[0].total(0)]


TABLE = [("a weight on iv", "a false product of r and its inverse gives a false coin", [false(lie=moved((0, R)))]),
         ("a weight on the wires of round 0", "a false square of r does the same", [false(lie=moved((0, R + 1)))]),
         ("a weight on t", "a false sum of the bits does the same", [false(lie=moved((1, 0)))]),
         ("a weight on later wires", "a false wire does the same", [false(lie=moved((2, 0)))]),
         ("iv is not zero", "an inverse that is zero, which the play is handed, gives a false coin on true openings", [false(fix=lambda e: {("s", 2, INVERSE): 0})]),
         ("t is no value", "an opened sum among the values, which the play is handed, rules out one value in a ready pool", [lambda n: (lambda x: x and x[1].known[2][1, 0] < 12)(pool(n, fix=lambda e: {("s", 2, R): (e.total(2) - (e.total(2) + 1) % 12) % P}))]),
         ("all blocks before the check", "a block that opens after the check has a false coin", [false(lie=moved("last"), first=[0])]),
         ("a slot for each value", "two wires under one mask show the sum of the bits", [one_mask])]
HONEST = [lambda n, bad=bad: (lambda x: x and all(true(x, k) for k in COINS))(pool(n, bad=bad)) for bad in ((), (3,), (1, 2, 3))]
