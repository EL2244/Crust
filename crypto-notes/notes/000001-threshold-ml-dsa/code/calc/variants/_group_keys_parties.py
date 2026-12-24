"""Parties for group_keys_inputs.py: Tables A to C of proofs/glaze-group-keys.md as steps on messages.

A Host is one party on its disk, a Run one key generation in either form, and a Dealer deals once. Hashes, the KEM, signatures, tags, the secret channel of a deal
and all steps of signing before Answer are ideal. Forms are small keys whose values are linear forms over the field of the kit. The world gives each variable
a number, tests read the numbers, and the rank of the view decides what shows. Vectors are keys at full size.
"""
from functools import cache, wraps
from itertools import combinations
from math import comb, lcm, sqrt

from _group_keys import KEYS, Fr, Key, windows
from _inputs_kit import *

ZERO, PLAIN, TIED, CAP = bytes(32), 5, 6, 8      # two version bytes, and the cap on runs
rng_of = lambda *a: np.random.default_rng(list(H(*a)))


def weight(xs, x, at, q):
    """The Lagrange weight of the point x among xs, at the place at."""
    out = 1
    for y in xs:
        out = out if y == x else out * (at - y) * pow(x - y, -1, q) % q
    return out


def through(points, at, q): return sum(v * weight(list(points), x, at, q) % q for x, v in points.items()) % q


class Table:
    """Rows and classes of a build. A class holds T, N, h, the modulus, the variances, and for the tied form the screen and the bar."""

    def __init__(t, alg, **other):
        t.rows, t.classes, t.other = {}, {}, other
        for no, (T, N, h, size) in alg.rows.items():
            t.rows[no] = dict(cls=(T, N, h), size=size)
            t.classes[T, N, h] = dict(T=T, N=N, h=h, q=alg.q, wide=1, noise=1, weights=None)

    def numbers(t, rows, version): return t.classes[t.rows[rows[0]]["cls"]] | (dict(screen=1, bar=1) if version == TIED else {})
    def digest(t, rows, version): return H("class", [(r, t.rows[r]) for r in rows], t.numbers(rows, version))


@cache
def key_of(T, N, h): return KEYS.get((T, N, h)) or Key(T, N, h)


class Forms:
    """Three or eight values in the first part, two in the second, and six rows in a projection."""

    q, n2, K, width, bar, keep = PRIME, 2, 6, 30, 250, True
    rows = {1: (4, 6, 2, 4), 2: (4, 6, 2, 6), 3: (4, 6, 3, 4), 4: (4, 6, 3, 6), 5: (5, 8, 3, 5), 6: (5, 8, 2, 5), 7: (4, 6, 2, 5), 8: (4, 6, 2, 4), 9: (4, 7, 3, 4), 15: (3, 4, 2, 3)}

    def __init__(a, n1=3): a.n1 = n1
    def zeros(a, count): return np.array([Lin(0)] * count, object)
    def uniform(a, net, key, count): return net.draw(key, count, lambda r: r.integers(0, PRIME, count))
    def normal(a, net, key, count, dev): return net.draw(key, count, lambda r: np.rint(r.standard_normal(count) * dev)) if dev else a.zeros(count)
    def copy(a, net, key, alpha): return a.normal(net, key, a.n1 + a.n2, min(sqrt(alpha), 4))
    def screen(a, net, key, wide): return a.normal(net, key, a.K, a.width * wide)

    def part(a, net, key, copy, m, noise):
        """The noise less the residue is one variable, whose number makes the quotient whole."""
        n = net.centred(copy)
        gap = lambda r: m * np.rint(n / m + r.standard_normal(len(n)) * sqrt(8) * noise) - n
        return (copy + (net.draw(key, len(n), gap) if noise else gap(net.rng).astype(int))) * pow(m, -1, PRIME)

    def matrix(a, rho): return rng_of("A", rho).integers(0, PRIME, (a.n2, a.n1)).astype(object)
    def image(a, A, x): return A.dot(x[:a.n1]) + x[a.n1:a.n1 + a.n2]
    def project(a, key): return (rng_of(key).integers(0, 2, (a.K, a.n1 + a.n2)) - rng_of(key, 1).integers(0, 2, (a.K, a.n1 + a.n2))).astype(object)
    def public(a, key, count): return np.array([Lin(int(x)) for x in rng_of(key).integers(0, PRIME, count)], object)
    def rest(a, terms, m, over): return sum((x * (w.numerator * pow(w.denominator, -1, PRIME)) for w, x in terms), a.zeros(a.n1 + a.n2))
    def passes(a, net, rest, row): return row not in net.fail      # the key check is ideal
    def short(a, net, z, bar): return (net.centred(z) ** 2).sum() <= a.K * (a.bar * bar) ** 2
    def pack(a, x, over=0): return dict(v=x, over=over)
    def sized(a, p, count): return isinstance(p, dict) and p.keys() == {"v", "over"} and len(p["v"]) == count
    def below(a, p): return not p["over"]
    def unpack(a, p): return p["v"]


class World(Net):
    """The net, the numbers of the variables, what honest parties have drawn, and the judge."""

    def __init__(n, seed=0, drop=(), alg=None):
        super().__init__(seed, drop)
        n.alg, n.val, n.parts, n.copies, n.fail, n.verdicts, n.sealed = alg or Forms(), {0: 1}, {}, {}, set(), [], {}
        n.table = Table(n.alg)
        n.tell(ZERO)

    def on(n, rule):
        """False if the rule is dropped. For rules that fix a string which several parties form alike."""
        n.met.add(rule)
        return rule not in n.drop

    def keys(n, kind, sk):
        n.sks[flow(32, kind, sk)] = sk
        return sk, flow(32, kind, sk)

    def G(n, parents, *label):
        out = flow(32, "G", parents, label)
        n.rule(parents, out)
        return out

    def draw(n, key, count, law):
        out = n.stream(key, count)
        for x, v in zip(out, law(rng_of(key))):
            n.val.setdefault(next(iter(x.c)), int(v) % PRIME)
        return out

    def centred(n, x): return np.array([(sum(v * n.val[k] for k, v in Lin.__add__(y, 0).c.items()) + PRIME // 2) % PRIME - PRIME // 2 for y in x])

    def rank(n, *lists):
        known, pivots, out = n.close(), {}, []
        hidden = {v for (k, _, _), v in n.var.items() if k not in known}
        for forms in lists:
            for form in forms:
                r = {k: v for k, v in form.c.items() if k in hidden}
                while r:
                    lead = max(r)
                    if lead not in pivots:
                        inv = pow(r[lead], -1, PRIME)
                        pivots[lead] = {k: v * inv % PRIME for k, v in r.items()}
                        break
                    t, p = r[lead], pivots[lead]
                    r = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}
            out.append(len(pivots))
        return out

    def fixed(n, targets, *given):
        """The number of independent sums on the targets that the view fixes, beside the given forms."""
        [n.show(x) for ss, x, _ in n.sealed.values() if ss in n.close()]
        a, b = n.rank([*n.forms, *(y for x in given for y in x)], targets)
        return len(targets) - (b - a)

    def hidden(n, salt, good): return sum(n.parts[salt, i] for i in good)

    def offsets(n, salt, good):
        """What the proof hands out: each inner copy less the hidden key, all other copies and the other parts."""
        s = n.hidden(salt, good)
        rest = [y for (x, i), c in n.parts.items() if x == salt and i not in good for y in c]
        return rest + [y for (x, Z, W), c in n.copies.items() if x == salt for y in (c - s if set(Z) <= set(good) else c)]

    def seal(n, key, x, to):
        n.sealed[name := H(key, x)] = key, wire(x), to
        return name


def clean(keep=True):
    """A refusal leaves the fields of the party as they were. With keep False a pass does so too, and only the disk changes."""
    def mark(f):
        @wraps(f)
        def run(s, *a, **k):
            was, done = dict(vars(s)), False
            try:
                out, done = f(s, *a, **k), keep
                return out
            finally:
                if not done:
                    vars(s).clear(), vars(s).update(was)
        return run
    return mark


class Reader(Party):
    build = ""      # a build that departs from the text in one named place

    def base(s, *tests):
        """Tests that the base prints and that this toy never drops."""
        if not s.corrupt and not all(tests):
            raise Refused("base")

    def held(s, store, key):
        if key not in store:
            raise Refused("held")
        return store[key]

    def read(s, d, version=None):
        """(G0). Sets the numbers of the class."""
        t = s.net.table
        rows = [s.held(t.rows, r) for r in d["rows"]]
        s.v = d["version"] if s.net.on("version") or version is None else version
        s.need(listed_rows=max(d["rows"]) < 15, one_class=len({r["cls"] for r in rows}) == 1)
        s.need(cd=d["cd"] == t.digest(d["rows"], d["version"]) and s.build != "weights")      # this build has weights of its own, and so another digest
        c = t.numbers(d["rows"], s.v) | (dict() if s.net.on("own numbers") else d.get("numbers", {}))
        s.base(d["version"] in (PLAIN, TIED), rising(d["rows"]), rising(d["sets"]), len(d["keys"]) == c["N"], *(len({k[e] for k in d["keys"]}) == c["N"] for e in (0, 1)))
        s.base(*(rising(S) and S[-1] < c["N"] and len(S) in {r["size"] for r in rows} for S in d["sets"]))
        s.d, s.did, s.c, s.T, s.N, s.h, s.q, s.a = d, H("description", d), c, c["T"], c["N"], c["h"], s.net.alg.q, s.net.alg
        s.m, s.key, s.memo = s.N - s.T + 1, key_of(c["T"], c["N"], c["h"]), {}

    def x(s, j): return j + s.net.on("points from one")
    def holders(s): return list(combinations(range(s.N), s.h))
    def derives(s, i, j): return (j - i) % s.N < s.T - (not s.net.on("derived count"))
    def sets(s, i): return [S for S in s.d["sets"] or [S for z in {s.net.table.rows[r]["size"] for r in s.d["rows"]} for S in combinations(range(s.N), z)] if i in S]

    def root(s, G):
        if G not in s.memo:
            own = len(G) == 1 and s.net.on("own seed")
            sets = [G] if own else sorted(tuple(sorted(G + x)) for x in combinations([j for j in range(s.N) if j not in G], s.h - len(G)))
            s.memo[G] = s.net.G(tuple(s.held(s.seeds, U) for U in sets), "root", s.sid, G)
        return s.memo[G]

    def windows(s, Z): return windows(Z[1:] + Z[:1] if s.build == "order" and len(Z) > s.h else Z, s.h)

    def copy(s, i, Z, W):
        if (Z, W) not in s.memo:
            name = s.net.F(s.root(W), "copy", s.salt, Z if s.net.on("set in label") else len(Z), W)
            x = s.a.copy(s.net, name, s.key.alpha[len(Z)] * s.c["wide"]) * (-1 if s.build == "sign" else 1)
            if not s.a.keep:
                return x
            s.memo[Z, W] = x
        if not s.corrupt:
            s.net.copies.setdefault((s.salt, Z, W), s.memo[Z, W])
        return s.memo[Z, W]

    def weights(s, row, size):
        """The weights of the class of this row. A class has none for a size under its T, but a cheater forms what it likes."""
        key = key_of(*s.net.table.rows[row]["cls"])
        return key.weights(max(size, key.t) if s.corrupt else s.held({z: z for z in range(key.t, key.n + 1)}, size))

    def rest(s, i, S, row, size=None):
        w = s.c["weights"] or s.weights(row, size or len(S))
        if s.build == "weights":
            w = {(z, 1): Fr(1, s.key.kappa[z] * z * comb(s.m, z)) for z in range(1, s.m + 1)}
        sets = {Z: g for (Z, _), g in s.key.rest(i, S, w).items()}
        return s.a.rest([(g, s.copy(i, Z, W)) for Z, g in sets.items() for W in s.windows(Z) if i in W], s.m, lcm(*s.key.kappa.values()))

    def total(s, i, j):
        """Sum(i, j)."""
        if i == j:
            return s.copy(i, (i,), (i,))
        a, b = sorted((i, j))
        least = lambda z: sorted((*range(u), a, *range(a + 1, a + 1 + v), b, *range(b + 1, b + z - 1 - u - v)) for u in range(min(a, z - 2) + 1)
                                 for v in range(min(b - a - 1, z - 2 - u) + 1) if b + z - 1 - u - v <= s.N)      # the first set for each pair of ranks
        first = lambda z: next(((Z, W) for Z in least(z) for W in s.windows(Z) if i in W and j in W), None)
        return sum(s.copy(i, *x) for x in map(first, range(2, s.m + 1)) if x)

    def passes(s, rest, row):
        if not s.corrupt:
            s.net.verdicts.append((row, H(rest)))
        return s.a.passes(s.net, rest, row)

    def check(s, i):
        """(G5)."""
        rows = [(r, s.net.table.rows[r]["size"]) for r in s.d["rows"]]
        s.need(check=lambda: all([s.passes(s.rest(i, S, r), r) for S in s.sets(i) for r, z in rows if z == len(S)]))

    def part(s, i, secret):
        out = s.a.part(s.net, s.net.F(secret, "centre", s.salt, i), s.copy(i, (i,), (i,)), s.m, s.c["noise"])
        s.net.parts[s.salt, i] = out
        return out

    def stream(s, i, j, count):
        """The point or the cover from i to j."""
        ends = (i, j) if s.net.on("direction") else sorted((i, j))
        return s.a.uniform(s.net, s.net.F(s.root(tuple(sorted((i, j)))), "point" if s.derives(i, j) else "cover", s.salt, *ends), count)

    def poly(s, i, value): return {0: value} | {s.x(j): s.stream(i, j, len(value)) for j in range(s.N) if j != i and s.derives(i, j)}
    def pairs(s, i, kid): return {j: s.net.F(s.root(tuple(sorted((i, j)))), "pair", kid, sorted((i, j))) for j in range(s.N) if j != i}
    def drawn(s, i): return H("drawn", s.salt, i, [s.total(i, j) for j in range(s.N)])

    def body(s, i, kid, share):
        out = dict(pairs=s.pairs(i, kid), share=s.a.pack(share))
        row = {s.net.table.rows[r]["size"]: r for r in s.d["rows"]}
        return out | (dict(rests=[s.rest(i, S, row[len(S)]) for S in s.sets(i)]) if s.d["sets"] else dict(seeds={U: x for U, x in s.seeds.items() if i in U}, drawn=s.drawn(i)))

    def string(s, i, rec, body): return dict(i=i, rec=rec, body=body, end=H("store", H("id", rec), i, body))

    def flat(s, values, at=None):
        """The points lie on polynomials of degree T - 1 or less. Gives the verdict and the value at 0, read through the first T points."""
        at = at or [s.x(l) for l in range(s.N)]
        first = dict(zip(at[:s.T], values))
        off = [(through(first, x, s.q) - v) % s.q for x, v in zip(at[s.T:], values[s.T:])]
        return all(not (s.net.centred(x) if x.dtype == object else x).any() for x in off), through(first, 0, s.q)

    def record(s, rec, kid, cert, short):
        """(G8), whole or in the short form."""
        s.base(rec.keys() == {"did", "sid", "lst", "salt", "rho", "t"}, s.a.sized(rec["t"], s.a.n2), s.a.below(rec["t"]), H("id", rec) == kid)
        s.need(did=rec["did"] == s.did)
        if not short:
            s.need(certificate=lambda: len(cert) == s.N and all(s.net.valid(k[0], x, "certify", kid, l) for l, (k, x) in enumerate(zip(s.d["keys"], cert))))


class Run(Reader):
    """One run of key generation. It lives in memory and takes each round once and in order. A cheater's run takes bends, which change what it sends."""

    def __init__(s, host, bend=None):
        super().__init__(host.net, host.name, host.corrupt)
        s.host, s.build, s.at, s.bend = host, host.build, 1, bend or {}

    def turn(s, r):
        at, s.at = s.at, None
        s.base(at is not None)      # a refusal has ended the run, or it has stored its key
        s.need(in_order=at == r)

    def draw(s, kind, x=0): return s.net.F(s.run, "draw", kind, x)
    def dealer(s, x, U): return x % s.N if not s.net.on("dealer member") else U[x % s.h] if s.net.on("dealer rank") else (U + (None,) * s.m)[x % s.m]
    def between(s, a, b): return [U for U, y in s.dealers.items() if y == a and b in U]
    def same(s, a, b, link): return H("same", s.sid, a, b, link, s.root(tuple(sorted((a, b)))))
    def wide(s): return s.a.n1 + (s.a.n2 + s.a.K if s.v == TIED else 0)
    def opens(s, l, coin, late): return H("coin", s.did, l, coin, late if s.v == TIED and s.net.on("cm holds later") else 0)

    def agree(s, i, j, e):
        on, me = s.net.on, s.i
        return H("agree", s.salt, i, j, s.root(tuple(sorted((i, j)))) if on("root in agree") else 0, s.total(me, i + j - me) if on("sum in agree") else 0, e if on("point in agree") else 0)

    @step("did", "version?", "count?", "bytes?")
    def one(s, did, version=None, count=None, bytes=None):
        s.turn(1)
        d, use = s.held(s.host.disk, ("description", did))
        s.need(use=use == "runs", approved_start=s.host.starts > 0)
        s.read(d, version)
        s.base(s.host.public in d["keys"])
        s.i = i = d["keys"].index(s.host.public)
        s.host.starts, s.host.disk["count"] = s.host.starts - 1, s.host.disk.get("count", 0) + 1
        count = s.host.disk["count"] if s.keeps("own count") or count is None else count
        s.base(count <= CAP)
        s.run = s.net.G((s.host.seed, s.fresh() if s.keeps("own bytes") or bytes is None else bytes), "run", did, i, count)
        s.others, s.coin, s.coin2 = [j for j in range(s.N) if j != i], s.draw(0), s.draw(0, 1)
        s.late = H("later", did, i, s.coin2)
        s.cm, s.out, parcels = s.opens(i, s.coin, s.late), {}, {}
        s.dealers = {U: y for x, U in enumerate(s.holders()) for y in [s.dealer(x, U)] if i in U or y == i}
        s.seeds = {U: s.draw(1, x) for x, (U, y) in enumerate(s.dealers.items()) if y == i} | {(i,): s.draw(6)}      # the others come in round 2
        for j in s.others:
            s.out[j] = link = s.net.encaps(d["keys"][j][1], s.draw(2, j))
            box = []
            for U in s.between(i, j):
                seed, pad = s.bend.get("seed", {}).get((U, j), s.seeds[U]), s.net.F(link[1], "pad", did, i, j, s.cm, link[0], U)
                s.net.rule((pad,), seed)
                box.append(xor(seed, pad))
            parcels[j] = link[0], box, H("tag", did, i, j, s.cm, link, box)
        s.at = 2
        return s.cm, parcels

    @step("every", "parts")
    def two(s, every, parts):
        s.turn(2)
        s.base(len(every) == s.N, sorted(parts) == s.others)
        s.base(every[s.i] == s.cm)
        s.cms, s.sid, got = every, H("view", s.did, every), {}
        for j, (ct, box, tag) in parts.items():
            got[j], sets = (ct, s.net.decaps(s.host.dk, ct)), s.between(j, s.i)
            s.base(len(box) == len(sets), tag == H("tag", s.did, j, s.i, every[j], got[j], box))
            s.seeds.update((U, xor(x, s.net.F(got[j][1], "pad", s.did, j, s.i, every[j], ct, U))) for U, x in zip(sets, box))
        s.at = 3
        return (s.coin, s.late) if s.v == TIED else (s.coin,), {j: s.same(s.i, j, got[j]) for j in s.others}

    @step("every", "parts")
    def three(s, every, parts):
        s.turn(3)
        i, a, tied = s.i, s.a, s.v == TIED
        s.base(len(every) == s.N, sorted(parts) == s.others, *(len(x) == 1 + tied for x in every))
        s.base(*(s.opens(l, x[0], x[-1]) == s.cms[l] for l, x in enumerate(every)))
        s.need(same=all(parts[j] == s.same(j, i, s.out[j]) for j in s.others))
        s.lates, toss = [x[-1] for x in every], flow(64, "toss", s.sid, [x[0] for x in every])
        s.rho, s.salt = toss[:32], toss[32:]
        s.A, s.mine = a.matrix(s.rho), s.part(i, s.draw(5))
        s.check(i)
        value = s.mine[:a.n1]
        if tied:
            s.chi = a.screen(s.net, s.net.F(s.draw(7), "screen", s.salt, i), s.c["screen"] * (s.build != "bare"))
            value = np.concatenate([s.mine, s.chi])
        s.f, out = s.poly(i, (value + s.bend.get("part", 0)) % s.q), {}
        for j in s.others:
            e = None
            if not s.derives(i, j):
                cover = s.stream(i, j, s.wide())
                cover[0 if not s.net.on("cover") else s.wide() if s.net.on("whole cover") else a.n1:] *= 0
                e = a.pack((through(s.f, s.x(j), s.q) + cover + s.bend.get("point", {}).get(j, 0)) % s.q, s.bend.get("over", 0))
            out[j] = e, s.agree(i, j, e)
        if not tied:
            masks = [(1 if j > i else -1) * a.uniform(s.net, s.net.F(s.root(tuple(sorted((i, j)))), "mask", s.salt, sorted((i, j))), a.n2) for j in s.others]
            s.commit((a.image(s.A, s.mine) + (sum(masks) if s.net.on("image masks") else 0)) % s.q)
        s.at = 4
        return ((s.coin2,) * (not s.net.on("coin after points")) if tied else (s.com,)), out

    def commit(s, v):
        s.op = s.a.pack(v), s.draw(3)
        s.com = H("commit", s.sid, s.i, s.op)

    def listed(s, coms):
        s.base(len(coms) == s.N)
        s.need(own_com=coms[s.i] == s.com)
        s.coms = coms

    @step("every", "parts")
    def four(s, every, parts):
        s.turn(4)
        i, a, tied = s.i, s.a, s.v == TIED
        s.base(len(every) == s.N, sorted(parts) == s.others)
        if not tied:
            s.listed([x[0] for x in every])
        s.share = through(s.f, s.x(i), s.q)
        for j, (e, tag) in parts.items():
            s.need(point_due=(e is None) == s.derives(j, i))
            s.base(e is None or a.sized(e, s.wide()))
            s.need(agree=tag == s.agree(j, i, e), point_range=e is None or a.below(e))
            got = s.stream(j, i, s.wide())
            if e is not None:
                got[0 if not s.net.on("cover") else s.wide() if s.net.on("whole cover") else a.n1:] *= 0
            s.share = (s.share + (got if e is None else a.unpack(e) - got)) % s.q
        s.at = 5
        if not tied:
            return (s.op,), {}
        s.commit((a.image(s.A, s.share) + s.bend.get("image", 0)) % s.q)
        return (s.com, s.coin2), {}

    def opened(s, ops):
        s.base(len(ops) == s.N, *(s.a.sized(x[0], s.a.n2) for x in ops))
        fits = [H("commit", s.sid, l, x) == s.coms[l] for l, x in enumerate(ops)]
        s.need(own_opening=fits[s.i], openings=all(fits[j] for j in s.others), image_range=all(s.a.below(x[0]) for x in ops))
        return [s.a.unpack(x[0]) for x in ops]

    @step("every", "parts")
    def five(s, every, parts):
        s.turn(5)
        if s.v != TIED:
            return s.store(sum(s.opened([x[0] for x in every])) % s.q, ())
        s.listed([x[0] for x in every])
        fits = [H("later", s.did, l, x[1]) == s.lates[l] for l, x in enumerate(every)]
        s.need(own_later=fits[s.i], later=all(fits[j] for j in s.others))
        s.P = s.a.project(H("project", s.sid, [x[1] for x in every]))[::-1 if s.build == "rows" else 1]
        n = s.a.n1 + s.a.n2
        s.z = s.a.pack((s.P.dot(s.share[:n]) + s.share[n:]) % s.q)
        s.at = 6
        return (s.op, s.z), {}

    @step("every", "parts")
    def six(s, every, parts):
        s.turn(6)
        a, zs = s.a, [x[1] for x in every]
        (level, t), _ = s.flat(s.opened([x[0] for x in every])), s.base(*(a.sized(z, a.K) for z in zs))
        even, z0 = s.flat([a.unpack(z) for z in zs])
        s.need(z_range=all(a.below(z) for z in zs), own_z=H(zs[s.i]) == H(s.z), image_degree=level, z_degree=even, size_at_zero=a.short(s.net, z0, s.c["bar"]))
        probe = s.P.dot(a.public(H("probe", s.salt), a.n1 + a.n2)) % s.q
        s.share = s.share[:a.n1]
        return s.store(t, (zs if s.net.on("z in list") else 0, probe if s.net.on("probe") else 0))

    def store(s, t, more):
        """Steps 11 to 13."""
        rec = dict(did=s.did, sid=s.sid, lst=H("list", s.sid, s.coms if s.net.on("com in list") else 0, more), salt=s.salt, rho=s.rho, t=s.a.pack(t))
        s.rec, s.kid = rec, H("id", rec)
        s.host.write(s.string(s.i, rec, s.body(s.i, s.kid, s.share)), "runs", s.kid)
        return (s.net.sign(s.host.sk, "certify", s.kid, s.i),), {}


class Dealer(Reader):
    def __init__(s, net, corrupt=False, sk=None):
        super().__init__(net, "dealer", corrupt)
        (s.sk, s.vk), s.approved, s.fault = net.keys("sig", sk or s.fresh()), {}, {}

    def draw(s, kind, G=()): return s.net.F(s.k, "dealt", kind if s.net.on("kind of draw") else 0, G if s.net.on("set of draw") else 0)

    @step("did", "bytes?")
    def deal(s, did, bytes=None):
        """Gives the digest of the reservation. The bytes come from the caller, and a play may repeat them."""
        d = s.held(s.approved, did)
        s.read(d)
        s.need(plain_deal=s.v == PLAIN)
        while True:
            s.k, s.memo = s.net.F(bytes or s.fresh(), "deal", did if s.net.on("did in key") else 0), {}
            s.sid, s.salt, s.rho = s.draw("sid"), s.draw("salt"), s.draw("rho")
            s.seeds, bytes = {U: s.draw("seed", U) for U in s.holders() + [(i,) for i in range(s.N)]}, None
            parts = [s.part(i, s.draw("centre", (i,))) for i in range(s.N)]
            try:
                [s.check(i) for i in range(s.N)]
                break
            except Refused:
                s.net.fail = set()
        polys = [s.poly(i, x[:s.a.n1] % s.q) for i, x in enumerate(parts)]
        s.rec = dict(did=did, sid=s.sid, lst=ZERO, salt=s.salt, rho=s.rho, t=s.a.pack(s.a.image(s.a.matrix(s.rho), sum(parts)) % s.q))
        s.kid = H("id", s.rec)
        shares = [(sum(through(f, s.x(i), s.q) for f in polys) + s.fault.get(i, 0)) % s.q for i in range(s.N)]
        s.need(dealer_degree=s.flat(shares)[0] and s.flat([*shares[:s.T], sum(parts)[:s.a.n1] % s.q], [*map(s.x, range(s.T)), 0])[0])
        s.strings = [s.string(i, s.rec, s.body(i, s.kid, x)) for i, x in enumerate(shares)]
        s.digest, s.confirmed = H("reserve", s.vk, s.rec["rho"], s.rec["t"]), set()
        return s.digest

    @step("i", "word")
    def confirm(s, i, word):
        s.base(isinstance(i, int) and 0 <= i < s.N)
        s.need(confirm=s.net.valid(s.d["keys"][i][0], word, "confirm", s.vk, s.digest))
        s.confirmed.add(i)
        return True

    def hand(s):
        """The strings, each sealed for one place under a key of its channel and tagged. Gives these entries. After the erasure, left holds what a later read of the dealer finds."""
        s.base(len(s.confirmed) == s.N)
        keys = [s.fresh() for _ in s.strings]
        s.net.show(s.rec)
        out = [dict(dealer=s.vk, sealed=s.net.seal(k, x, to), tag=s.net.sign(s.sk, "entry", s.d, x)) for k, x, to in zip(keys, s.strings, s.d["keys"])]
        s.left = [s.k] * (not s.keeps("erase key")) + keys * (not s.keeps("erase channel"))
        return out

    def announce(s): return dict(record=s.rec, certificate=(), word=s.net.sign(s.sk, "announce", s.rec))


class Verifier(Reader):
    @step("record", "certificate", "word")
    def take(s, record, certificate, word):
        """The description, its use and kid come from the caller. Gives the record that it takes."""
        s.read(s.d)
        short = s.use != "runs" if s.keeps("verifier form") else record["lst"] == ZERO
        s.need(dealer_word=s.use == "runs" or s.net.valid(s.use, word, "announce", record))
        s.need(named_kid=H("id", record) == s.kid)
        s.record(record, H("id", record), certificate, short)
        return record


class Host(Reader):
    """One party. Words of its application (descriptions, sets and messages that it approves) come by calls that are no steps."""

    def __init__(s, net, corrupt=False, build=""):
        s.seed = net.rng.bytes(32)
        super().__init__(net, s.seed.hex()[:6], corrupt)
        (s.sk, vk), (s.dk, ek) = net.keys("sig", flow(32, "identity", s.seed)), net.keys("kem", flow(32, "kem", s.seed))
        s.public, s.build, s.disk, s.tagkey = (vk, ek), build, {}, s.fresh()
        s.restart()
        if corrupt:
            net.tell(s.seed, s.sk, s.dk)

    def restart(s):
        s.rec, s.ok, s.tested, s.open, s.starts = None, set(), {}, {}, 0
        if not s.keeps("mark kept"):
            s.disk.pop("stopped", None)

    def approve(s, d, use): s.disk["description", H("description", d)] = d, use
    def tag(s, label, holder, string): return H(s.tagkey, label, holder, string)

    def write(s, string, label, holder):
        """The act that stores a key."""
        rec = string["rec"]
        g, at = ("g", H("g", rec["rho"], rec["t"])), ("string", H("id", rec), string["i"])
        s.base(s.disk.get(g, holder) == holder)
        s.need(no_string=at not in s.disk)
        label = label if s.keeps("label") else "deals"
        s.disk[g], s.disk[at] = holder, dict(string=string, label=label, holder=holder, tag=s.tag(label, holder, string))
        if s.corrupt:
            s.net.show(string)

    @step("dealer", "digest")
    def reserve(s, dealer, digest):
        s.base(any(k[0] == "description" and v[1] == dealer for k, v in s.disk.items()))
        s.disk.setdefault("digests", []).append((dealer, digest))
        return s.net.sign(s.sk, "confirm", dealer, digest)

    @step("dealer", "sealed", "tag")
    @clean(keep=False)
    def take(s, dealer, sealed, tag):
        _, x, to = wire(s.held(s.net.sealed, sealed))
        s.base(to == s.public)
        rec = x["rec"]
        d, use = s.held(s.disk, ("description", rec["did"]))
        s.need(entry_tag=s.net.valid(dealer, tag, "entry", d, x), named_dealer=use == dealer)
        s.read(d)
        s.base(0 <= x["i"] < s.N)
        s.need(own_place=d["keys"][x["i"]] == s.public, zero_at_import=rec["lst"] == ZERO)
        s.record(rec, H("id", rec), (), True)
        s.base(x["end"] == H("store", H("id", rec), x["i"], x["body"]))
        fits = [(a, b) for a, b in s.disk.get("digests", []) if b == H("reserve", a, rec["rho"], rec["t"])]
        s.need(reserved=bool(fits) and fits[0][0] == dealer)
        s.write(x, "deals", (dealer, H("reserve", dealer, rec["rho"], rec["t"])))
        return True

    @step("kid", "i", "certificate", "short?")
    @clean()
    def load(s, kid, i, certificate, short=None):
        x = s.held(s.disk, ("string", kid, i))
        string, rec = x["string"], x["string"]["rec"]
        s.need(keyed_tag=x["tag"] == s.tag(x["label"], x["holder"], string))
        s.read(s.held(s.disk, ("description", rec["did"]))[0])
        if s.keeps("form") or short is None:
            short = (rec["lst"] == ZERO or not s.keeps("zero at load")) and x["label"] == "deals"
        s.record(rec, kid, certificate, short)
        s.base(string["i"] == i < s.N, string["end"] == H("store", kid, i, string["body"]))
        s.rec, s.kid, s.i, s.sid, s.salt, s.A = rec, kid, i, rec["sid"], rec["salt"], s.a.matrix(rec["rho"])
        return True

    @step("row", "set", "size?", "points?", "entry?")
    def keys(s, row, set, size=None, points=None, entry=None):
        s.base(s.rec, "stopped" not in s.disk)
        s.base(set in s.ok, s.i in set)
        s.need(listed_row=row in s.d["rows"], rises=rising(set), below=max(set) < s.N, size=len(set) == s.held(s.net.table.rows, row)["size"],
               listed_set=not s.d["sets"] or set in s.d["sets"])
        string = s.disk["string", s.kid, s.i]["string"]
        body = string["body"]
        try:
            s.need(tag_again=string["end"] == H("store", s.kid, s.i, body))
            if s.d["sets"]:
                places = {S: k for k, S in enumerate(s.sets(s.i) if s.net.on("entry place") else s.d["sets"])}
                told = 0 if s.corrupt else None if s.keeps("own entry") else entry      # a cheater serves any entry
                rest = s.held(dict(enumerate(body["rests"])), s.held(places, set) if told is None else told)
            else:
                s.seeds, s.memo = body["seeds"], {}
                s.need(drawn=lambda: s.drawn(s.i) == body["drawn"])
                rest = s.rest(s.i, set, row, None if s.keeps("own weights") else size)
            s.base(s.passes(rest, row))
        except Refused as e:
            if e.args[0] != "held":      # a value that is not held: no verdict shows, and the party does not stop
                s.disk["stopped"] = True
            raise
        on = [s.x(j) for j in (set if s.keeps("own points") or points is None else points)]
        share = s.a.unpack(body["share"]) * weight(on, s.x(s.i), 0, s.q) % s.q
        s.tested[row, set] = dict(rest=rest, share=share, pairs=body["pairs"], scale=lcm(*range(1, s.m + 1)), more=s.a.tested(rest, row, s.m))
        return True

    @step("row", "set", "name")
    def attempt(s, row, set, name):
        """All steps up to Commit, for one attempt."""
        t = s.held(s.tested, (row, set))
        pairs = [s.held(t["pairs"], j) for j in set if j != s.i]
        T, N, _ = s.net.table.rows[row]["cls"]
        s.base(name not in s.open, ZERO not in pairs, len({*pairs}) == len(pairs))      # (V1)
        s.need(scale=t["scale"] == lcm(*range(1, N - T + 2)))
        s.need(rises=rising(set), size=len(set) == s.net.table.rows[row]["size"])       # (B0), (B5) and (V1)
        y, cells = s.a.nonce(s.net, s.A, t["more"], s.fresh())
        s.open[name] = dict(t=t, set=set, y=y)
        s.net.nonces[name, s.i] = y["y"]
        return cells

    @step("name", "message", "sums", "mu?")
    def score(s, name, message, sums, mu=None):
        x = s.held(s.open, name)
        s.base((x["set"], message) in s.ok, "pick" not in x)
        mu = s.a.digest(s.rec, message) if s.keeps("mu") or mu is None else mu
        s.net.used = s.net.used if s.corrupt else H(mu)
        x["pick"], x["label"] = s.a.steer(s.rec, s.A, len(x["set"]), mu, sums), H(name, x["set"], mu, sums)
        x["score"] = s.net.scores[name, s.i] = s.a.score(x["t"]["more"], x["y"], x["pick"])
        return x["score"]

    @step("name")
    def answer(s, name):
        """The ideal test has passed. The reply is the masked response."""
        x = s.held(s.open, name)
        s.base("pick" in x, s.net.passed(name))
        del s.open[name]
        count = s.a.n1 if s.net.on("whole mask") else s.a.n1 - 1
        masks = [(1 if j > s.i else -1) * s.a.uniform(s.net, s.net.F(x["t"]["pairs"][j], "mask", x["label"]), count) for j in x["set"] if j != s.i]
        z = s.a.respond(x["y"], x["pick"], x["t"]["share"])
        s.net.masks[name, s.i] = pad = z * 0
        pad[:count] += sum(masks) if s.net.on("response masks") else 0
        return (z + pad) % s.q


class Group:
    """The application, the network and the coordinator. They hold no secret but those of cheaters."""

    def __init__(g, net, rows, C=(), version=PLAIN, sets=(), builds={}, **change):
        g.net, g.C, g.a = net, set(C), net.alg
        g.T, g.N, g.h = net.table.rows[rows[0]]["cls"]
        g.all, g.good = range(g.N), [i for i in range(g.N) if i not in C]
        g.p = [Host(net, i in C, builds.get(i, "")) for i in g.all]
        g.d = dict(version=version, rows=tuple(rows), sets=tuple(sets), cd=net.table.digest(rows, version), keys=tuple(p.public for p in g.p)) | change
        g.did, g.cert, g.rec, g.count = H("description", g.d), (), None, 0
        net.nonces, net.masks, net.scores, net.passed, net.used = {}, {}, {}, lambda name: True, None

    def generate(g, bends={}, hook=None, version=None, use="runs"):
        """Relays the rounds. hook(round, j, every, parts) may change the reply to j. Gives True if all honest parties signed one record."""
        g.start(bends, use, **({} if version is None else dict(version=version)))
        return g.go(2, hook)

    def start(g, bends={}, use="runs", **more):
        for p in g.p:
            p.approve(g.d, use)
            p.starts += 1
        g.runs = [Run(p, bends.get(i)) for i, p in enumerate(g.p)]
        g.sent = [[g.net.show(r.one(did=g.did, **more)) for r in g.runs]]

    def reply(g, no, j):
        last = g.sent[no - 2]
        return [x[0] for x in last], {l: x[1][j] for l, x in enumerate(last) if l != j and j in x[1]}

    def step(g, no, j, every, parts): return g.net.show(getattr(g.runs[j], ("two", "three", "four", "five", "six")[no - 2])(every=every, parts=parts))

    def go(g, first, hook=None, last=None):
        for no in range(first, (last or 5 + (getattr(g.runs[0], "v", 0) == TIED)) + 1):
            if None in g.sent[-1]:
                return False
            g.sent.append([g.step(no, j, *(hook or (lambda no, j, *x: x))(no, j, *g.reply(no, j))) for j in g.all])
        return last or g.finish()

    def finish(g):
        """Cheaters sign any record. The certificate needs one kid at all honest parties."""
        if any(g.sent[-1][j] is None for j in g.good) or len({g.runs[j].kid for j in g.good}) > 1:
            return False
        g.rec, g.kid = g.runs[g.good[0]].rec, g.runs[g.good[0]].kid
        g.cert = [g.net.sign(g.p[j].sk, "certify", g.kid, j) if j in g.C else g.sent[-1][j][0][0] for j in g.all]
        return True

    def deal(g, dealer=None, bytes=None, take=True):
        g.dealer = x = dealer or Dealer(g.net)
        x.approved[g.did] = g.d
        [p.approve(g.d, x.vk) for p in g.p]
        digest = x.deal(did=g.did, **(dict(bytes=bytes) if bytes else {}))
        if not digest or not all([x.confirm(i=i, word=p.reserve(dealer=x.vk, digest=digest)) for i, p in enumerate(g.p)]):
            return False
        g.entries, g.rec, g.kid = x.hand(), x.rec, x.kid
        return not take or all([p.take(**e) for p, e in zip(g.p, g.entries)])

    def load(g, who=None, **more): return all([g.p[j].load(kid=g.kid, i=j, certificate=g.cert, **more) for j in who or g.all])

    def keys(g, row, S, told={}, approve=True):
        if approve:
            [g.p[j].ok.add(S) for j in S if j < g.N]
        return all([g.p[j].keys(row=row, set=S, **told.get(j, {})) for j in set(S) if j < g.N])

    def sign(g, row, S, message=b"m", tries=1, **more):
        """Attempts until one passes the ideal test. Gives the signature, or for forms the responses if no hidden mask is left in their sum. Then the mean of many releases shows."""
        who, a = [j for j in sorted(set(S)) if j < g.N], g.a
        [g.p[j].ok.add((S, message)) for j in who]
        for _ in range(tries):
            g.count = name = g.count + 1
            cells = [g.p[j].attempt(row=row, set=S, name=name) for j in who]
            if any(x is None for x in cells):
                return None
            sums = sum(cells)
            scores = [g.p[j].score(name=name, message=message, sums=sums, **more) for j in who]
            if None in scores or not a.window(g.net, row, sum(scores)):
                continue
            zs = [g.net.show(g.p[j].answer(name=name)) for j in who]
            if (out := a.combine(g, row, S, who, message, sums, zs, more.get("mu"))) is not None:
                return out

    def secret(g): return g.net.hidden(g.rec["salt"], g.good)

    def shows(g, offsets=False):
        """Sums on the key beyond those of its image, or on its honest part beside what the proof hands out."""
        s = g.secret() if offsets else g.net.hidden(g.rec["salt"], g.all)
        given = [g.a.image(g.a.matrix(g.rec["rho"]), s)] + ([g.net.offsets(g.rec["salt"], g.good)] if offsets else [])
        return g.net.fixed(list(s), *given) > g.a.n2

    def over(g):
        """Honest parties have drawn more inner copies than the budget counts."""
        return sum(x == g.rec["salt"] and set(Z) <= set(g.good) for x, Z, W in g.net.copies) > key_of(g.T, g.N, g.h).counts()[3]

    def barred(g, S):
        """The shares of S give no short preimage of t."""
        x = lambda j: g.p[j].x(j)
        s1 = through({x(j): g.a.unpack(g.p[j].disk["string", g.kid, j]["string"]["body"]["share"]) for j in S}, 0, PRIME)
        s2 = g.a.unpack(g.rec["t"]) - g.a.matrix(g.rec["rho"]).dot(s1)
        return abs(g.net.centred(np.concatenate([s1, s2]))).max() > 1000


def _forms():
    def combine(a, g, row, S, who, message, sums, zs, mu):
        t = [g.p[j].tested[row, S] for j in who if j in g.good]
        if g.net.rank(sum(g.net.masks[g.count, j] for j in who if j in g.good))[0]:
            return None
        share, rest = sum(x["share"] for x in t), sum(x["rest"] for x in t)
        g.net.show(np.concatenate([share, a.unpack(g.rec["t"]) - a.matrix(g.rec["rho"]).dot(share)]) - rest)
        g.net.released = mu or a.digest(g.rec, message)
        return zs
    Forms.tested = lambda a, rest, row, m: None
    Forms.nonce = lambda a, net, A, more, key: (dict(y=a.normal(net, key, a.n1, 100)), np.zeros(1, np.int64))
    Forms.digest = lambda a, rec, message: H("mu", rec["rho"], rec["t"], message)
    Forms.steer = lambda a, rec, A, size, mu, sums: 1 + H(mu, sums)[0]
    Forms.score = lambda a, more, y, pick: 0
    Forms.window = lambda a, net, row, total: True
    Forms.respond = lambda a, y, pick, share: y["y"] + share * pick
    Forms.combine = combine


_forms()


class Vectors:
    """Keys at 17 of 25 on ML-DSA-87. Normal values stand for the samplers, the check is in floating point, and the coin of the test is dealt."""

    n1, n2, K, keep, rows = 1792, 2048, 256, False, {10: (17, 25, 3, 25), 12: (17, 25, 2, 17), 13: (17, 25, 3, 17), 14: (17, 25, 4, 17)}

    def __init__(a):
        from _few import rime
        from _group_keys_rows import ROWS, variances
        a.st, a.ml = rime("_steer"), rime("_mldsa")
        a.st.FILTER.update({87: 1507})
        a.q, a.ps, a.rho, a.twist = a.ml.Q, a.ml.SETS[87], np.repeat([1.0, 0.663], [a.n1, a.n2]), np.exp(1j * np.pi * np.arange(256) / 256)
        a.line = {r: ROWS[r - 1].line.row for r in a.rows}
        a.var = {r: np.array([v[0]] * 7 + [v[-1]] + [v[1]] * 7, float)[:, None] for r in a.rows for v in [variances(ROWS[r - 1].line)[0]]}
        a.matrix, a.picks, a.keys = cache(a.matrix), {}, {}

    def fft(a, x): return np.fft.fft(x * a.twist.conj())
    def ifft(a, x): return (np.fft.ifft(x) * a.twist).real
    def uniform(a, net, key, count): return rng_of(key).integers(0, a.q, count)
    def copy(a, net, key, alpha): return np.rint(rng_of(key).standard_normal(3840) * a.rho * sqrt(alpha) * 32).astype(np.int64)
    def screen(a, net, key, wide): return np.rint(rng_of(key).standard_normal(256) * 900 * wide).astype(np.int64)
    def part(a, net, key, copy, m, noise): return (copy + np.rint(rng_of(key).standard_normal(3840) * 32 * m * sqrt(8)).astype(np.int64) + 16 * m) // (32 * m)
    def matrix(a, rho): return a.ml.expand_a(a.ps, rho)
    def image(a, A, x): return (a.ml.mat_vec(A, x[:a.n1] % a.q, a.ml.ZETAS) + x[a.n1:3840]) % a.q
    def project(a, key): return rng_of(key).integers(0, 2, (256, 3840)) - rng_of(key, 1).integers(0, 2, (256, 3840))
    def public(a, key, count): return rng_of(key).integers(0, a.q, count)
    def short(a, net, z, bar): return (a.ml.centred(z) ** 2).sum() <= 256 * (5700 * bar) ** 2
    def pack(a, x, over=0): return x + over * a.q
    def sized(a, p, count): return isinstance(p, np.ndarray) and len(p) == count
    def below(a, p): return bool((p < a.q).all())
    def unpack(a, p): return p

    def rest(a, terms, m, over):
        whole = 2 ** 24 * lcm(*range(1, m + 1)) * over
        return (sum(int(w * whole) * x for w, x in terms) + 2 ** 28 * over) // (2 ** 29 * over)

    def tested(a, rest, row, m=9):
        x = a.fft(rest.reshape(15, 256) / lcm(*range(1, m + 1)))
        gamma = (abs(x) ** 2 / a.var[row]).sum(0)
        kappa = np.sqrt(gamma / (1 - float(a.line[row].omega2)))
        return dict(row=row, x=x, kappa=kappa, phi=(1 - np.sqrt(1 - gamma / kappa ** 2)) / gamma)

    def passes(a, net, rest, row):
        k = a.tested(rest, row)["kappa"] ** 2
        return 60 * k.mean() + 54.9 * k.std() <= a.line[row].big_b ** 2

    def nonce(a, net, A, t, key):
        r, var = rng_of(key), a.var[t["row"]]
        g, n0 = r.standard_normal(257), r.standard_normal((15, 256)) * np.sqrt(var)
        pull = a.fft(g[:256]) / t["kappa"] - t["phi"] * (t["x"].conj() * a.fft(n0) / var).sum(0)
        y = np.rint(n0 + a.ifft(t["x"] * pull) + 16 * r.standard_normal(n0.shape)).astype(np.int64).ravel()
        a.row = t["row"]
        return dict(y=y[:a.n1], g=g), a.image(A, y) // 4092

    def key(a, rec): return a.ml.pk_encode(rec["rho"], a.ml.power2round(rec["t"])[0])
    def digest(a, rec, message): return a.ml.message_hash(a.key(rec), b"", message)

    def steer(a, rec, A, size, mu, sums):
        if (name := H(mu, sums)) not in a.picks:
            key = a.keys.setdefault(rec["rho"], None) or a.st.Key(a.ps, A, a.ml.power2round(rec["t"])[1], a.line[a.row].dev2, flips=6)
            a.keys[rec["rho"]], a.picks = key, {name: a.st.steer(key, mu, (sums * 4092 + size * 2046) % a.q)}
        return a.picks[name]

    def score(a, t, y, pick):
        if pick is None:
            return -99.0
        kc, b = a.ifft(t["kappa"] * a.fft(pick[3])), a.line[t["row"]].big_b
        return float(-(kc @ y["g"][:256] + sqrt(b * b - kc @ kc) * y["g"][256]) - b * b / 2)

    def window(a, net, row, total): return a.line[row].level / 1000 <= total + net.rng.exponential() < a.line[row].level / 1000 + 3.5
    def respond(a, y, pick, share): return y["y"] + a.ml.times(pick[3], share)

    def combine(a, g, row, S, who, message, sums, zs, mu):
        A = a.matrix(g.rec["rho"])
        pick = a.steer(g.rec, A, len(S), a.digest(g.rec, message), sums)
        return a.st.combine(a.ps, A, a.ml.power2round(g.rec["t"])[0], *pick[1:], (pick[0] + sum(zs)) % a.q) or None
