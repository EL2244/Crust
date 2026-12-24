"""Parties of the toy for proofs/glaze-lasting-pool-setup.md. The engine is ideal, and its transfers serve the trees with no run between."""
import functools

import numpy as np

from _inputs_kit import H, Party, Refused, flow, step, xor

P, Q = 16777153, 2 ** 89 - 1
NSK, NV, WIDE = 8, 20, 2
FORM = dict(deg=4, rank=2, k=3, d=2, bits=6, lanes=3, e=12, sw=2 ** 17, sy=2 ** 26, tied=NV)
LATE, SEEDED = dict(FORM, tied=NSK), dict(FORM, seeded=True)
inv = lambda a, m=Q: pow(a % m, -1, m)
mid = lambda a, m: (a + m // 2) % m - m // 2
def res(count, m, *label): return [int.from_bytes(x, "little") % m for x in (lambda s: [s[20 * i:20 * i + 20] for i in range(count)])(flow(20 * count, *label))]
def at(c, x): return sum(a * pow(x, i, Q) for i, a in enumerate(c)) % Q
def times(a, b): return [sum(a[i] * b[n - i] for i in range(len(a)) if 0 <= n - i < len(b)) % Q for n in range(len(a) + len(b) - 1)]
def plus(*ps): return [sum(p[i] for p in ps if i < len(p)) % Q for i in range(max(map(len, ps)))]
def scale(t, p): return [t * a % Q for a in p]


def through(xs, ys):
    out = [0] * len(xs)
    for x, y in zip(xs, ys):
        b, den = [1], 1
        for z in xs:
            if z != x:
                b, den = times(b, [-z, 1]), den * (x - z)
        out = plus(out, scale(y * inv(den), b))
    return out


def weight(j, s):
    out = 1
    for l in s:
        if l != j:
            out = out * (l + 1) * inv(l - j) % Q
    return out


cols = lambda f: [100 + c for c in range(2 * f["k"] - 1 + f["d"])]
spots = lambda f: list(range(1, f["k"] + 1))
bound = lambda f, n: 7 * f["sy"] * int(n ** 0.5 + 1) + n * P // 2 + 2 ** (f["e"] - 1) * 64
rows_of = lambda f, xs: [through(spots(f), (xs[i:i + f["k"]] + [0] * f["k"])[:f["k"]]) for i in range(0, len(xs), f["k"])]
dest = lambda x: x[1] if x[0] == "D" else x[2]
kids = lambda tw, x: (H("l", tw, x), H("r", tw, x))


def masked(sid, j, rnd, x):
    """The commitment of the base to a check share of three bytes: a fingerprint, and the value under a pad. The opening is rnd, and the same call takes the pad off."""
    out = flow(35, "commit", sid, j, "last", rnd)
    return out[:32], int.from_bytes(out[32:], "little") ^ x


def engine(rng, n, f):
    """What the functionality leaves at a pass: additive shares of v, mu, the key and MACs, and of a, D, aD for each ordered pair."""
    r = lambda: int(rng.integers(P))
    sk = [[int(rng.integers(2) - rng.integers(2)) for _ in range(4)] for _ in range(2)]
    mul = lambda a, b: [sum((1 if i + j < 4 else -1) * a[i] * b[j] for i in range(4) for j in range(4) if (i + j) % 4 == t) for t in range(4)]
    v = sk[0] + sk[1] + mul(sk[0], sk[0]) + mul(sk[0], sk[1]) + mul(sk[1], sk[1])
    mu, key, count = [r() for _ in range(f["lanes"])], r(), len(cols(f)) * f["bits"]
    vals = {"v": v, "mu": mu, "key": [key], "mac": [key * x for x in v + mu]}
    for j in range(n):
        for h in range(n):
            if j != h:
                a, d = [r() for _ in range(count)], [r() for _ in range(WIDE * (count // 4 + 1))]
                vals["a", j, h], vals["D", j, h] = a, d
                vals["z", j, h] = [a[t] * d[WIDE * (t // 4) + u] for t in range(count) for u in range(WIDE)]
    out = [{} for _ in range(n)]
    for name, xs in vals.items():
        for i in range(1, n):
            out[i][name] = [r() for _ in xs]
        out[0][name] = [(x - sum(out[i][name][t] for i in range(1, n))) % P for t, x in enumerate(xs)]
    return v, out


def act(*fields):
    """A step of the kit. A refused step does not count as passed, and it closes the run at this party."""
    def mark(f):
        run = step(*fields)(f)
        @functools.wraps(f)
        def closing(s, **msg):
            at, out = s.at, run(s, **msg)
            if out is None:
                s.at, s.closed = at, s.closed or s.keeps("refusal closes")
            return out
        return closing
    return mark


class Member(Party):
    """One run of one party. host holds what its runs share: the stores, the run that is open, the first bytes of its source and what stays beside a store. bend holds the changes of a cheater."""

    def __init__(s, net, i, n, t, keys, corrupt=False, form=FORM):
        super().__init__(net, i, corrupt)
        s.i, s.n, s.t, s.keys, s.own, s.host, s.at, s.bend = i, n, t, keys, form, dict(stores=[], open=None), -2, {}
        s.others, s.closed, s.shown = [j for j in range(n) if j != i], False, set()

    def live(s):
        if s.closed:
            raise Refused("refusal closes")
        s.need(one_run=s.host["open"] is s)

    def turn(s, number):
        s.live()
        s.need(order=s.at == number - 1)
        s.at = number

    def forms(s, rule): return s.corrupt and rule not in s.net.drop or s.keeps(rule)
    def handed(s, src, name):
        """The label of a cover in step 1: kind and number of the field, sender and receiver."""
        order = [x for x in s.sh if isinstance(x, tuple) and x[0] == name[0] and dest(x) == dest(name)]
        return ("hand", name[0], order.index(name)) + ((src, dest(name)) if s.forms("direction") else ())

    def flow(s, j, count, m, *label): return res(count, m, s.keys[j], s.dg, *label)
    def spread(s, dealer, stream):
        """A stream over the values that this dealer deals, in rising order, with 0 at the other values."""
        left = iter(stream)
        return [next(left) if dealer in d else 0 for d in s.dealers]
    def point(s, j, dealer): return s.spread(dealer, res(NV, Q, s.keys[j], s.dg if s.forms("digest in points") else b"", "point", (dealer, j if dealer == s.i else s.i) if s.forms("direction in points") else None))
    def veil(s, j, dealer): return s.spread(dealer, s.cover("deal cover", j, NV, Q, "deal", dealer if s.forms("direction") else None))
    def cover(s, rule, j, count, m, *label): return s.flow(j, count, m, *label) if s.forms(rule) else [0] * count
    def pad(s, rule, count, m, label): return [sum(x) % m for x in zip(*[[(1 if s.i < j else -1) * y for y in s.cover(rule, j, count, m, label)] for j in s.others])]
    def link(s, j, src, count): return res(count, P, s.keys[j], "link", H(s.sid, sorted([s.i, j])), src)      # the pad of the link under the differences d, on the sid of the pair
    def tag(s, j, src, dst, *m): return H("tag", s.keys[j], src, dst, s.dg, m)
    def tagged(s, box): return {j: (m, s.tag(j, s.i, j, m)) for j, m in box.items()}
    def read(s, box):
        s.need(tag=lambda: sorted(box) == s.others and all(t == s.tag(j, j, s.i, m) for j, (m, t) in box.items()))
        return {j: m for j, (m, t) in box.items()}
    def draw(s, *label): return H("draw", s.coins, s.sid, label)
    def gauss(s, w, count, label): return [int(round(x * w)) for x in np.random.default_rng(list(s.draw(label))).normal(size=count)]

    @act("form")
    def start(s, form):
        s.need(task=form == s.own, no_store=not s.host["stores"])
        s.coins = s.fresh() if s.keeps("fresh bytes") else s.host.setdefault("bytes", s.fresh())      # a cheater takes its first bytes again
        s.f, s.nonce, s.at, s.host["open"] = form, H("nonce", s.coins, form), -1, s
        return s.nonce

    @act("nonces")
    def named(s, nonces):
        s.turn(0)
        s.need(own_nonce=len(nonces) == s.n and nonces[s.i] == s.nonce)
        s.sid = H("sid", s.f, nonces)
        s.dg, s.entry = H(s.sid), s.draw("entry")
        return s.entry

    @act("entries")
    def listed(s, entries):
        """The lists of the engine's rounds, as one new value of each party. So the digest of the pass holds a draw of each."""
        s.live()
        s.need(own_entry=len(entries) == s.n and entries[s.i] == s.entry)
        s.dg = H(s.dg, entries)
        return True

    def passed(s, share): s.sh = share

    @act("dealers?")
    def hand(s, dealers=None):
        s.turn(1)
        f, box = s.f, {}
        s.dealers = [[(x + u) % s.n for u in range(s.t)] for x in range(NV)] if s.keeps("dealers") or dealers is None else dealers
        count = len(cols(f)) * f["bits"]
        s.K = {h: [res(WIDE, P, s.draw("K", h, t)) for t in range(count)] for h in s.others}
        if not s.corrupt and not s.keeps("fresh K"):
            s.K = {h: [x[t // 4 * 4] for t in range(count)] for h, x in s.K.items()}
        for name, xs in s.sh.items():
            if isinstance(name, tuple):
                to = dest(name)
                if name[0] == "z" and name[1] == s.i:
                    xs = [x + y for x, y in zip(xs, sum(s.K[to], []))]
                if name[0] == "z":
                    xs = [x + y for x, y in zip(xs, s.pad("hand pad", len(xs), P, name))]
                if to != s.i:
                    box[name] = [(x + y) % P for x, y in zip(xs, s.cover("cover", to, len(xs), P, *s.handed(s.i, name)))]
        s.w = s.spread(s.i, s.gauss(f["sw"] if s.corrupt or s.keeps("mask") else 0, NV, "w"))
        s.secret = s.bend.get("secret", lambda x: x)([s.draw("piece", 0), s.draw("piece", 1)])
        lift = [(x + w + p) % P for x, w, p in zip(s.bend.get("lift", lambda x: x)(s.sh["v"]), s.w, s.pad("lift pad", NV, P, "lift"))]
        return dict(box=box, lift=lift, com=[H("com", s.sid, s.i, u, x) for u, x in enumerate(s.secret)])

    @act("sums", "o", "coms")
    def deal(s, sums, o, coms):
        s.turn(2)
        s.need(own_place=len(coms) == s.n and coms[s.i] == [H("com", s.sid, s.i, u, x) for u, x in enumerate(s.secret)])
        mine = [x for x in s.sh if isinstance(x, tuple) and dest(x) == s.i]
        s.need(counts=len(o) == NV and sorted(sums) == sorted(mine) and all(len(sums[x]) == len(s.sh[x]) for x in mine))
        s.got = {}
        for name, xs in sums.items():
            off = [s.cover("cover", j, len(xs), P, *s.handed(j, name)) for j in s.others]
            own = [x + y for x, y in zip(s.sh[name], s.pad("hand pad", len(xs), P, name))] if name[0] == "z" else s.sh[name]
            s.got[name] = [(x + y - sum(c)) % P for x, y, *c in zip(xs, own, *off)]
        s.dg, s.o, s.coms = H(s.dg, o, coms), [mid(x, P) for x in o], coms
        after = lambda j: [(j + u) % s.n for u in range(1, s.t)]
        seeded = {j: s.point(j, s.i) for j in after(s.i)}
        polys = [through([0] + [j + 1 for j in seeded], [-s.w[x]] + [p[x] for p in seeded.values()]) if s.i in s.dealers[x] else [0] for x in range(NV)]
        given = [s.point(j, j) for j in s.others if s.i in after(j)]
        s.part = [s.o[x] + at(polys[x], s.i + 1) + sum(y[x] for y in given) for x in range(NV)]
        s.from_ = [j for j in s.others if s.i not in after(j)]
        s.b = {j: res(len(s.got["a", j, s.i]), 2, s.draw("b", j)) for j in s.others}
        points = {j: [(at(polys[x], j + 1) + c) % Q for x, c in enumerate(s.veil(j, s.i))] for j in s.others if j not in seeded}
        return dict(points=s.bend.get("points", lambda x: x)(points), d=s.tagged({j: [(b - a + x) % P for b, a, x in zip(s.b[j], s.got["a", j, s.i], s.link(j, s.i, len(s.b[j])))] for j in s.others}))

    def leaf_rows(s, j, h, c, leaves, count, domain="set-up", sid=None):
        """For each row, the residues of all leaves of a column. A leaf has one stream, and each row reads a place of its own."""
        label = [x if s.forms(rule) else None for rule, x in (("domain", domain), ("session in labels", sid or s.sid), ("column in labels", c))] + ([j, h] if s.forms("direction in labels") else sorted([j, h]))
        streams = [res(count, Q, label, u, x) if x else [0] * count for u, x in enumerate(leaves)]
        return [[x[r if s.forms("place of a row") else 0] for x in streams] for r in range(count)]

    def seeded(s, h, c, count):
        """The stream that stands for the tags on rows of shares, from one seed of the prover."""
        x = res(count, Q, s.draw("tags"), s.sid, s.i, h if s.forms("verifier in seeded tags") else None, c if s.forms("column in seeded tags") else None)
        return x if s.forms("row in seeded tags") else x[:1] * count

    @act("total", "d")
    def commit(s, total, d):
        s.turn(3)
        d, f, add = s.read(d), s.f, sum
        s.need(counts=len(total) == NV and all(len(x) == len(cols(f)) * f["bits"] for x in d.values()))
        d = {j: [(x - y) % P for x, y in zip(m, s.link(j, j, len(m)))] for j, m in d.items()}
        off = [s.veil(j, j) for j in s.from_]
        s.share = [(x + y - add(c)) % Q for x, y, *c in zip(s.part, total, *off)]
        s.Y = [g + mid(m - g, P) for m, g in zip(s.sh["mu"], s.gauss(f["sy"], f["lanes"], "g"))]
        held, ys = s.bend.get("share", lambda x: x)(s.share), s.bend.get("Y", lambda x: x)(s.Y)
        m = res(2 * f["k"] - 1, Q, s.draw("M"))
        goal = s.pad("pad in M", 1, Q, "M")[0]
        m[0] = (m[0] + (goal - add(at(m, x) for x in spots(f))) * inv(f["k"])) % Q
        m0 = res(f["k"], Q, s.draw("M0")) if s.corrupt or s.keeps("row mask") else [0] * f["k"]
        s.held, s.ys, s.rows = held, ys, rows_of(f, held[:f["tied"]]) + rows_of(f, ys) + [m0, m]
        s.vecs = s.bend.get("vecs", lambda x: x)([[at(r, c) for c in cols(f)] for r in s.rows])
        s.tags, s.leaves, box = {}, {}, {}
        for h in s.others:
            trees, diffs, moves, s.tags[h], s.leaves[h] = [], [], [], [], []
            for c in range(len(cols(f))):
                level, sums = [s.draw("root", h, c)], []
                for depth in range(f["bits"]):
                    t, tw = c * f["bits"] + depth, (s.sid, s.i, h, c, depth)
                    level = [y for x in level for y in kids(tw, x)]
                    dd = s.got["D", s.i, h][WIDE * (t // 4):WIDE * (t // 4) + WIDE]
                    low = [(k - d[h][t] * x) % P for k, x in zip(s.K[h][t], dd)]
                    fold = lambda xs: xs[0] if len(xs) == 1 else xor(xs[0], fold(xs[1:]))
                    sums.append([xor(fold(level[u::2]), H("ot", tw, [(y + u * x) % P for y, x in zip(low, dd)])) for u in (0, 1)])
                marks = [H("mark", s.sid, c, x) for x in level]
                trees.append((sums, fold(marks), H(marks)))
                rs = s.leaf_rows(s.i, h, c, level, len(s.rows))
                diffs.append([(s.vecs[r][c] - add(x)) % Q for r, x in enumerate(rs)])
                tags = [add(u * y for u, y in enumerate(x)) % Q for x in rs]
                stream = s.seeded(h, c, len(s.rows) - 3) if f.get("seeded") else []
                moves.append([(x - y) % Q for x, y in zip(stream, tags)])
                s.tags[h].append(stream + tags[len(stream):])
                s.leaves[h].append(level)
            box[h] = (s.bend.get("trees", lambda x: x)(trees), diffs, moves)
        return s.tagged(box)

    def rebuild(s, j, c, sums, bits):
        """All leaves but one, from the sides that the bits choose."""
        level, hole = [None], 0
        for depth, pair in enumerate(sums):
            t, tw = c * s.f["bits"] + depth, (s.sid, j, s.i, c, depth)
            level = [y for x in level for y in (kids(tw, x) if x else (None, None))]
            side = xor(pair[bits[t]], H("ot", tw, s.got["z", j, s.i][WIDE * t:WIDE * t + WIDE]))
            for x in level[bits[t]::2]:
                side = xor(side, x) if x else side
            level[2 * hole + bits[t]] = side
            hole = 2 * hole + 1 - bits[t]
        return level, hole

    @act("box")
    def hold(s, box):
        s.turn(4)
        s.digit, s.key = {}, {}
        for j, (trees, diffs, moves) in s.read(box).items():
            s.need(depth=len(trees) == len(cols(s.f)) and all(len(x[0]) == s.f["bits"] for x in trees),
                   counts=[len(x) for x in diffs] == [len(s.rows)] * len(cols(s.f)) and [len(x) for x in moves] == [len(s.rows) - 3 if s.f.get("seeded") else 0] * len(cols(s.f)))
            s.digit[j], s.key[j] = [], []
            for c, (sums, folded, digest) in enumerate(trees):
                level, hole = s.rebuild(j, c, sums, s.b[j])
                marks = [H("mark", s.sid, c, x) if x else None for x in level]
                for x in marks:
                    folded = xor(folded, x) if x else folded
                marks[hole] = folded
                s.need(tree_check=H(marks) == digest)
                s.digit[j].append(hole)
                s.key[j].append([(sum((hole - u) * y for u, y in enumerate(x)) + hole * diffs[c][r] - (moves[c] + [0] * len(diffs[c]))[r]) % Q for r, x in enumerate(s.leaf_rows(j, s.i, c, level, len(diffs[c])))])
        return True

    @act("which")
    def open(s, which):
        s.live()
        s.need(toss_late=s.at == (4, 6)[which], order=which not in s.shown)
        s.shown.add(which)
        return (s.secret[which], {j: s.tag(j, s.i, j, "echo", which) for j in s.others})

    def toss(s, which, opened):
        s.need(one_secret_each=len(opened) == s.n, own_secret=lambda: opened[s.i:s.i + 1] and opened[s.i][0] == s.secret[which],
               echo=lambda: all(opened[j][1][s.i] == s.tag(j, j, s.i, "echo", which) for j in s.others),
               commitments=lambda: all(H("com", s.sid, j, which, x[0]) == s.coms[j][which] for j, x in enumerate(opened)))
        return H("toss", s.dg, which, [x[0] for x in opened])

    def opening(s, ws, bent):
        poly = bent(plus(*[times(w, r) for w, r in zip(ws, s.rows)]))
        return poly, s.tagged({h: H([sum(at(w, x) * t for w, t in zip(ws, s.tags[h][c])) % Q for c, x in enumerate(cols(s.f))]) for h in s.others})

    def opened(s, rule, polys, hashes, size, ws):
        hashes = s.read(hashes)
        s.need(own_place=len(polys) == s.n and polys[s.i] == s.mine, counts=all(len(p) == size for p in polys))
        for j in s.others:
            want = H([(s.digit[j][c] * at(polys[j], x) - sum(at(w, x) * k for w, k in zip(ws(j), s.key[j][c]))) % Q for c, x in enumerate(cols(s.f))])
            s.need(**{rule: hashes[j] == want})

    @staticmethod
    def toss_a(f, seed, rows): return res(rows, Q, seed, "beta"), [[x - 2 ** (f["e"] - 1) for x in res(f["tied"], 2 ** f["e"] + 1, seed, "omega", l)] + [0] * (NV - f["tied"]) for l in range(f["lanes"])]

    @act("opened")
    def claim(s, opened):
        s.turn(5)
        beta, s.om = s.toss_a(s.f, s.toss(0, opened), len(s.rows) - 2)
        s.wa = [[b] for b in beta] + [[1], [0]]
        s.mine, hashes = s.opening(s.wa, s.bend.get("row", lambda x: x[:s.f["k"]]))
        lam = weight(s.i, range(s.n))
        return dict(poly=s.mine, hashes=hashes, w=[(lam * sum(a * b for a, b in zip(o, s.held)) + y + p) % Q for o, y, p in zip(s.om, s.ys, s.pad("claim pad", s.f["lanes"], Q, "claim") or [])])

    @act("polys", "hashes", "w")
    def claimed(s, polys, hashes, w):
        s.turn(6)
        s.opened("row_test", polys, hashes, s.f["k"], lambda j: s.wa)
        s.W = [mid(x, Q) for x in w]
        s.need(counts=len(w) == s.f["lanes"], bound=all(abs(x) <= bound(s.f, s.n) for x in s.W))
        s.dg = H(s.dg, polys, w)
        return True

    def toss_b(s, seed):
        f, n = s.f, s.n
        chi, om0, gam = res(f["lanes"], Q, seed, "chi"), res(NV, Q, seed, "zero"), res(n - s.t, Q, seed, "word")
        word = lambda j: weight(j, range(n)) * (j + 1) * at(gam, j + 1) % Q if "degree" not in s.net.drop else 0
        s.net.met.add("degree")
        on = lambda j: rows_of(f, [(weight(j, range(n)) * sum(c * o[x] for c, o in zip(chi, s.om)) + word(j) * om0[x]) % Q for x in range(f["tied"])]) + rows_of(f, chi) + [[0], [1]]
        return chi, on, res(f["lanes"], P, seed, "mac")

    @act("opened")
    def tie(s, opened):
        s.turn(7)
        s.chi, s.wb, cp = s.toss_b(s.toss(1, opened))
        s.mine, hashes = s.opening(s.wb(s.i), s.bend.get("R", lambda x: x))
        mac, key = s.sh["mac"], s.sh["key"][0]
        s.delta = (sum(c * (sum(a * b for a, b in zip(o, mac)) + mac[NV + l] - key * w) for l, (c, o, w) in enumerate(zip(cp, s.om, s.W))) + s.pad("check pad", 1, P, "check")[0]) % P
        s.rnd = s.draw("check", s.dg, s.delta)
        s.com = masked(s.sid, s.i, s.rnd, s.delta)
        return dict(poly=s.mine, hashes=hashes, com=s.com, tags={j: s.tag(j, s.i, j, "check", s.com) for j in s.others})

    @act("polys", "hashes", "coms", "tags")
    def tied(s, polys, hashes, coms, tags):
        s.turn(8)
        s.need(own_place=len(coms) == s.n and coms[s.i] == s.com, echo=lambda: all(tags.get(j) == s.tag(j, j, s.i, "check", coms[j]) for j in s.others))
        s.opened("columns", polys, hashes, 2 * s.f["k"] - 1, s.wb)
        s.need(sum=(sum(at(p, x) for p in polys for x in spots(s.f)) - sum(c * w for c, w in zip(s.chi, s.W))) % Q == 0)
        s.dg, s.dcoms = H(s.dg, polys, coms), coms
        return (s.rnd, {j: s.tag(j, s.i, j, "last", s.rnd) for j in s.others})

    @act("opened")
    def store(s, opened):
        s.turn(9)
        s.need(own_place=len(opened) == s.n and opened[s.i][0] == s.rnd, echo=lambda: all(opened[j][1].get(s.i) == s.tag(j, j, s.i, "last", opened[j][0]) for j in s.others))
        got = [masked(s.sid, j, x[0], s.dcoms[j][1]) for j, x in enumerate(opened)]
        if any(x >= P or x < 0 for _, x in got):
            raise Refused("range")
        s.need(check_opens=all(fp == s.dcoms[j][0] for j, (fp, _) in enumerate(got)), check_zero=sum(x for _, x in got) % P == 0, no_store_at_the_write=not s.host["stores"])
        s.host["stores"].append((H(s.dg), s.sid))
        s.host["kept"] = {} if s.keeps("erasure") else dict(w=s.w, D={h: s.got["D", s.i, h] for h in s.others})
        return True

    @act("nonces")
    def session(s, nonces):
        """The first message of a session on the store: differences for one fresh row of short masks, on the stored leaves. Its sid holds a new nonce of the party."""
        if not s.host["stores"]:
            raise Refused("store")
        coins = s.fresh()
        sid = H("session", H("nonce", coins), nonces)
        s.y = [int(round(x * 2 ** 40)) for x in np.random.default_rng(list(H(coins, sid))).normal(size=s.f["k"])]
        row = through(spots(s.f), s.y)
        return {h: [(at(row, x) - sum(s.leaf_rows(s.i, h, c, s.leaves[h][c], 1, "session", sid)[0])) % Q for c, x in enumerate(cols(s.f))] for h in s.others}
