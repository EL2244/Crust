"""Dealers, hosts and a coordinator for glaze_narrower_inputs.py, with the tests of Table A of proofs/glaze-narrower-key.md.

All values have ML-DSA-87's full size. Pieces and noises are discrete Gaussians, and the key check is one inequality in real numbers.
The engine hands out shares of coins on equal tasks, and proofs of scores are ideal. Rounds 4 and 5 of key generation are an ideal sum.
"""
from fractions import Fraction

from _glaze_made import *

PF, UNIT, THIN, WIDE_ = 2 ** 44 - 17, 2 ** 20, (700, 450), (1000, 663)
FIVE, TEN = (3.703, {1: 11.53, 2: 6.393}), (5.026, {1: 20.09, 2: 15.13, 3: 19.52})
CLASS = {"3/5": (THIN, 3, 5, *FIVE, 0), "3/5c": (THIN, 3, 5, 3.741, {1: 11.65, 2: 6.458}, 100), "3/5w": (WIDE_, 3, 5, *FIVE, 0), "7/10": (THIN, 7, 10, *TEN, 0),
         "17/17": (THIN, 17, 17, 1, {}, 0)}
row = lambda cls, dev, B, level, K, v, bar=996, late=False: dict(cls=cls, T=CLASS[cls][1], dev=dev, B=B, level=level, K=K, v=v, bar=bar, late=late)
SMALL = (95000, 18000)
ROWS = {21: row("3/5", SMALL, 0.0250, 0.3, 4, 1600), 27: row("3/5", SMALL, 0.0250, 0.3, 2, 1600),      # equal but for the block, as 221 and 227
        28: row("3/5", SMALL, 0.0237, 0.3, 2, 1600), 29: row("3/5", (95000, 16500), 0.0270, 0.3, 2, 1600),      # a row on which many rests fail; other deviations
        33: row("3/5w", SMALL, 0.0365, 0.7, 3, 1600),
        23: row("7/10", (100000, 18500), 0.0400, 0.9, 6, 1856), 24: row("7/10", (100000, 18500), 0.0400, 0.9, 2, 1856),
        26: row("17/17", (97500, 20500), 0.0375, 1.5, 4, 1000), 25: row("17/17", (97500, 20500), 0.0375, 1.5, 4, 1000, None),      # with a bar, and with none
        41: row("3/5", SMALL, 0.0245, 0.3, 3, 1600, late=True), 42: row("3/5c", SMALL, 0.0245, 0.3, 3, 1610, late=True)}      # no check ahead
TABLES, BETA = {}, {}


def gauss(net, key, label, var):
    """A vector of discrete Gaussians at two variances."""
    def make():
        u, out = net.alg.rng(key, label).random(N1 + N2), []
        for v, x in zip(var, (u[:N1], u[N1:])):
            if v not in TABLES:
                k = np.arange(-int(13 * sqrt(v)) - 2, int(13 * sqrt(v)) + 3)
                p = np.exp(-k * k / (2 * float(v)))
                TABLES[v] = k, np.cumsum(p / p.sum())[:-1]
            out.append(TABLES[v][0][np.searchsorted(TABLES[v][1], x)])
        return np.concatenate(out)
    return net.alg.kept((key, label, var), make)


class Shape:
    """What a class fixes: holder sets, groups, scale, variances and weights."""

    def __init__(c, cls, widths=None):
        (c.w, c.T, c.N, alpha, noise, c.centre), c.cls = CLASS[cls], cls
        c.w = widths or c.w
        c.m, c.all = c.N - c.T + 1, range(1, c.N + 1)
        c.D, c.holders, c.groups = lcm(*range(1, c.m + 1)), list(combinations(c.all, c.m)), [G for s in noise for G in combinations(c.all, s)]
        cut = lambda v: tuple(Fraction(round(2 ** 16 * v * w * w / 10 ** 6), 2 ** 16) for w in c.w)
        c.piece = tuple(Fraction(w * w, 10 ** 6) for w in c.w) if c.m == 1 else cut(alpha)
        c.noise, c.own = {s: cut(v) for s, v in noise.items()}, c.centre and cut(c.centre / c.m)
        c.beta = BETA.setdefault(cls, squares(c.T, c.N, c.T, alpha, noise))

    def sets(c, given=()): return list(given) or list(combinations(c.all, c.T))


def split(net, c, i, seeds, salt, S, turn=0):
    """ShareAndRest. Cheaters run it on the seeds that they know, with None for the others, and then a draw that reads None is zero."""
    def draw(kind, G, var):
        under = [x for U, x in sorted(seeds.items()) if set(G) <= set(U)]
        return 0 if None in under else gauss(net, H("root", G, under), (kind, salt, G), var)
    piece = {U: draw("piece", U, c.piece) for U in seeds}
    share, acc = sum(c.D // len(set(U) & set(S)) * x for U, x in piece.items()), np.zeros(N1 + N2, np.int64)
    for G in (G for G in c.groups if i in G):
        acc = acc + c.beta[len(G), len(set(G) & set(S)) - 1] * (draw(("noise", turn), G, c.noise[len(G)]) + sum(x for U, x in piece.items() if set(G) <= set(U)))
    return share, share - (c.D * acc + 2 ** 29 >> 30)


def check(net, rest, D, r):
    """kappa, the key check and the test on the length, which is in integers."""
    kappa, ok, _ = net.alg.check(rest, D, r | dict(v=0), (1, 1))
    return kappa, ok, all((x * x).sum() >= n * (w * D) ** 2 * r["v"] // 10 ** 9 // 2 for x, n, w in zip((rest[:N1], rest[N1:]), (N1, N2), CLASS[r["cls"]][0]))


class Yard(Land):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tasks, n.scores, n.shown, n.passed, n.spent = {}, {}, [], set(), []

    def engine(n, run, S, tasks, count):
        """Shares of one coin for each attempt, if all tasks are equal."""
        if len(set(tasks.values())) > 1:
            return None
        E = [[int(x) for x in n.rng.integers(0, PF, len(S))] for _ in range(count)]
        for x in E:
            x[0] = (x[0] - sum(x) + round(n.rng.exponential() * UNIT)) % PF
        return {j: [x[p] for x in E] for p, j in enumerate(S)}


class Machine(Party):
    """bar is what a build would fill in for a row with no bar."""
    must, bar = Signer.must, 990

    def forms(s, rule):
        s.net.met.add(rule)
        return rule not in s.net.drop

    def listed(s, d):
        """The test of a list. It gives the records by number and the class of the first row."""
        s.must(d["rows"] and rising(d["rows"]), all(x in ROWS for x in d["rows"]))
        s.need(record=all(ROWS.get(x) == r for x, r in d["records"].items()))
        rows = {x: d["records"].get(x, ROWS[x]) for x in d["rows"]}
        s.need(bar=all(r["bar"] is not None for r in rows.values()), one_class=len({r["cls"] for r in rows.values()}) == 1,
               own_rows=[r["late"] for r in rows.values()] == [True] if d["version"] == "late" else not any(r["late"] for r in rows.values()))
        rows = {x: r if r["bar"] is not None else r | dict(bar=s.bar) for x, r in rows.items()}
        c = Shape(rows[d["rows"][0]]["cls"])
        s.must(all(rising(S) and len(S) == c.T and 1 <= S[0] and S[-1] <= c.N for S in d["sets"]))
        return rows, c

    def ahead(s, rows, c, rest):
        """The check before a key stands, at each listed row of the size of the set. rest gives the rest for a row."""
        for x, r in list(rows.items())[:None if s.keeps("each row") else 1]:
            _, ok, long = check(s.net, rest(x), c.D, r)
            s.must(ok)
            s.need(length=long)


def digest(g, i, r, S, e): return H("entry", g, i, r, S, e["D"], e["share"], e["rest"], e["kappa"])
def name(n, key): return H("g", n.alg.public(key)["pk"])


class Dealer(Machine):
    @step("rows", "sets", "records?", "widths?")
    def deal(s, rows, sets, records=None, widths=None):
        n, d = s.net, dict(rows=rows, sets=sets, version="deal", records=records or {})
        rec, c = s.listed(d)
        c, one = c if s.keeps("variances") else Shape(c.cls, widths), s.keeps("one draw")
        for _ in range(30):
            seed = H("deal", s.fresh(), list(rec.values()), sets)
            seeds = {U: H(seed, U) for U in c.holders}
            got = {(i, S, x): split(n, c, i, {U: y for U, y in seeds.items() if i in U}, b"", S, 0 if one else x) for S in c.sets(sets) for i in S for x in rec}
            try:
                [s.ahead(rec, c, lambda x: got[i, S, x][1]) for S in c.sets(sets) for i in S]
                break
            except Refused as e:
                why = e
        else:
            raise why
        n.seeds, n.dealt = seeds, [gauss(n, H("root", U, [x]), ("piece", b"", U), c.piece) for U, x in seeds.items()]      # for the judge only
        A, pair, out = H(seed, "A"), {x: s.fresh() for x in combinations(c.all, 2)}, {}
        key = dict(A=A, t=n.alg.image(A, sum(n.dealt)), u0=np.zeros(N1 + N2, np.int64))
        for i in c.all:
            each = {(S, x): dict(D=c.D, share=mid(a, PP), rest=b, kappa=check(n, b, c.D, rec[x])[0]) for (j, S, x), (a, b) in got.items() if j == i}
            each = {k: e | dict(digest=digest(name(n, key), i, rec[k[1]], k[0], e)) for k, e in each.items()}
            out[i] = dict(i=i, key=key, desc=d, entries=each, pair={sum(x) - i: k for x, k in pair.items() if i in x})
        return out


class Holder(Machine):
    """A process of a host with one place. fault is a passing fault in a rest, as a factor. Only the application writes approvals."""

    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.disk, s.fault, s.approvals, s.host, s.beside = i, {}, 1, set(), [s], None      # beside: what another process does during a check
        s.restart()

    def restart(s): s.gen, s.key, s.values, s.runs, s.pools, s.signers, s.seen = None, None, {}, {}, {}, {}, None

    def twin(s):
        """A second process on this host."""
        p = type(s)(s.net, s.i)
        p.disk, p.fault, p.approvals, p.host = s.disk, s.fault, s.approvals, s.host
        s.host.append(p)
        return p

    def end(s, word, value):
        """A mark or a stop."""
        s.disk[word] = value
        for p in s.host:
            p.key = None if word == "stop" else p.key
            if word == "stop" or s.keeps("mark ends"):
                p.values, p.runs, p.pools, p.signers = {}, {}, {}, {}

    def place(s, S, x): return (S, x) if s.keeps("values by row") else S

    def keep(s, S, x, e, ok):
        s.corrupt or s.net.shown.append((s.i, S, x, ok))
        if ok or s.corrupt:
            s.values[s.place(S, x)] = e | dict(row=s.rec[x], number=x)
        return ok or s.corrupt

    @step("i", "key", "desc", "entries", "pair")
    def take(s, i, key, desc, entries, pair):
        """A dealt key, on the private link of the dealer."""
        s.listed(desc)
        s.must(i == s.i, not s.disk)
        s.disk = dict(key=key, desc=desc, entries=entries, pair=pair)
        return s.load()

    @step()
    def load(s):
        s.must(s.disk, "stop" not in s.disk)
        (s.rec, s.c), s.key, s.seen = s.listed(s.disk["desc"]), s.disk["key"], s.disk.get("mark")
        s.values |= s.disk.get("kept", {})
        for (S, x), e in s.disk.get("entries", {}).items():
            s.must(e["digest"] == digest(name(s.net, s.key), s.i, s.rec[x], S, e))
            kappa, ok, long = check(s.net, e["rest"], e["D"], s.rec[x])
            if not s.keep(S, x, e, ok and kappa == e["kappa"] and (long or not s.keeps("length"))):
                s.end("stop", True)
                raise Refused("fault")
        return True

    # Key generation. Boxes travel on ideal private links.
    @step("desc")
    def one(s, desc):
        rec, c = s.listed(desc)
        s.must(desc["version"] in ("2", "late"), c.m > 1)
        mine = {U: s.fresh() for x, U in enumerate(c.holders) if U[x % c.m] == s.i}
        s.gen = dict(desc=desc, rec=rec, c=c, coin=s.fresh(64), seeds=dict(mine), mine=tuple(mine), at=1)
        return dict(cm=H("coin", desc, s.i, s.gen["coin"]), to={j: {U: x for U, x in mine.items() if j in U} for j in c.all if j != s.i})

    def round(s, r, boxes=()):
        g = s.gen
        s.must(g and g["at"] == r - 1)
        g["at"] = r
        for j, box in dict(boxes).items():
            s.must(*(U[g["c"].holders.index(U) % g["c"].m] == j and s.i in U and (U not in g["seeds"] or r == 3) for U in box))      # in round 3 a named test refuses each seed
            g["seeds"].update(box)
        return g, all(U in g["seeds"] for U in g["c"].holders if s.i in U)

    def same(s, i, j):
        """The value of (G4) from i to j, on all seeds that this party holds under both."""
        return H("same", s.gen["cms"], i, j, sorted((U, x) for U, x in s.gen["seeds"].items() if i in U and j in U))

    @step("cms", "boxes")
    def two(s, cms, boxes):
        g, whole = s.round(2, boxes)
        s.need(seeds_first=whole)
        s.must(tuple(cms) == tuple(g["c"].all), cms[s.i] == H("coin", g["desc"], s.i, g["coin"]))
        g["cms"] = cms
        return dict(coin=g["coin"], same={j: s.same(s.i, j) for j in g["c"].all if j != s.i})

    @step("coins", "same", "boxes?")
    def three(s, coins, same, boxes=()):
        s.need(none_later=not any(dict(boxes).values()))
        (g, whole), n = s.round(3, boxes), s.net
        c = g["c"]
        s.must(whole, *(g["cms"][j] == H("coin", g["desc"], j, coins[j]) for j in c.all))
        s.need(same=same == {j: s.same(j, s.i) for j in c.all if j != s.i})      # (G4)
        g["A"], g["salt"] = H("rho", g["cms"], coins), H("salt", g["cms"], coins) if s.forms("salt") else b""
        if g["desc"]["version"] == "2":
            [s.ahead(g["rec"], c, lambda x: split(n, c, s.i, g["seeds"], g["salt"], S)[1]) for S in c.sets(g["desc"]["sets"]) if s.i in S]
        own = sum((gauss(n, H("root", U, [g["seeds"][U]]), ("piece", g["salt"], U), c.piece) for U in g["mine"]), np.zeros(N1 + N2, np.int64))
        return dict(v=own + gauss(n, s.fresh(), "centre", c.own) if c.centre else 0 * own, y=n.alg.image(g["A"], own))

    @step("u0", "y")
    def five(s, u0, y):
        g, n = s.round(4)[0], s.net
        s.must(abs(u0).max() < 2 ** 18, not s.disk)
        pair = {j: H("pair", g["salt"], g["A"], [x for U, x in sorted(g["seeds"].items()) if j in U]) for j in g["c"].all if j != s.i}
        s.disk, s.gen = dict(key=dict(A=g["A"], u0=u0, t=(y - n.alg.image(g["A"], u0)) % n.alg.q), desc=g["desc"], seeds=g["seeds"], salt=g["salt"], pair=pair), None
        return True

    @step("row", "S", "crash?")
    def keys(s, row, S, crash=False):
        d, n = s.disk, s.net
        s.must(s.key, "seeds" in d, row in ROWS, s.i in S and S in s.c.sets(d["desc"]["sets"]))
        s.need(approved=("keys", row, S) in s.approvals, listed_row=row in s.rec)
        late, s.rec = d["desc"]["version"] == "late", {row: ROWS[row]} | s.rec if not s.keeps("listed row") else s.rec
        found = d.get("mark")
        if found:
            s.need(new_load=s.seen == d["mark"], marked_set=S == d["mark"][1])
        share, rest = split(n, s.c, s.i, d["seeds"], d["salt"], S)
        rest = np.rint(s.fault * rest).astype(np.int64) - (0 if s.forms("no centre") else s.c.D * s.key["u0"] + 128 >> 8)
        kappa, ok, long = check(n, rest, s.c.D, s.rec[row])
        ok = bool(ok and long and (s.keeps("one test") or rest[0] >= 0) or not s.keeps("check in keys"))
        s.beside and s.beside()
        s.must(s.key)
        s.need(own_mark=not ok or d.get("mark") in (None, found))
        if s.keep(S, row, dict(D=s.c.D, share=mid(share, PP), rest=rest, kappa=kappa), ok):
            d.pop("mark", None)
            if late and not s.keeps("memory only"):
                d["kept"] = dict(s.values)
            return True
        if not late or "mark" in d and s.keeps("second failure") or d.get("marks", 0) >= 2 and s.keeps("cap on marks"):
            s.end("stop", True)
        elif s.keeps("mark first") or not crash:      # the crash falls right after the refusal has left
            d["marks"] = d.get("marks", 0) + 1
            s.end("mark", (d["marks"], S))
        crash and s.restart()
        raise Refused("fault")

    # Pools and blocks.
    def task(s, S, blocks, x): return H("task", name(s.net, s.key), S, *((blocks, s.rec[x]["K"], x, s.rec[x]) if s.forms("task") else (blocks * s.rec[x]["K"],)))

    @step("row", "S", "blocks", "task")
    def start(s, row, S, blocks, task):
        s.must(s.key, row in s.rec)
        s.need(asked=("start", row, S, blocks) in s.approvals)
        row = row if s.forms("row named") else min(s.rec)
        s.must(s.place(S, row) in s.values)
        s.need(values_at_a_start=s.values[s.place(S, row)]["number"] == row, task_equal=task == s.task(S, blocks, row))
        run = s.fresh()
        s.runs[run] = dict(row=row, S=S, blocks=blocks, e=s.values[s.place(S, row)], seed=s.fresh(), task=task)
        return run

    def ready(s, run, sid, coins):      # from the ideal engine
        if run in s.runs:
            s.pools[sid] = s.runs.pop(run) | dict(sid=sid, E=coins, taken=False)

    @step("row", "sid")
    def hold(s, row, sid):
        """The signer for this row takes a ready pool."""
        x = s.pools.get(sid)
        s.must(x, row in s.rec, s.signers.get(row, {}).get("sid") != sid)
        s.need(pool_row=x["row"] == row, taken_once=not x["taken"])
        x["taken"], s.signers[row] = True, x | dict(r=s.rec[x["row"] if s.forms("row from the pool") else row], state={})
        return True

    def block(s, row, sid, b, now, then):
        """The message goes to the signer for its row. With the rule dropped, the signer that holds the pool takes it and reads the row of the message, while the tested values stay those of the pool."""
        x = s.signers.get(row)
        if not (x and x["sid"] == sid):
            x = next((y for y in s.signers.values() if y["sid"] == sid), None)
            s.must(x, row in s.rec)
            s.need(row_from_the_pool=False)
        if not s.forms("row from the pool"):
            x["r"] = s.rec[row]
        s.must(x and x["sid"] == sid and 0 <= b < x["blocks"] and x["state"].get(b, {}).get("at") == now)
        x["state"].setdefault(b, {})["at"] = then
        return x, x["state"][b]

    @step("row", "sid", "b", "size?")
    def commit(s, row, sid, b, size=None):
        (x, z), a = s.block(row, sid, b, None, "made"), s.net.alg
        z["K"] = x["r"]["K"] if s.keeps("block size") or size is None else size
        s.must((b + 1) * z["K"] <= len(x["E"]))
        z["pad"], z["draws"] = s.fresh(), []
        for k in range(z["K"]):      # the direction is fixed in the pool, and the radius and the nonce are new
            g, r = a.rng(x["seed"], b * z["K"] + k).standard_normal(257), a.rng(s.fresh())
            a.coins = lambda *_: (g / np.linalg.norm(g) * np.linalg.norm(r.standard_normal(257)), r.standard_normal((15, 256)) * np.sqrt(a.var(x["e"]["row"])), 16 * r.standard_normal((15, 256)))
            z["draws"].append(a.nonce(0, 0, x["e"], s.key["A"]))
        return H("pad", z["pad"]), [(w + a.pad(z["pad"], k)) % 2048 for k, (_, _, w) in enumerate(z["draws"])]

    @step("row", "sid", "b", "msg", "cms", "sums")
    def reveal(s, row, sid, b, msg, cms, sums):
        x, z = s.block(row, sid, b, "made", "bound")
        s.must((x["S"], msg) in s.approvals, tuple(cms) == x["S"], cms[s.i] == H("pad", z["pad"]), len(sums) == z["K"])
        z.update(cms=cms, sums=sums, mu=s.net.alg.ml.message_hash(s.net.alg.public(s.key)["pk"], b"", msg))
        z["content"] = H(sid, b, z["mu"], cms, sums)
        return z["pad"]

    @step("row", "sid", "b", "seeds")
    def score(s, row, sid, b, seeds):
        (x, z), n = s.block(row, sid, b, "bound", "scored"), s.net
        s.must(tuple(seeds) == x["S"], *(H("pad", y) == z["cms"][j] for j, y in seeds.items()))
        z["c"], out = [n.alg.steer(n.alg.public(s.key), z["mu"], (w - sum(n.alg.pad(y, k) for y in seeds.values())) % 2048, x["r"]) for k, w in enumerate(z["sums"])], []
        kappa = np.frombuffer(x["e"]["kappa"])
        s.must(*(np.linalg.norm(n.alg.ifft(kappa * n.alg.fft(c[3]))) <= x["r"]["B"] for c in z["c"] if c))      # section J7: nothing is sent if some |kappa c| passes B
        for k, c in enumerate(z["c"]):
            theta = c and round(n.alg.score(z["draws"][k][0], c[3], x["e"] | dict(row=x["r"])) * UNIT)
            out.append(c and (x["E"][b * z["K"] + k] + theta) % PF)
            n.scores[z["content"], k, s.i] = out[-1], H(row, x["r"])
            c is None or s.corrupt or n.spent.append((s.i, sid, b * z["K"] + k, theta))
        return out

    @step("row", "sid", "b", "k", "scores")
    def answer(s, row, sid, b, k, scores):
        (x, z), n = s.block(row, sid, b, "scored", "spent"), s.net
        s.must(0 <= k < z["K"] and z["c"][k], tuple(scores) == x["S"], window(x["r"], scores))
        s.must(*(n.scores.get((z["content"], k, j)) == (o, H(row, x["r"])) for j, o in scores.items()))      # the proofs, whose statements hash the record
        e = x["e"]
        s.corrupt or n.released.append((s.i, row, x["r"], e | dict(marked="mark" in s.disk)))
        return (z["draws"][k][1][:N1] + n.alg.ml.times(z["c"][k][3], e["share"][:N1] % PP * pow(e["D"], -1, PP) % PP) + masks(n, s.i, s.disk["pair"], x["S"], z["content"], k, scores)) % PP


def window(r, scores): return None not in scores.values() and r["level"] <= mid(sum(scores.values()), PF) / UNIT < r["level"] + 3.5


class Group:
    """The places of one class, and their coordinator. It sees each public message. It reads public values (key, records, tasks) from any party, and secrets of corrupt parties only."""

    def __init__(K, net, cls, C=(), build=Holder):
        K.net, K.c, K.C = net, Shape(cls), sorted(C)
        K.p, K.good = {j: build(net, j, j in C) for j in K.c.all}, [j for j in K.c.all if j not in C]

    def ask(K, who, call, each=lambda j: {}):
        out = {j: getattr(K.p[j], call)(**each(j)) for j in who}
        if any(x is None for x in out.values()):
            raise Stop(call)
        return out

    def deal(K, rows, sets=(), dealer=Dealer, **more):
        out = dealer(K.net, "dealer").deal(rows=rows, sets=tuple(sets), **more)
        if out is None:
            raise Stop("deal")
        K.key, K.handed = out[1]["key"], True
        K.ask(K.p, "take", out.get)
        return K

    def make(K, rows, version, records=(), grind=None, late=False, add=0, tries=30):
        """Runs until a key stands. grind picks the seeds of cheaters after all other seeds. With late it picks after all coins, among "all" seeds that cheaters deal or those with "one" honest holder, and these reach honest parties in round 3, with "again" in place of seeds sent in time."""
        desc = dict(rows=rows, sets=(), version=version, records=dict(records))
        for _ in range(tries):
            out = K.ask(K.p, "one", lambda j: dict(desc=desc))
            cms, held = {j: x["cm"] for j, x in out.items()}, lambda l, j, U: l in K.C and j in K.good and (late == "all" or bool(late) and set(U) & set(K.good) == {j})
            boxes = lambda j, after: {l: {U: x for U, x in out[l]["to"][j].items() if held(l, j, U) == after or late == "again" and not after} for l in K.p if l != j}
            grind and not late and grind(K, out, b"")
            sent = K.ask(K.p, "two", lambda j: dict(cms=cms, boxes=boxes(j, False)))
            coins = {j: x["coin"] for j, x in sent.items()}
            grind and late and grind(K, out, H("salt", cms, coins), late != "all")
            same = lambda j: {l: K.p[l].same(l, j) if l in K.C else sent[l]["same"][j] for l in K.p if l != j}
            try:
                ops = K.ask(K.p, "three", lambda j: dict(coins=coins, same=same(j), boxes=boxes(j, True)))
            except Stop:
                continue
            K.ask(K.p, "five", lambda j: dict(u0=sum(x["v"] for x in ops.values()) + add, y=sum(x["y"] for x in ops.values()) % K.net.alg.q))
            K.ask(K.p, "load")
            K.key = K.p[1].key
            return K
        raise Stop("make")

    def near(K, *good): return tuple(sorted(set(good) | set(K.C[:K.c.T - len(good)])))

    def keys(K, p, row, S, **more):
        """The application approves the pair, and the call follows."""
        p.approvals.add(("keys", row, S))
        return p.keys(row=row, S=S, **more)

    def walk(K, row): return [K.keys(K.p[j], row, S) for j in K.good for S in K.c.sets() if j in S]

    def pool(K, row, S, blocks, rows=(), keys=True, ask=True, told=False, between=None, taker=None):
        """rows names another row and count of blocks for some members, told gives all the task of the first, and taker is the row of the signers that take the pool."""
        each = lambda j: dict(rows).get(j, (row, blocks))
        if "seeds" in K.p[1].disk and not all([K.keys(K.p[j], each(j)[0], S) for j in S if keys or j in K.C]):
            raise Stop("keys")
        ask and [K.p[j].approvals.add(("start", each(j)[0], S, each(j)[1])) for j in S]
        task = {j: K.p[j].task(S, *((blocks, row) if told else each(j)[::-1])) for j in S}
        runs = K.ask(S, "start", lambda j: dict(row=each(j)[0], S=S, blocks=each(j)[1], task=task[j]))
        coins, sid = K.net.engine(runs, S, task, blocks * K.p[S[0]].rec[row]["K"]), H("sid", runs)
        if coins is None:
            raise Stop("engine")
        between and between()
        [K.p[j].ready(runs[j], sid, coins[j]) for j in S]
        K.ask(S, "hold", lambda j: dict(row=taker or each(j)[0], sid=sid))
        return sid

    def block(K, row, S, sid, b, msg, rows=(), **more):
        """One block. It gives the scores, and the signature if an attempt lies in the window."""
        a, head = K.net.alg, lambda j: dict(row=dict(rows).get(j, row), sid=sid, b=b)
        [K.p[j].approvals.add((S, msg)) for j in S]
        out = K.ask(S, "commit", lambda j: head(j) | more)
        cms, size = {j: x[0] for j, x in out.items()}, {j: len(x[1]) for j, x in out.items()}
        sums = [sum(x[1][k] for x in out.values() if k < len(x[1])) % 2048 for k in range(max(size.values()))]
        seeds = K.ask(S, "reveal", lambda j: head(j) | dict(msg=msg, cms=cms, sums=sums[:size[j]]))
        scores, r, pub = K.ask(S, "score", lambda j: head(j) | dict(seeds=seeds)), K.p[S[0]].rec[row], a.public(K.key)
        for k in range(min(size.values())):
            if window(r, {j: scores[j][k] for j in S}):
                z = K.ask(S, "answer", lambda j: head(j) | dict(k=k, scores={l: scores[l][k] for l in S}))
                c = a.steer(pub, a.ml.message_hash(pub["pk"], b"", msg), (sums[k] - sum(a.pad(y, k) for y in seeds.values())) % 2048, r)
                return scores, a.st.combine(a.ps, a.matrix(K.key["A"]), pub["t1"], c[1], c[2], c[3], mid(c[0] + sum(z.values()) - a.ml.times(c[3], K.key["u0"][:N1]), PP))
        return scores, None

    def signs(K, row, S, msg=b"m", blocks=24, named=None, **more):
        """True if a stock verifier accepts a signature on this message, and refuses it on another. named is another row in the messages of blocks."""
        a, sid = K.net.alg, K.pool(row, S, blocks, **more)
        for b in range(blocks):
            sig = K.block(named or more.get("taker", row), S, sid, b, msg)[1]
            if sig:
                return [a.ml.stock_verify(a.ps, a.public(K.key)["pk"], b"", m, sig) for m in (msg, msg + b"x")] == [True, False]
        return False

    def again(K):
        [p.restart() for p in K.p.values()]
        K.ask(K.p, "load")
        return K
