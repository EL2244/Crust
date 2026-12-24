"""The parties of proofs/pingo-two-rounds.md, with the tests of Tables A to C. Tests named base are tests of form, of state and order, of a base file or with no play, and no row names them. Some read what a named rule sets, so a repeat of step 3, 5, 6, 7, 8 or 9, a second showing and a request on a pool from before a restart are refused under the name base."""
from _inputs_kit import Net, Party, Refused, step
from _two_round_values import *


def base(ok):
    if not ok:
        raise Refused("base")


def below(x, n, p): return len(x) == n and all(0 <= a < p for a in x)
def others(S, U): return tuple(j for j in S if j not in U)
def blocks(g): return FOUR if g["kind"] == "four" else [others(range(1, g["N"] + 1), (i,)) for i in range(1, g["N"] + 1)] if g["kind"] == "helped" else list(combinations(range(1, g["N"] + 1), g["act"] - 1))
def workers(g, S): return [A for A in combinations(S, g["act"]) if g["kind"] != "four" or not any(set(A) <= set(V) for V in FOUR)]
def root(seeds, G): return Hs("root", G, [x for U, x in sorted(seeds.items()) if not set(U) & set(G)])


def whole(g, piece, A, i):
    """The share of i in A times the common denominator, and this denominator."""
    den = lcm(*range(1, g["act"] + 1))
    return sum(x * (den // len(set(A) - set(V))) for V, x in piece.items() if i not in V), den


@lru_cache(None)
def dealt(*items):
    """The ideal key generation: seeds, pieces and record of a key whose rests pass the key check."""
    g = dict(items)
    R, every = ring(g), range(1, g["N"] + 1)
    for n in range(60):
        sets = [others(every, G) for r in (1, 2) for G in combinations(every, r)] if g["kind"] == "helped" else combinations(every, g["act"] - 1)
        seeds = {U: Hs("dealt", items, n, U, size=32) for U in sets}
        piece = {V: draw(2 * R.eta + 1, R.n1 + R.n2, "piece", V, root(seeds, others(every, V))) - R.eta for V in blocks(g)}
        if all(R.shape(*whole(g, piece, A, i)) for A in workers(g, every) for i in A):
            return seeds, piece, R.record(Hs("rho", items, n, size=32), sum(piece.values()))


class Bits:
    """The functionality for the bits of the test. It reads the list of the honest signer that starts it first."""

    def __init__(s, net): s.net, s.runs = net, {}

    def start(s, x, o):
        r = s.runs.setdefault(o["rid"], dict(o=None, on={}))
        r["o"], r["on"][x.i] = r["o"] or (None if x.corrupt else dict(o)), o["Sp"]

    def result(s, rid, i):
        r, n = s.runs[rid], s.net
        o, R, f = r["o"], n.R, n.g["f"]
        if o and "b" not in r and set(o["S"]) - n.C <= set(r["on"]) and all(x == o["Sp"] for j, x in r["on"].items() if j not in n.C):
            r.update(b={}, R={}, E={}, poly={})
            for a in o["all"]:
                idx = o["idx"][a]
                part = [[n.K[g].number(n.K[g].sums(dict(o, keys=n.K[g].store["runs"].get(o["run"], o["keys"])), a, g, t, idx[g][t])) for g in o["Sp"][a[0]]] for t in (0, 1)]
                E = int(n.rng.geometric(1 - 2**(-1 / 256))) - 1
                r["E"][a] = E if E < 256 * n.g["nE"] else None
                r["b"][a], r["R"][a] = R.hidden(*part, r["E"][a]), R.w * sum(part[0]) + sum(part[1])
                r["poly"][a] = [[b, *draw(P, f, "bits", n.rng.bytes(16))] for b in r["b"][a]]
        return "b" in r and (Hs("dig", rid), {a: [value(P, c, o["S"].index(i) + 1) for c in x] for a, x in r["poly"].items()})


class Signer(Party):
    def __init__(s, net, i, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.store, s.pools, s.approved, s.lie, s.alt = i, None, {}, [], {}, False

    def holds(s, rule):
        """A rule on how a value is formed. Corrupt parties form it as the honest ones do."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def say(s, what, x, *a): return s.lie.get(what, lambda x, *a: x)(x, *a)
    def rng(s, *label): return np.random.default_rng(list(Hs("draw", s.sigma({}, (s.i,)), label, s.fresh(), size=16)))

    @step("desc")
    def describe(s, desc):
        base(desc["version"] == "two rounds")
        s.need(row=desc["row"] in ROWS.values(), longest_list=1 <= desc["most"] <= 64)
        return True

    def restart(s):
        for o in s.pools.values():  # with the rule dropped, the state is formed again and the marks are lost
            o["lists"] = {}
            for t in o.get("blocks", {}).values():
                t["free"] = set(t.get("open", ()))
        s.pools = {} if s.keeps("memory only") else s.pools
        return True

    # Values from seeds
    def sigma(s, o, G):
        t = s.store
        if t["desc"]["row"]["kind"] == "helped" and len(G) > 2:
            return o["keys"][G]
        return t["kept"].get(G) or t["kept"].setdefault(G, Hs("sigma", t["kid"], G, root(t["seeds"], G), size=32))

    def x(s, o, j=None): return o["S"].index(j or s.i) + 1
    def parts(s, o, make, known=0): return {U: make(s.sigma(o, others(o["S"], U)), U) for U in combinations(o["S"], o["f"]) if s.i not in U and known not in U}
    def spots(s, o, U): return tuple(s.x(o, u) for u in U)
    def point(s, o, parts, p=P, at=0): return sum(weight(s.spots(o, U), at, s.x(o), p) * (x % p) for U, x in parts.items()) % p
    def pair2(s, o, parts, p): return tuple(sum(weight2(s.spots(o, U), 0, s.x(o), p)[e] * (x % p).astype(np.int64) for U, x in parts.items()) % p for e in (0, 1))
    def lag(s, o, p=P): return weight(s.spots(o, others(o["S"], (s.i,))), s.x(o), 0, p)
    def pad(s, o, among, p, n, *label): return sum((1 if s.i < l else -1) * draw(p, n, label[0], s.sigma(o, tuple(sorted((s.i, l)))), *label[1:]) for l in among if l != s.i)
    def field(s, o, n, *label, known=0): return s.parts(o, lambda k, U: draw(P, n, label[0], k, U, *label[1:]), known)
    def bits(s, o, a, g, t, n): return s.parts(o, lambda k, U: np.frombuffer(fast(s.net.R.wid[t], "bit", k, U, o["pid"], a, g, t, n), np.uint8).astype(np.int64) & 1, g)
    def sums(s, o, a, g, t, n): return sum(s.bits(o, a, g, t, n).values())
    def number(s, sums): return sum(int(x) % 2 << l for l, x in enumerate(sums))
    def both(s, o, a, g): return (lambda x, y: {U: np.concatenate([x[U], y[U]]) for U in x})(*(s.bits(o, a, g, t, o["idx"][a][g][t]) for t in (0, 1)))
    def lanes(s, o, g): return [s.parts(o, lambda k, U: draw(p, n, "lane", k, U, o["pid"], g, p), g) for p, n in zip(s.net.R.pr, s.net.R.lanes)]
    def wide(s, o, *label): return s.parts(o, lambda k, U: draw(PP, s.net.R.n1, label[0], k, U, *label[1:]))
    def nonce_mask(s, o, a): return "nonce", o["pd"], a[0], a[1] if s.holds("attempt in nonce") else 0

    def mask(s, o, kind, i, name):
        label = dict(set=("shape", o["pid"], name if s.holds("set in shape") else 0), early=("early", o["pid"], name if s.holds("attempt in early") else name[0]),
                     late=("late", o.get("tr"), name if s.holds("attempt in late") else 0), half=("half", o.get("tr"), name))[kind]
        return s.parts(o, lambda k, U: pieces(s.net.R.sizes[kind], label[0], k, U, i, *label[1:]), i)

    def masked(s, o, kind, name, x):
        v = x - s.net.R.mid[kind] + sum(s.mask(o, kind, s.i, name).values())
        base(s.corrupt or s.net.R.fits(kind, v))
        return v

    def roles(s, o):
        g, S, T, up = o["d"]["row"], o["S"], len(o["S"]), o["pid"][0 if s.holds("first byte") or not s.alt else 1]
        turn = lambda b, n: tuple(S[(b + up + t) % T] for t in range(n))
        o["turn"] = [workers(g, S)[(b + up) % 6] if g["kind"] == "four" else turn(b, g["act"]) if g["act"] < T else S for b in range(len(o["sizes"]))]
        o["A"] = [tuple(sorted(A)) for A in o["turn"]]
        o["Sp"] = [A if len(A) == o["f"] + 1 else tuple(sorted(turn(b, o["f"] + 1))) for b, A in enumerate(o["A"])]
        o["all"] = [(b, k) for b, n in enumerate(o["sizes"]) for k in range(n)]

    def assigned(s, o, b, parts):
        order = o["A"][b] if s.holds("lowest place") or not s.alt else o["turn"][b]
        return sum(x for U, x in parts.items() if others(order, U)[0] == s.i)

    def take(s, state, n, then):
        """The state of a pool or block, for step n. A refusal leaves it used up."""
        base(state is not None)
        now, state["at"], state["ready"] = state["at"], None, False
        again = n in state["past"] and not s.keeps("step %s once" % n) if n in (3, 5, 6, 7, 8, 9) else False
        base(now == n or again)
        state["past"].add(n)
        state["next"] = then
        return state

    def done(s, state, out=True):
        state["at"] = state["next"]
        return out

    # Table B
    @step("kid", "S", "sizes", "run?", "keys?", "row?")
    def begin(s, kid, S, sizes, run=None, keys=None, row=None):
        d = s.store["desc"]
        d = d if row is None or s.holds("row from the store") else dict(d, row=row)
        g = d["row"]
        base(kid == s.store["kid"] and list(S) == sorted(set(S)) and s.i in S and set(S) <= set(range(1, g["N"] + 1)) and 1 <= sum(sizes) <= 64 and (run is None) == (g["kind"] != "helped"))
        base(d["version"] == "two rounds" and min(sizes) >= 1)
        s.need(count_of_signers=len(S) == g["T"], kept_run=run is None or run in s.store["runs"])
        h = s.fresh()
        s.pools[h] = dict(at=1, past=set(), d=d, S=S, f=g["f"], sizes=sizes, run=run, keys=s.store["runs"].get(run, keys), blocks={}, lists={}, seen=set())
        return h

    @step("h", "names")
    def listed(s, h, names):
        o = s.take(s.pools.get(h), 1, 2)
        base(len(names) == len(o["S"]))
        s.need(own_bytes=names[s.x(o) - 1] == h)
        o["pid"] = Hs("pool", s.store["kid"], o["S"], o["sizes"], names, o["run"])
        s.roles(o)
        R = s.net.R
        first = lambda a, t: next(n for n in range(256) if s.number(s.sums(o, a, s.i, t, n)) < (R.G, R.w)[t])
        o["own"] = {a: s.say("index", (first(a, 0), first(a, 1)), o, a) for a in o["all"] if s.i in o["Sp"][a[0]]}
        return s.done(o, o["own"])

    @step("h", "idx")
    def indices(s, h, idx):
        o = s.take(s.pools.get(h), 2, 3)
        base(sorted(idx) == o["all"] and all(tuple(sorted(idx[a])) == o["Sp"][a[0]] and all(below(x, 2, 256) for x in idx[a].values()) for a in idx))
        s.need(own_indices=all(idx[a][s.i] == x for a, x in o["own"].items()))
        o.update(idx=idx, rid=Hs("bits", o["pid"], idx if s.holds("list in the name") else 0))
        s.net.bits.start(s, o)
        return s.done(o)

    @step("h", "told?")
    def early(s, h, told=None):
        o, R = s.take(s.pools.get(h), 3, 4), s.net.R
        got = s.net.bits.result(o["rid"], s.i)
        got = got if told is None or s.keeps("own pass") else told
        base(got)
        o["dig"], o["b"] = got
        o["aux"] = {A: s.say("aux", R.shape(*whole(o["d"]["row"], s.store["piece"], A, s.i)), A) for A in o["A"] if s.i in A}
        base(all(o["aux"].values()))
        rng = s.rng(o["pid"], 3)
        o["hat"] = {a: s.say("direction", R.direction(rng), a) for a in o["all"] if s.i in o["A"][a[0]]}
        o["x"] = {a: R.join("early", a=np.rint(8192 * d), rank=u) for a, (d, u) in o["hat"].items()}
        o["sent"] = dict(sets={A: s.masked(o, "set", A, p["entries"]) for A, p in o["aux"].items()}, tries={a: s.masked(o, "early", a, s.say("early", x, a)) for a, x in o["x"].items()})
        A = o["A"][0]
        part = (o["aux"][A]["share"] - s.assigned(o, 0, s.wide(o, "keymask", o["pid"])) + s.holds("pad on the masked key") * s.pad(o, A, PP, R.n1, "keypad", o["pid"])) % PP if s.i in A else None
        return s.done(o, dict(entries=o["sent"], part=part))

    @step("h", "early", "idx?")
    def toss(s, h, early, idx=None):
        o, R = s.take(s.pools.get(h), 4, 5), s.net.R
        o["idx"] = o["idx"] if idx is None or s.holds("kept indices") else idx
        base(sorted(early) == list(o["S"]) and all(sorted(m["sets"]) == sorted({A for A in o["A"] if i in A}) and sorted(m["tries"]) == [a for a in o["all"] if i in o["A"][a[0]]] for i, m in early.items()))
        s.need(lengths_of_early_entries=all(R.fits("set", v) for m in early.values() for v in m["sets"].values()) and all(R.fits("early", v) for m in early.values() for v in m["tries"].values()),
               own_early_entries=same(early[s.i], o["sent"]))
        o.update(early=early, lst=Hs("list", o["pid"], o["idx"] if s.holds("indices in the toss") else 0, early if s.holds("entries in the toss") else 0))
        o["tau"] = int(s.point(o, s.field(o, 1, "toss", o["lst"]))[0])
        return s.done(o, o["tau"])

    def turned(s, o, line):
        o["tr"] = Hs("turn", o["lst"], o["dig"], line)
        o["tw"] = {(a, i): s.net.R.twist(o["tr"], a, i) for a in o["all"] for i in o["A"][a[0]]}
        o["live"] = [a for a in o["all"] if not (s.holds("void rotations") and any(o["tw"][a, i]["void"] for i in o["A"][a[0]]))]

    def laid(s, o, i, m, val, sums, fm):
        """The first call and the claim of prover i. val gives values or points of entries."""
        R, mine = s.net.R, [a for a in o["live"] if i in o["A"][a[0]]]
        h0 = Hs("fold", "first", o["pid"], i, o["tr"], o["early"][i], (m["tries"], m["halves"]) if s.holds("late entries in the first call") else 0, m["y"] if s.holds("gate value in the first call") else 0)
        coin = lambda kind, name, n: draw(P, n, "weight", h0, kind, name if s.holds("a weight for each attempt") else 0)
        spk = lambda a: i in o["Sp"][a[0]]
        return h0, R.claim({A: val("set", A) for A in sorted(o["early"][i]["sets"])}, {a: (o["A"][a[0]], val("early", a), val("late", a), val("half", a) if spk(a) else None, sums(a) if spk(a) else None, o["tw"][a, i]) for a in mine},
                           coin, fm[-6:], m["y"] + fm[-7])

    def levels(s, o, i): return s.net.R.count(len(o["early"][i]["sets"]), [i in o["Sp"][a[0]] for a in o["live"] if i in o["A"][a[0]]])

    @step("h", "line")
    def late(s, h, line):
        o, R = s.take(s.pools.get(h), 5, 6), s.net.R
        base(below(line, len(line), P))
        s.need(degree_of_the_toss=len(line) == o["f"] + 1, own_point_of_the_toss=value(P, line, s.x(o)) == o["tau"])
        s.turned(o, line)
        o["mine"] = None
        if o["aux"]:
            rng, mine = s.rng(o["tr"], 5), [a for a in o["live"] if s.i in o["A"][a[0]]]
            made = {a: R.late(rng, o["aux"][o["A"][a[0]]], *o["hat"][a], o["tw"][a, s.i], lambda what, v: s.say(what, v, a, o)) for a in mine}
            o["u"], sums = {a: x[1] for a, x in made.items()}, {a: obj(sum(s.both(o, a, s.i).values())) for a in mine if s.i in o["Sp"][a[0]]}
            x = dict(set={A: p["entries"] for A, p in o["aux"].items()}, early={a: s.say("early", x, a) for a, x in o["x"].items()}, late={a: x[0] for a, x in made.items()}, half={a: s.say("half", v // 2, a) for a, v in sums.items()})
            fm = sum(s.field(o, 6 * s.levels(o, s.i) + 7, "late", o["tr"], s.i, "field", known=s.i).values()) % P
            m = dict(tries={a: s.masked(o, "late", a, x["late"][a]) for a in mine}, halves={a: s.masked(o, "half", a, v) for a, v in x["half"].items()}, y=int(gate(fm[-6:].reshape(6, 1)) - fm[-7]) % P)
            lay = lambda: s.laid(o, s.i, m, lambda kind, name: x[kind][name], sums.get, fm)
            s.say("mend", None, m, x, lay, lambda kind, a: s.masked(o, kind, a, x[kind][a]))
            h0, claim = lay()
            ends, _, _, sent = fold(*claim, h0, fm)
            o["mine"] = s.say("proof", dict(m, fold=sent, ends=ends), o)
        return s.done(o, dict(proof=o["mine"]))

    def entry(s, o, kind, i, name): return (o["early"][i]["sets" if kind == "set" else "tries"] if kind in ("set", "early") else o["late"][i]["tries" if kind == "late" else "halves"])[name] + s.net.R.mid[kind]

    def delta(s, o, i):
        m, fm = o["late"][i], s.point(o, s.field(o, 6 * s.levels(o, i) + 7, "late", o["tr"], i, "field", known=i))
        h0, claim = s.laid(o, i, m, lambda kind, name: (s.entry(o, kind, i, name) - s.point(o, s.mask(o, kind, i, name))) % P, lambda a: s.point(o, {U: obj(x) for U, x in s.both(o, a, i).items()}), fm)
        X, Z, h, _ = fold(*claim, h0, fm, m["fold"])
        return (sum(c * (a - b) for c, a, b in zip(draw(P, 6, "fold", "last", h, tuple(m["ends"])), X, m["ends"])) + gate(obj(m["ends"]).reshape(6, 1)) - Z) % P

    def toward(s, o, v): return int(s.lag(o) * s.point(o, s.field(o, 1, "blind", o["pd"], v))[0] * o["delta"] + s.pad(o, o["S"], P, 1, "verdict", o["pd"], v if s.holds("target in the pad") else 0)[0]) % P

    @step("h", "late")
    def verdict(s, h, late):
        o, R = s.take(s.pools.get(h), 6, 7), s.net.R
        who = sorted({i for A in o["A"] for i in A})
        base(sorted(late) == who and all(sorted(m["tries"]) == [a for a in o["live"] if i in o["A"][a[0]]] and sorted(m["halves"]) == [a for a in o["live"] if i in o["Sp"][a[0]]] for i, m in late.items()))
        s.need(a_folding_from_each=all(m["fold"] is not None for m in late.values()), own_late_messages=s.i not in who or same(late[s.i], o["mine"]),
               lengths_of_late_entries=all(R.fits("late", v) for m in late.values() for v in m["tries"].values()), lengths_of_halves=all(R.fits("half", v) for m in late.values() for v in m["halves"].values()))
        given = [i for i in who if late[i]["fold"] is not None]
        base(all(below(late[i]["fold"], 6 * s.levels(o, i), P) and below(late[i]["ends"], 6, P) and below([late[i]["y"]], 1, P) for i in given))
        read = ("tries", "halves") * s.holds("entries in the view") + ("y", "fold", "ends") * s.holds("foldings in the view")
        o.update(late=late, pd=Hs("view", o["tr"], {i: {x: m[x] for x in read} for i, m in late.items()}))
        o["delta"] = sum((int(draw(P, 1, "view", o["pd"], i)[0]) if s.holds("weights of the view") else 1) * s.delta(o, i) for i in given) % P
        return s.done(o, {v: s.toward(o, v) for v in o["S"] if v != s.i or not s.keeps("no term toward itself")})

    def small(s, o, kind, i, name, part):
        """The points of some entries modulo each small prime."""
        v, M = s.entry(o, kind, i, name)[part], s.net.R.M
        v, r = ((v if s.holds("one integer for all rings") else v % P) % M).astype(np.int64), {U: (x[part] % M).astype(np.int64) for U, x in s.mask(o, kind, i, name).items()}
        return np.array([(np.array([v, 0 * v]) - s.pair2(o, r, p)) % p for p in s.net.R.pr])

    def kept(s, o, a):
        R, A = s.net.R, o["A"][a[0]]
        u, G = sum(s.small(o, "late", i, a, R.at["late"]["u"]) for i in A), sum(s.small(o, "set", i, A, R.at["set"]["G"]) for i in A)
        beta = sum((lambda x: np.array([s.pair2(o, x, p) for p in R.pr]))(s.both(o, a, g)) - 2 * s.small(o, "half", g, a, slice(None)) for g in o["Sp"][a[0]])
        return [(u[n], G[n], beta[n] @ (R.power % p).astype(np.int64) % p) for n, p in enumerate(R.pr)]

    @step("h", "reply")
    def ready(s, h, reply):
        o, R = s.take(s.pools.get(h), 7, 7), s.net.R
        base(below([reply], 1, P))
        s.need(verdict=(reply + s.toward(o, s.i)) % P == 0)
        o["pts"] = {a: s.kept(o, a) for a in o["live"]}
        o["blocks"] = o["blocks"] or {b: dict(at=8, past=set()) for b, A in enumerate(o["A"]) if s.i in A}
        rng, out = s.rng(o["pd"], 7), dict(tables={}, rows={}, keys={})
        labels, seed = (lambda: [rng.integers(0, p, n) for p, n in zip(R.pr, R.lanes)]), lambda: int(draw(P, 1, "seed", rng.bytes(32))[0])
        fixed, o["zero"], o["s0"] = (labels(), seed()), {}, {}
        o["second"] = {g: s.field(o, 1, "lane", o["pid"], g, "second", known=g) for g in {g for x in o["Sp"] for g in x}}
        o["lane"] = {g: [s.pair2(o, x, p) for x, p in zip(s.lanes(o, g), R.pr)] for g in o["second"]}
        term = {g: s.lag(o) * s.point(o, x)[0] for g, x in o["second"].items()}
        for a in o["live"]:
            Sp, keys = o["Sp"][a[0]], None
            if s.i in Sp:
                o["zero"][a], o["s0"][a] = labels() if s.keeps("new zero labels") else fixed[0], seed() if s.keeps("new reject seeds") else fixed[1]
                table, keys = R.garble((o["pid"], a, s.i), s.delta_lanes(o), o["zero"][a])
                out["keys"].update({} if s.keeps("keys in covers only") else {a: keys})
                out["tables"][a] = table, Hs("check", o["pid"], a, s.i, o["s0"][a], size=32)
            pad = s.holds("pads on rows") * s.pad(o, o["S"], P, R.G * len(Sp), "row", o["pd"], a)
            out["rows"][a] = (obj([term[g] * o["b"][a][d] + (o["s0"][a] if g == s.i else 0) + (s.over(o, a, s.i, d, g, keys[d]) if keys else 0) for d in range(R.G) for g in Sp]) + pad) % P
        o["ready"] = True
        return out

    def delta_lanes(s, o): return [sum(x.values()) % p for x, p in zip(s.lanes(o, s.i), s.net.R.pr)]
    def over(s, o, a, j, d, g, key): return s.holds("covers on rows") * int(draw(P, 1, "cover", o["pid"], a, j, d, g if s.holds("target in the cover") else 0, key)[0])
    def accept(s, o, a): return int(o["s0"][a] + sum(o["second"][s.i].values())[0]) % P
    def inside(s, o, b): return [a for a in o["live"] if a[0] == b]
    def seal(s, o, b, i, sd): return Hs("commit", o["pid"], b, i, sd), draw(1024, s.net.R.n2 * len(s.inside(o, b)), "commit", o["pid"], b, i, sd, "pad")

    def pool(s, h):
        o = s.pools.get(h)
        base(o and o.get("ready"))
        return o

    @step("h", "b")
    def commit(s, h, b):
        o, R = s.pool(h), s.net.R
        t, rng, A = s.take(o["blocks"].get(b), 8, 9), s.rng(o["pid"], b, 8), o["A"][b]
        t.update(y={}, sd=rng.bytes(48))
        Y, cells, flags = {}, [], []
        for a in s.inside(o, b):
            pad = s.pad(o, A, PP, R.n1, "noncepad", o["pd"], b, a[1] if s.holds("attempt in noncepad") else 0)
            m = (s.assigned(o, b, s.wide(o, *s.nonce_mask(o, a))) + s.holds("pad on the nonce mask") * pad) % PP
            y = t["y"][a] = R.nonce(rng, o["aux"][A], o["u"][a], -m % P1)
            Y[a], (x, flag) = (y[:R.n1] + m) % P2, s.say("cells", R.cells(s.store["rec"]["rho"], y), a)
            cells.append(x), flags.append(flag)
        t["cm"], pad = s.seal(o, b, s.i, t["sd"])
        t["flags"] = flags
        return s.done(t, dict(Y=Y, cm=t["cm"], flags=flags, cells=(np.concatenate(cells or [pad]) + pad) % 1024))

    @step("h", "b", "cms", "flags", "sum")
    def opens(s, h, b, cms, flags, sum):
        o = s.pool(h)
        t, n = s.take(o["blocks"].get(b), 9, 10), len(s.inside(o, b))
        base(tuple(sorted(cms)) == tuple(sorted(flags)) == o["A"][b] and all(below(x, n, 2) for x in flags.values()) and below(sum, n * s.net.R.n2, 1024))
        s.need(own_cm=cms[s.i] == t["cm"], own_flags=flags[s.i] == t["flags"])
        t.update(cms=cms, sum=sum, told=flags, w=None, ct=s.content(o, b, cms, flags, sum))
        return s.done(t, t["sd"])

    def content(s, o, b, cms, flags, total): return Hs("content", o["pd"], b, cms if s.holds("cm in the content") else 0, flags if s.holds("flags in the content") else 0, total if s.holds("sum in the content") else 0)

    # Table C
    def first(s, o, b, ct, ks, mu, V):
        return Hs("ask", *(x if s.holds(r + " in the first digest") else 0 for r, x in (("pd", o["pd"]), ("block", b), ("content", ct), ("list", ks), ("mu", mu), ("approvers", V))))

    def coin(s, o, dg): return int(s.point(o, s.field(o, 1, "coin", dg))[0])

    @step("h", "b", "ct", "text", "ks", "sds?", "V?", "mu?", "role?")
    def ask(s, h, b, ct, text, ks, sds=None, V=None, mu=None, role=None):
        o, R = s.pool(h), s.net.R
        base(0 <= b < len(o["sizes"]))
        t, helped, kid = o["blocks"].get(b), o["d"]["row"]["kind"] == "helped", s.store["kid"]
        base((t is None or t["at"] == 10) and (V is not None or not helped) and list(V or ()) == sorted(V or ()))
        s.need(approvers_on_helped_rows_only=helped or V is None)
        if V is not None:
            s.need(count_of_approvers=len(V) == o["f"] + 1, distinct_approvers=len(set(V)) == len(V), approvers_in_S=set(V) <= set(o["S"]))
        approves = V is None or (s.i in V if role is None or s.holds("role from the set") else role)
        names = lambda x: all(x[n] == y or not s.keeps("approval names " + r) for n, (r, y) in enumerate((("the key", kid), ("the set", o["S"]), ("the party", s.i))))
        s.need(approval=not approves or any(names(x) and x[3] == text for x in s.approved), short_context=len(text[0]) < 256)
        if t and (t["w"] is None or sds and not s.keeps("sums open once")):
            t["at"] = None
            base(sds and tuple(sorted(sds)) == o["A"][b])
            s.need(sd_opens_cm=all(s.seal(o, b, i, x)[0] == t["cms"][i] for i, x in sds.items()))
            x = (t["sum"] - sum(s.seal(o, b, i, x)[1] for i, x in sds.items())).reshape(-1, R.n2)
            flagged = lambda n: any(v[n] for v in t["told"].values()) if s.keeps("a flag of any signer") else t["told"][s.i][n]
            t.update(at=10, w=dict(zip(s.inside(o, b), R.opened(x))), open={a[1] for n, a in enumerate(s.inside(o, b)) if not flagged(n)})
            t["free"] = set(t["open"])
        s.need(bound_content=t is None or ct == t["ct"], length_of_the_list=1 <= len(ks) <= o["d"]["most"], distinct_entries=len(set(ks)) == len(ks))
        base(all((b, k) in o["live"] for k in ks))
        speaks = s.i in o["Sp"][b]
        s.need(free_entries=not speaks or set(ks) <= t["free"])
        mu = R.mu(s.store["rec"]["pk"], *text) if mu is None or s.keeps("mu is formed") else mu
        dg = s.first(o, b, ct, ks, mu, V)
        s.need(new_first_digest=dg not in o["seen"])
        o["seen"].add(dg)
        if speaks:
            t["free"] -= set(ks)
        o["lists"][dg] = dict(b=b, ks=ks, mu=mu, chain=None)
        return ((obj(basis(s.spots(o, o["S"]), s.x(o), P)[:o["f"] + 1]) * s.coin(o, dg) + s.holds("pads on the coin") * s.pad(o, o["S"], P, o["f"] + 1, "coinpad", dg)) % P).tolist()

    def shift(s, dg, line, k): return draw(9, s.net.R.n1, "shift", dg, tuple(line) if s.holds("coin in the shift") else 0, k if s.holds("attempt in the shift") else 0) - 4
    def second(s, dg, line, picks): return Hs("reply", dg, line if s.holds("coin in the second digest") else 0, picks if s.holds("picks in the second digest") else 0)
    def link(s, o, dg, a, j, g): return Hs("seed", s.sigma(o, tuple(sorted((j, g)))), *((dg, a[1]) if s.holds("new seeds for each listing") else (o["pd"], a)), size=32)
    def stream(s, dg, a, j, g, seed, p, n): return draw(p, n, "point", dg, a[1], j, g, seed, p)
    def lock(s, dg, g, n, old, seed): return Hs("lock", dg, g, n, old if s.holds("chained locks") else 0, seed, size=32)
    def shut(s, x, dg, a, g, lock): return cover(x, "shut", dg, a[1], g, lock) if lock and s.holds("locks") else x
    def inner(s, x, dg, a, g, seed): return cover(x, "accept", dg if s.holds("second digest in the accept stream") else 0, a[1], g, seed) if s.holds("points under the accept seed") else x
    def covering(s, o, b): return o["Sp"][b] if s.holds("a stream for each speaker") else o["Sp"][b][-1:]

    def packed(s, o, a, c, p):
        R, f = s.net.R, o["f"]
        chi = {U: np.append(R.times(c, x % p) - m, [0] * (-R.n1 % (f + 1))) % p for (U, x), m in zip(s.wide(o, "keymask", o["pid"]).items(), s.wide(o, *s.nonce_mask(o, a)).values())}
        slots = tuple(-1 - e for e in range(f + 1))
        return sum(weight(others(slots, (at,)), at, s.x(o), p) * s.point(o, {U: x[e::f + 1] for U, x in chi.items()}, p, at) for e, at in enumerate(slots)) % p

    def body(s, o, a, ct, dg, lock):
        R, Sp = s.net.R, o["Sp"][a[0]]
        c, head = R.ball(ct), []
        for n, (p, (u, G, r)) in enumerate(zip(R.pr, o["pts"][a])):
            v = mul(p, weight2(s.spots(o, others(o["S"], (s.i,))), s.x(o), 0, p), (r - u @ c - G @ R.form(c)) % p)
            x = np.concatenate([[v[0]]] + [mul(p, o["lane"][g][n], v)[0] + (o["zero"][a][n] if g == s.i else 0) for g in Sp])
            head.append((x + s.holds("pads on bodies") * s.pad(o, o["S"], p, len(x), "body", dg, a[1] if s.holds("attempt in the pad of a body") else 0, p)) % p)
        pts = [s.packed(o, a, c, p) for p in (P1, P2)]
        if s.i not in Sp:
            pts = [(x + sum(s.stream(dg, a, s.i, g, s.link(o, dg, a, s.i, g), p, len(x)) for g in s.covering(o, a[0]))) % p for x, p in zip(pts, (P1, P2))]
        head, tail = np.concatenate(head).astype(np.uint8).tobytes(), np.concatenate(pts).astype("<u2").tobytes()
        if s.i not in Sp:
            return head + tail
        return s.shut(head + s.inner(tail + b"".join(s.link(o, dg, a, j, s.i) for j in others(o["S"], Sp)), dg, a, s.i, s.accept(o, a)), dg, a, s.i, lock)

    @step("h", "dg", "line", "picks?")
    def answer(s, h, dg, line, picks=None):
        o, R = s.pool(h), s.net.R
        e = o["lists"].get(dg)
        base(e)
        b, speaks = e["b"], s.i in o["Sp"][e["b"]]
        spent, e["spent"] = e.get("spent"), True
        s.need(**{"one answer of a speaker" if speaks else "one answer of another signer": not spent})
        base(below(line, len(line), P))
        s.need(degree_of_the_coin=len(line) == o["f"] + 1, own_point_of_the_coin=value(P, line, s.x(o)) == s.coin(o, dg))
        if b in o["blocks"] and (picks is None or s.keeps("picks are formed")):
            picks = [x and x["ct"] for x in (R.pick(s.store["rec"], e["mu"], o["blocks"][b]["w"][b, k], s.shift(dg, line, k)) for k in e["ks"])]
        base(picks is not None and len(picks) == len(e["ks"]) and all(x is None or len(x) == 48 for x in picks))
        two, lock, out = s.second(dg, line, picks), b"", []
        e["chain"] = [n for n, x in enumerate(picks) if x]
        for place, n in enumerate(e["chain"]):
            a = b, e["ks"][n]
            out.append(s.body(o, a, picks[n], two, lock))
            lock = speaks and s.lock(two, s.i, place, lock, o["s0"][a])
        return out

    @step("h", "dg", "place", "seed")
    def show(s, h, dg, place, seed):
        o = s.pool(h)
        e = o["lists"].get(dg)
        base(e and s.i in o["Sp"][e["b"]])
        chain, b, ks = e["chain"], e["b"], e["ks"]
        right = lambda n: seed == s.accept(o, (b, ks[n]))
        if s.keeps("a showing forgets the list"):
            del o["lists"][dg]
        if chain is None:
            s.need(an_answered_list=False)
            chain = list(range(len(ks)))
        base(0 <= place < len(chain))
        n = chain[place]
        s.need(seed_of_this_place=right(n) or not s.keeps("accept seeds only") and seed == o["s0"][b, ks[n]] or not s.keeps("place of the seed") and any(seed == s.accept(o, a) for a in o["s0"]))
        o["blocks"][b]["free"] |= set(ks[n + 1:] if s.keeps("later attempts only") else ks)
        return True

    @step("h", "dg")
    def forget(s, h, dg):
        o = s.pool(h)
        e = o["lists"].pop(dg, None)
        if e and not s.keeps("a drop frees nothing") and e["b"] in o["blocks"]:
            o["blocks"][e["b"]]["free"] |= set(e["ks"])
        return True
