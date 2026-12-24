"""The parties of proofs/pingo-helpers-ahead.md, with the tests of Tables A to C. Tests that the base makes are named base and are never dropped."""
from _wider_parties import *

ROWS = {(5, 5, 2, 3, "ramp", "seeds"), (7, 5, 2, 3, "ramp", "seeds"), (7, 7, 3, 4, "ramp", "seeds"), (5, 5, 2, 3, "triangle", "seeds")}
basis = lambda n, t: coefficients(P, {x: int(x == t) for x in range(n)})


@lru_cache(None)
def first_level(w):
    """For a first level of width w: the nodes of the sent values, the polynomials of columns and of sent values, and that of the value at w - 1, which is formed."""
    nodes, all_ = tuple(t for t in range(2 * w - 1) if t != w - 1), [basis(2 * w - 1, t) for t in range(2 * w - 1)]
    return nodes, [basis(w, t) for t in range(w)], [[(a - (t < w - 1) * b) % P for a, b in zip(all_[t], all_[w - 1])] for t in nodes], all_[w - 1]


_, WIDE, SENT, _ = first_level(4)
plus = lambda xs: int(np.bitwise_xor.reduce(obj([0, *xs])))


class Powers:
    """The engine for the powers as an ideal step: points of lambda z^u at degree f."""

    def __init__(s, net): s.net, s.runs = net, {}
    def start(s, x, o, points): s.runs.setdefault(o["pid"], dict(o=o, pts={}))["pts"][x.i] = points

    def result(s, pid, i):
        r = s.runs[pid]
        S, f = r["o"]["S"], r["o"]["f"]
        if "mu" not in r and set(S) - s.net.C <= set(r["pts"]):
            lam, *zs = at(P, {S.index(j) + 1: y for j, y in r["pts"].items() if j not in s.net.C})
            r["mu"] = [[[lam * pow(int(z), u, P) % P] + [num(s.net.rng.bytes(32)) % P for _ in range(f)] for u in range(1, 2 * s.net.layer.wide - 1)] for z in zs]
        return "mu" in r and [[value(P, c, S.index(i) + 1) for c in x] for x in r["mu"]]


class Ahead(Signer):
    @step("desc")
    def describe(s, desc):
        teams = desc["teams"] or ()
        every = [j for t in teams for j in t]
        s.need(table=desc["row"] in ROWS and desc["window"] == s.net.window)
        if desc["row"][4] == "triangle":
            s.need(pairs_and_triangle=[len(set(t)) for t in teams] == [2] * (desc["row"][2] - 1) + [3], members_are_holders=set(every) <= set(range(1, desc["row"][0] + 1)),
                   disjoint=len(set(every)) == len(every), all_holders=set(every) >= set(range(1, desc["row"][0] + 1)))
        return True

    @step("kid", "S", "A", "form", "series", "m", "sizes", "row?")
    def begin(s, kid, S, A, form, series, m, sizes, row=None):
        d = s.store["desc"] if s.holds("row from the store") else {**s.store["desc"], **(row or {})}
        N, _, f = d["row"][:3]
        base(s, kid == s.store["kid"] and list(S) == sorted(set(S)) and s.i in S and set(S) <= set(range(1, N + 1)) and 1 <= sum(sizes) <= 64)
        s.need(protocol=d["protocol"] == "ahead", count_of_holders=len(S) == 2 * f + 1, count_of_signers=len(set(A)) == len(A) == f + 1, signers_in_S=set(A) <= set(S),
               worker_set=d["row"][4] != "triangle" or all(set(A) & set(G) for G in holders(d)), form_is_served=form in d["forms"], layout=m >= 1 and len(sizes) == m * series, no_empty_block=min(sizes) >= 1)
        every = lambda i: list(combinations([j for j in S if j != i], f))
        h, A = s.fresh(), tuple(sorted(A))
        s.pools[h] = dict(turn="listed", S=S, A=[A] * len(sizes), sizes=sizes, d=d, f=f, deg=f, run=None, dealt=False, coin_form=form == "coin", form=form, series=series, m=m, blocks={}, spent=set(),
                          lists=dict(coin=every(0), masks={i: every(i) for i in S}, bits={i: every(i) for i in S}))
        return h

    def field(s, o, *label): return int(s.seeded(o, o["lists"]["coin"], P, 1, (o["pid"], *label))[0])

    def twin(s, o, *label):
        groups = [(U, tuple(j for j in o["S"] if j not in U)) for U in o["lists"]["coin"] if s.i not in U]
        return plus(scale(phi(TWO, tuple(s.x(o, u) for u in U), s.x(o)), big(s.group(o, G), G, o["pid"], *label)) for U, G in groups)

    def bit(s, o, m, i, *name, whole=False): return s.seeded(o, o["lists"]["bits"][i], m, s.L.bits, ("bit", o["pid"], *name, i), "bit", i, whole)
    def packed(s, o, *name): return combine([1 << n for n in range(s.L.bits * len(o["A"][0]))], np.concatenate([s.bit(o, TWO, i, *name) for i in o["A"][0]]))

    @step("h", "names")
    def listed(s, h, names):
        o = s.mine(s.pools, h, "listed")
        base(s, len(names) == len(o["S"]) and names[s.x(o) - 1] == h)
        o["pid"] = pid = H("pool", s.store["kid"], o["S"], o["sizes"], names, o["A"][0] if s.holds("signers in the name") else 0, (o["form"], o["series"], o["m"]) if s.holds("layout in the name") else 0)
        every = [(b, k) for b, n in enumerate(o["sizes"]) for k in range(n)]
        pts = {("fair", *bk): s.seeded(o, o["lists"]["coin"], TWO, s.L.fair, ("fair", pid, bk), "bit") for bk in every}
        s.net.coins.start(s, o, pts | {("rho", b, k, i): s.bit(o, TWO, i, b, k) for b, k in every for i in o["A"][0]})
        if o["coin_form"]:
            s.net.powers.start(s, o, [s.field(o, "blind")] + [s.field(o, "first coin", n) for n in range(o["series"])])
        o.update(turn="roots", dig=pid)
        return True

    def within(s, o, n): return [(b, k) for b in range(n * o["m"], min(n * o["m"] + o["m"], len(o["sizes"]))) for k in range(o["sizes"][b])]

    @step("h")
    def roots(s, h):
        o = s.mine(s.pools, h, "roots")
        o["coin"], o["mu"] = s.net.coins.result(o["pid"]), not o["coin_form"] or s.net.powers.result(o["pid"], s.i)
        if not (o["coin"] and o["mu"]):
            raise Refused("base")
        o["turn"], A, pid = "toss", o["A"][0], o["pid"]
        if s.i not in A:
            return {}
        o["aux"], roots = {A: s.L.shape(s.rest(A))}, []
        for n in range(o["series"]):
            mask, leaves = s.masks(o, s.i, s.L.early, ("early", pid, n, s.i), whole=True), []
            for b, k in s.within(o, n):
                t = o["blocks"].setdefault(b, dict(turn="commit", tries=[], leaves=[], paths={}))
                t["tries"].append(s.lie.get("direction", lambda *a: a[-1])(b, k, s.L.draw(s.rng))), t["leaves"].append((s.fresh(), ints(obj(t["tries"][k]["x"]) + mask)))
                leaves.append(H("leaf", pid, s.lie.get("named", lambda b: b)(b), k, s.i, t["leaves"][k]))
            top, paths = tree((pid, n, s.i), leaves)
            roots.append(top), [o["blocks"][b]["paths"].update({k: y}) for (b, k), y in zip(s.within(o, n), paths)]
        o["sent"] = dict(roots=roots, kappa=ints(obj(o["aux"][A]["kappa"]) + s.masks(o, s.i, s.L.nk, ("kappa", pid, s.i), whole=True)))
        return o["sent"]

    @step("h", "lists?", "digest?")
    def toss(s, h, lists=None, digest=None):
        o = s.mine(s.pools, h, "toss")
        if s.i in o["A"][0]:
            base(s, sorted(lists) == list(o["A"][0]) and lists[s.i] == o["sent"] and all(s.fits(o, i, m["kappa"], s.L.nk) for i, m in lists.items()))
            s.need(one_root_for_each_series=all(len(m["roots"]) == o["series"] for m in lists.values()))
            digest = H("digest", lists) if digest is None or s.holds("a signer forms the digest") else digest
        o.update(lists4=lists, lst=H("list", o["pid"], digest), turn="ready")
        o["tau"] = s.field(o, "toss", o["lst"])
        return o["tau"]

    def products(s, o, i, n):
        """The points of blind times masks for prover i in series n, with kappa and the constant last."""
        pid, lam, L = o["pid"], s.field(o, "blind"), s.L
        a, late, fm = s.masks(o, i, L.early, ("early", pid, n, i)), s.masks(o, i, L.late, ("late", pid, n, i)), s.masks(o, i, s.folds(o), ("fold", pid, n, i), "field")
        rest = np.concatenate([late, fm[-2 * L.tail - 1:] if o["coin_form"] else fm, s.bit(o, P, i, "series", n), s.masks(o, i, L.nk, ("kappa", pid, i)), [1]]) * lam
        if not o["coin_form"]:
            return np.concatenate([a * lam, rest]) % P
        times = lambda c: sum(x * y for x, y in zip(c, [lam] + o["mu"][n]))
        (_, wide, sent, _), tops = first_level(L.wide), -(-L.dirs // L.wide)
        w, more, a = [times(c) % P for c in wide], a[L.dirs:] * lam, list(a[:L.dirs]) + [0] * L.wide
        return np.concatenate([[sum(w[t] * a[L.wide * r + t] for t in range(L.wide)) for r in range(tops)], [sum(times(c) * y for c, y in zip(sent, fm))], more, rest]) % P

    def folds(s, o): return 2 * s.L.wide + 2 * s.L.tail - 1 if o["coin_form"] else 2 * s.L.levels + 1

    def hand(s, o, j, l, n, *place): return draw(P, n, s.pair(j + l - s.i), "hand", o["pid"], j, l, place)
    def hand2(s, o, j, l, *place): return big(s.pair(j + l - s.i), "hand", o["pid"], j, l, place)

    def places(s, o, i, n):
        L = s.L
        count = -(-L.dirs // L.wide) + 2 + L.early - L.dirs + 2 * L.tail if o["coin_form"] else L.early + 2 * L.levels + 1
        return (("series", n, i), count + L.late + L.bits), (("kappa", i), L.nk), (("one",), 1)

    def pads(s, o, i, n, pairs): return sum(np.concatenate([s.hand(o, j, l, c, *x) for x, c in s.places(o, i, n)]) for j, l in pairs)
    def weight(s, m, o, among): return lag(m, tuple(s.x(o, j) for j in among), 0)[among.index(s.i)]

    @step("h", "line")
    def ready(s, h, line):
        o = s.mine(s.pools, h, "ready")
        base(s, below(line, o["f"] + 1, P) and value(P, line, s.x(o)) == o["tau"])
        o.update(tr=H("turn", o["lst"], o["dig"], o["coin"], line), line=line)
        A, S = o["A"][0], o["S"]
        out = dict(macs={j: s.mac("echo", (o["pid"], "toss"), s.i, j, o["tr"]) for j in A if j != s.i})
        if s.i in A:
            o["turn"] = "confirm"
            return out
        w, w2, lam, pairs = s.weight(P, o, S), s.weight(TWO, o, S), s.twin(o, "blind"), [(s.i, l) for l in A]
        names = [*o["coin"], *(("series", n) for n in range(o["series"])), ()]
        out["masks"] = {(n, i): ints((w * s.products(o, i, n) + s.pads(o, i, n, pairs)) % P) for n in range(o["series"]) for i in A}
        out["bits"] = {x: scale(w2, big_mul(lam, s.packed(o, *x) if x else 1)) ^ plus(s.hand2(o, s.i, l, "Y", x) for l in A) for x in names}
        out["screens"] = {(n, i): [int(w * s.field(o, "factor", n, i) * s.field(o, "screen", n) + sum(s.hand(o, s.i, l, 1, "screen", n, i)[0] for l in A)) % P,
                                   scale(w2, big_mul(s.twin(o, "factor", n, i), s.twin(o, "screen", n))) ^ plus(s.hand2(o, s.i, l, "screen", n, i) for l in A)] for n in range(o["series"]) for i in A}
        del s.pools[h]
        return out

    @step("h", "macs")
    def confirm(s, h, macs):
        o = s.mine(s.pools, h, "confirm")
        s.need(echo_of_the_toss=all(macs.get(j) == s.mac("echo", (o["pid"], "toss"), j, s.i, o["tr"]) for j in o["S"] if j != s.i))
        o["turn"] = "ready pool"
        return True

    @step("h", "b", "cms", "sum", "text")
    def reveal(s, h, b, cms, sum, text):
        o, t = s.block(h, b, "reveal")
        base(s, any(x[0] == s.store["kid"] and x[1] == o["S"] and x[3] == text for x in s.approved) and sorted(cms) == list(o["A"][b]) and cms[s.i] == t["cm"])
        s.need(approval_names_A=(s.store["kid"], o["S"], o["A"][b], text) in s.approved, short_context=len(text[0]) < 256)
        mu = s.L.mu(s.store["pk"], *text)
        t.update(turn="score", mu=mu, cms=cms, sum=sum, ct=H("content", o["tr"], b, mu, cms, H("sum", o["pid"], b, sum)))
        return t["sd"]

    def rho(s, o, b, k): return ints(s.bit(o, P, s.i, b, k, whole=True) % 2)
    def first(s, o, b, k, i, ct, c, score, m): return H("first", o["pid"], b // o["m"], b, i, ct, k, c, score, m["leaf"][1], m["late"], m["chi"], m.get("free"))

    def laid(s, o, b, k, i, ct, c, score, m, x, kappa, bits):
        pub = dict(rot=s.L.twist(o["tr"], b, k, i), ct=c, o=score, chi=m["chi"])
        h = s.first(o, b, k, i, ct, c, score, m)
        return h, s.L.vectors(FP, x % P, kappa % P, bits, pub, h, free=(0, 0) if s.holds("free places are constants") else m.get("free", (0, 0)))

    def rows(s, V, z): return (V.reshape(s.L.grid, s.L.wide) @ obj(value(P, c, z) for c in first_level(s.L.wide)[1]) % P).reshape(1, s.L.grid)

    def check(s, o, b, k, i, ct, c, score, m, v, coin):
        """The check value of the proof m of i, at the list v of masks. It is affine in v."""
        L = s.L
        kappa, end = obj(o["lists4"][i]["kappa"]) - v[-L.nk:], len(v) - L.nk - L.bits
        if not o["coin_form"]:
            n = L.early + L.late
            h, (X, Y, Z) = s.laid(o, b, k, i, ct, c, score, m, obj(m["leaf"][1] + m["late"]) - v[:n], kappa, v[end:end + L.bits])
            return fold(FP, *fill(FP, X, Y, v[end - 1:end].reshape(1, 1)), Z, h, v[n:end].reshape(1, -1), m["fold"])[0, 0]
        (vw1, z), tops, (_, _, sent, formed), n = coin, -(-L.dirs // L.wide), first_level(L.wide), end - 2 * L.tail - 1
        h, (X, Y, Z) = s.laid(o, b, k, i, ct, c, score, m, np.concatenate([obj(m["leaf"][1][:L.dirs]), obj(m["leaf"][1][L.dirs:] + m["late"]) - v[tops + 1:n]]), kappa, v[end:end + L.bits])
        move = np.concatenate([v[:tops], obj([0] * (L.grid - tops))]).reshape(1, L.grid)
        G = (sum(value(P, q, z) * y for q, y in zip(sent, m["g"])) + v[tops] + value(P, formed, z) * Z) % P
        X, Y = fill(FP, s.rows(X, z) - move, s.rows(Y, z) - 4 * FP.coins(1, "weights", h)[0, 0] * move, v[end - 1:end].reshape(1, 1))
        return fold(FP, X % P, Y % P, G, H("start", vw1, z, i), v[n:end].reshape(1, -1), m["fold"])[0, 0]

    @step("h", "b", "k", "scores")
    def prove(s, h, b, k, scores):
        o = s.pools.get(h)
        base(s, o and o["turn"] == "ready pool" and b in o["blocks"])
        n, pid = b // o["m"], o["pid"]
        s.need(series_is_taken=n not in o["spent"])
        o["spent"].add(n)
        for other in {x for x, _ in s.within(o, n)} - {b} if s.keeps("series is taken") else ():
            o["blocks"][other]["turn"] = None
        o, t = s.block(h, b, "prove")
        s.window(o, b, k, scores)
        base(s, scores[s.i] == t["o"][k])
        src = o["blocks"][s.lie.get("other", b)]
        st, c, sums, aux = src["tries"][k], t["picks"][k], s.bit(o, P, s.i, "series", n, whole=True), o["aux"][o["A"][b]]
        chi = s.lie.get("chi", lambda x: x)([u ^ int(v % 2) for u, v in zip(s.rho(o, b, k), sums)])
        held, score = sum(int(u % 2) * (1 - 2 * v) + v << l for l, (u, v) in enumerate(zip(sums, chi))), s.lie.get("n", t["n"][k])
        late = s.lie.get("late", lambda x: x)(s.L.entries(P, aux, st, t["rot"][k], c, score, (scores[s.i] + held - score) >> s.L.bits, s.rng)) + ints(sums // 2)
        m = dict(leaf=src["leaves"][k], path=src["paths"][k], chi=chi, late=ints(obj(late) + s.masks(o, s.i, s.L.late, ("late", pid, n, s.i), whole=True)), **s.lie.get("more", {}))
        fm = s.masks(o, s.i, s.folds(o), ("fold", pid, n, s.i), "field", True)
        h0, (X, Y, Z) = s.laid(o, b, k, s.i, t["ct"], c, scores[s.i], m, obj(st["x"] + late), obj(aux["kappa"]), sums)
        if o["coin_form"]:
            m["g"] = [int(FP.dot(s.rows(X, z), s.rows(Y, z))[0, 0] - y) % P for z, y in zip(first_level(s.L.wide)[0], fm)]
            t.update(claim=(X, Y), fm=fm[len(m["g"]):])
        else:
            m["fold"] = fold(FP, *fill(FP, X, Y, fm[-1:].reshape(1, 1)), Z, h0, fm.reshape(1, -1))
        t.update(turn="coin" if o["coin_form"] else "open", k=k, c=c, score=scores[s.i], sent=m)
        return m

    def tests(s, o, t, b, k, c, scores, proofs):
        """The tests of step 9 of the base, and those on chi and on the place of a leaf."""
        n, own = b // o["m"], lambda m: {a: v for a, v in m.items() if a != "chi"}
        s.window(o, b, k, scores)
        base(s, s.i in proofs and (k, c, scores[s.i], own(proofs[s.i])) == (t["k"], t["c"], t["score"], own(t["sent"])))
        s.need(own_chi=lambda: proofs[s.i]["chi"] == t["sent"]["chi"], chi_are_bits=all(below(m["chi"], s.L.bits, 2) for m in proofs.values()))
        for i, m in proofs.items():
            spot = s.within(o, n).index((b, k)) if s.holds("place of a leaf") else m.get("place", s.within(o, n).index((b, k)))
            base(s, climb((o["pid"], n, i), len(s.within(o, n)), spot, H("leaf", o["pid"], b, k, i, m["leaf"]), m["path"]) == o["lists4"][i]["roots"][n]
                 and s.fits(o, i, m["leaf"][1], s.L.early) and s.fits(o, i, m["late"], s.L.late) and (below(m["g"], 2 * s.L.wide - 2, P) if o["coin_form"] else folded(FP, m["fold"], s.L.levels)))

    def over(s, o, m, *label): return s.zero(o, o["A"][0], (lambda y: draw(P, 1, y, "pad", *label)[0]) if m else lambda y: big(y, "pad", *label), m)

    @step("h", "b", "k", "c", "scores", "firsts")
    def coin(s, h, b, k, c, scores, firsts):
        o, t = s.block(h, b, "coin")
        s.need(one_first_part_each=sorted(firsts) == list(o["A"][b]))
        s.tests(o, t, b, k, c, scores, firsts)
        t.update(turn="second", scores=scores, firsts=firsts, vw1=H("view one", t["ct"], k, c, scores, firsts))
        return int(s.weight(P, o, o["A"][b]) * s.field(o, "first coin", b // o["m"]) + s.over(o, P, t["vw1"], "coin")) % P

    @step("h", "b", "z")
    def second(s, h, b, z):
        o, t = s.block(h, b, "second")
        base(s, below([z], 1, P))
        X, Y = fill(FP, s.rows(t["claim"][0], z), s.rows(t["claim"][1], z), t["fm"][-1:].reshape(1, 1))
        t.update(turn="last", z=z, part=fold(FP, X, Y, 0 * FP.one, H("start", t["vw1"], z, s.i), t["fm"].reshape(1, -1)))
        return t["part"]

    def form(s, o, b, t, vw, proofs, coin, get):
        """The weights of the view, applied to lists of products. Signers and the coordinator compute this alike."""
        out = 0
        for i, m in proofs.items():
            f, v = lambda v: s.check(o, b, t["k"], i, t["ct"], t["c"], t["scores"][i], m, v, coin), get(i)
            zero = f(0 * v[:-1])
            out += FP.coins(1, vw, i)[0, 0] * (f(v[:-1] % P) - zero + zero * v[-1])
        return out % P

    def claimed(s, o, proofs): return plus((v & 1) << s.L.bits * o["A"][0].index(i) + l for i, m in proofs.items() for l, v in enumerate(m["chi"]))

    def opening(s, o, t, b, vw, proofs, coin):
        A, S, n, k = o["A"][b], o["S"], b // o["m"], t["k"]
        pairs, chi = [(j, s.i) for j in S if j not in A], s.claimed(o, t.get("firsts", proofs))
        e = s.form(o, b, t, vw, proofs, coin, lambda i: s.weight(P, o, S) * s.products(o, i, n) - s.pads(o, i, n, pairs)) - s.weight(P, o, A) * s.field(o, "screen", n) + s.over(o, P, vw, "open")
        if coin:
            e += FP.coins(1, vw, 0)[0, 0] * s.weight(P, o, A) * (o["mu"][n][0] - coin[1] * s.field(o, "blind"))
        two = scale(s.weight(TWO, o, S), big_mul(s.twin(o, "blind"), s.packed(o, b, k) ^ s.packed(o, "series", n) ^ chi)) ^ scale(s.weight(TWO, o, A), s.twin(o, "screen", n))
        two ^= plus(s.hand2(o, j, l, "Y", (b, k)) ^ s.hand2(o, j, l, "Y", ("series", n)) ^ big_mul(chi, s.hand2(o, j, l, "Y", ())) for j, l in pairs)
        t.update(turn="answer", vw=vw)
        return [int(e % P), two ^ s.over(o, TWO, vw, "open")]

    @step("h", "b", "k", "c", "scores", "proofs")
    def opens(s, h, b, k, c, scores, proofs):
        o, t = s.block(h, b, "open")
        base(s, sorted(proofs) == list(o["A"][b]))
        s.tests(o, t, b, k, c, scores, proofs)
        t["scores"] = scores
        return s.opening(o, t, b, H("view", t["ct"], k, c, scores, proofs), proofs, None)

    @step("h", "b", "seconds", "z?")
    def last(s, h, b, seconds, z=None):
        o, t = s.block(h, b, "last")
        s.need(one_second_part_each=sorted(seconds) == list(o["A"][b]), own_second_part=seconds.get(s.i) == t["part"])
        base(s, all(i in t["firsts"] and folded(FP, x, s.L.tail) for i, x in seconds.items()))  # it refuses a second part whose first part it does not hold
        z = t["z"] if z is None or s.holds("the coin of the own step") else z
        return s.opening(o, t, b, H("view", t["vw1"], z, seconds), {i: dict(t["firsts"][i], fold=x) for i, x in seconds.items() if i in t["firsts"]}, (t["vw1"], z))

    @step("h", "b", "e")
    def answer(s, h, b, e):
        o, t = s.block(h, b, "answer")
        base(s, below(e[:1], 1, P) and below(e[1:], 1, 2**255))
        A, S, n, L = o["A"][b], o["S"], b // o["m"], s.L
        vw = H("view two", t["vw"], e if s.holds("sums in the last view") else 0)
        key, keys = [int(draw(P, 1, s.sigma((s.i,)), "key", vw)[0]), big(s.sigma((s.i,)), "key", vw)], {}
        for i in A:
            nu, nu2 = s.field(o, "factor", n, i), s.twin(o, "factor", n, i)
            one = e[0] * s.weight(P, o, A) * nu + s.weight(P, o, S) * nu * s.field(o, "screen", n) - sum(s.hand(o, j, s.i, 1, "screen", n, i)[0] for j in S if j not in A)
            two = scale(s.weight(TWO, o, A), big_mul(e[1], nu2)) ^ scale(s.weight(TWO, o, S), big_mul(nu2, s.twin(o, "screen", n))) ^ plus(s.hand2(o, j, s.i, "screen", n, i) for j in S if j not in A)
            keys[i] = [int(one + (i == s.i) * key[0] + s.over(o, P, vw, i)) % P, two ^ (i == s.i) * key[1] ^ s.over(o, TWO, vw, i)]
        z = L.respond(t["tries"][t["k"]], t["c"], s.share(A)) + s.zero(o, A, lambda y: draw(L.q, L.width, y, "mask", vw), 1) + draw(L.q, L.width, "lock", vw, s.i, key)
        return dict(keys=keys, z=ints(z % L.q), vw=vw)


class Leave(Run):
    """The coordinator of a pool with helpers ahead. It keeps the sums of the deposits."""

    def __init__(r, K, S, A, form, series, m, sizes, edit=None, **more):
        r.A = A
        super().__init__(K, S, sizes, edit, A=A, form=form, series=series, m=m, **more)

    def o(r, i): return r.K[j := i if i in r.A else r.A[0]].pools[r.h[j]]

    def word(r, i, text): return r.kid, r.S, r.A, text

    def pool(r):
        S, A, every = r.S, r.A, lambda out, who: all(i in out for i in who)
        if not (every(r.h, S) and every(r.ask("listed", S, lambda i: dict(names=[r.h[j] for j in S])), S) and every(sent := r.ask("roots", S, lambda i: {}), S)):
            return False
        lists = {i: sent[i] for i in A}
        if not every(tau := r.ask("toss", S, lambda i: dict(lists=lists) if i in A else dict(digest=H("digest", lists))), S):
            return False
        line = coefficients(P, {n + 1: tau[j] for n, j in enumerate(S[:r.o(A[0])["f"] + 1])})
        r.left = r.ask("ready", S, lambda i: dict(line=line))
        return every(r.ask("confirm", A, lambda i: dict(macs={j: m["macs"][i] for j, m in r.left.items() if j != i})), A)

    def scores(r, b, V, text, keys=None):
        K, L, o, A = r.K, r.L, r.o(r.A[0]), r.A
        if len(com := r.ask("commit", A, lambda i: dict(b=b))) < len(A):
            return None
        r.sum = ints(sum(obj(m["cells"]) for m in com.values()) % L.cells)
        sds = r.ask("reveal", A, lambda i: dict(b=b, cms={j: m["cm"] for j, m in com.items()}, sum=r.sum, text=text))
        if len(got := r.ask("score", A, lambda i: dict(b=b, sds=sds))) < len(A):
            return None
        cells = (obj(r.sum) - sum(K[i].pad(o, b, i, sds[i])[1] for i in A)) % L.cells
        r.picks = r.kept = {**getattr(r, "kept", {}), b: [L.pick(K[1].store["pk"], L.mu(K[1].store["pk"], *text), c, len(A)) for c in cells.reshape(r.sizes[b], -1)]}
        return [{i: got[i][k] for i in A} for k in range(r.sizes[b])]

    def call(r, b, k, scores):
        A, o, x, c = r.A, r.o(r.A[0]), r.K[r.A[0]], r.picks[b][k][0]
        n, coin, helpers = b // o["m"], None, [m for j, m in r.left.items() if j not in A]
        if len(proofs := r.ask("prove", A, lambda i: dict(b=b, k=k, scores=scores))) < len(A):
            return None
        firsts = proofs = r.edit("proofs", 0, proofs)
        if o["coin_form"]:
            if len(z := r.ask("coin", A, lambda i: dict(b=b, k=k, c=c, scores=scores, firsts=firsts))) < len(A):
                return None
            z = r.edit("z", 0, sum(z.values()) % P)
            seconds = r.edit("seconds", 0, r.ask("second", A, lambda i: dict(b=b, z=z)))
            again = r.edit("z again", 0, z)  # another coin beside the second parts, on which the coordinator then weighs the deposits
            got, coin = r.ask("last", A, lambda i: dict(b=b, seconds=seconds, **({} if again == z else dict(z=again)))), (o["blocks"][b]["vw1"], again)
            proofs = {i: dict(firsts[i], fold=y) for i, y in seconds.items() if i in firsts}
        else:
            got = r.ask("opens", A, lambda i: dict(b=b, k=k, c=c, scores=scores, proofs=proofs))
        if len(got) < len(A):
            return None
        t = o["blocks"][b]
        e = (sum(y[0] for y in got.values()) + x.form(o, b, t, t["vw"], proofs, coin, lambda i: sum(obj(m["masks"][n, i]) for m in helpers))) % P
        two = plus(y[1] for y in got.values()) ^ plus(m["bits"][b, k] ^ m["bits"]["series", n] ^ big_mul(x.claimed(o, firsts), m["bits"][()]) for m in helpers)
        if len(got := r.ask("answer", A, lambda i: dict(b=b, e=[int(e), two]))) < len(A):
            return None
        keys = {i: [(sum(m["keys"][i][0] for m in got.values()) + sum(m["screens"][n, i][0] for m in helpers)) % P,
                    plus(m["keys"][i][1] for m in got.values()) ^ plus(m["screens"][n, i][1] for m in helpers)] for i in A}
        z = sum(obj(m["z"]) - draw(r.L.q, r.L.width, "lock", m["vw"], i, keys[i]) for i, m in got.items()) % r.L.q
        return r.L.combine(getattr(r, "pk", x.store["pk"]), r.picks[b][k], z)
