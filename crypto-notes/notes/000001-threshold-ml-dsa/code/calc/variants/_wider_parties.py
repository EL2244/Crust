"""The parties of proofs/pingo-wider-check.md, with the tests of Tables A to D. Tests that the base makes are named base and are never dropped."""
from _pingo_small import *

ROWS = {(5, 5, 2, 3, "ramp", "seeds"), (5, 5, 2, 4, "ramp", "seeds"), (5, 5, 2, 3, "triangle", "seeds"), (6, 5, 2, 3, "stock", "seeds"), (5, 5, 2, 5, "teams", "seeds"),
        (7, 5, 2, 3, "teams", "seeds"), (8, 5, 2, 4, "teams", "seeds"), (7, 7, 2, 3, "teams", "cover"), (5, 5, 2, 5, "teams", "dealt"), (7, 7, 3, 7, "teams", "dealt"),
        (8, 5, 2, 4, "teams", "dealt")}
STEP, MOST = 2**40, 35


def base(s, ok):
    if not s.corrupt and not ok:
        raise Refused("base")


def holders(d):
    """The holders of each piece."""
    N, Tp, kind = d["row"][0], d["row"][3], d["row"][4]
    if kind == "ramp":
        return list(combinations(range(1, N + 1), N - Tp + 1))
    return list(d["teams"]) if kind != "triangle" else list(d["teams"][:-1]) + list(combinations(d["teams"][-1], 2))


def family(d, L):
    """The groups that a set-up on the list L serves. Pairs have pair keys."""
    N, T, f, _, _, form = d["row"]
    if form == "cover":
        return sorted({tuple(j for j in S if j not in U) for S, c in d["sets"].items() if set(S) <= set(L) for x in [c["coin"], *c["masks"].values(), *c["bits"].values()] for U in x})
    return [G for g in ([T - f] if form == "seeds" else range(3, d["a"] + 2)) for G in combinations(L, g) if g > 2]


def on_seeds(d):
    """True where the seeds of key generation give all group keys."""
    N, T, f, Tp, kind, form = d["row"]
    return "numbers" in d or kind in ("stock", "triangle") or kind == "ramp" and (T - f if form == "seeds" else d["a"] + 1) <= N - Tp + 1


class Holder(Party):
    def __init__(s, net, i, corrupt):
        super().__init__(net, i, corrupt)
        s.i, s.rng, s.L, s.lie, s.store, s.runs, s.open, s.pools, s.approved = i, net.rng, net.layer, {}, None, {}, {}, {}, set()

    @step("desc")
    def describe(s, desc):
        N, T, f, Tp, kind, form = desc["row"]
        teams, every = desc["teams"] or (), [j for t in desc["teams"] or () for j in t]
        s.need(table=desc["row"] in ROWS and desc["window"] == s.net.window and (desc["blind"] or form != "seeds"), approvers_above_f=desc["T0"] > f, approvers_at_most_N=desc["T0"] <= N)
        if kind in ("teams", "stock"):
            s.need(count_of_teams=len(teams) == Tp, no_empty_team=all(teams))
        if kind == "triangle":
            s.need(pairs_and_triangle=[len(set(t)) for t in teams] == [2] * (f - 1) + [3])
        if teams:
            s.need(members_are_holders=set(every) <= set(range(1, N + 1)), disjoint=len(set(every)) == len(every), all_holders=set(every) >= set(range(1, N + 1)))
        if form == "dealt":
            s.need(size_of_groups=1 <= desc["a"] <= f)
        for S, c in desc["sets"].items():
            s.need(size_of_a_listed_set=len(set(S)) == len(S) == T and set(S) <= set(range(1, N + 1)))
            for size, i, x in [((T - 1) // 2, 0, c["coin"])] + [(size, i, c[use][i]) for use, size in (("masks", T - f - 1), ("bits", (T - 1) // 2)) for i in S]:
                s.need(most_sets=len(x) <= MOST, no_set_twice=len(set(x)) == len(x), size_of_sets=all(len(set(U)) == len(U) == size for U in x),
                       inside=all(set(U) <= set(S) for U in x), without_owner=all(i not in U for U in x),
                       covers=all(any(set(W) <= set(U) for U in x) for W in combinations([j for j in S if j != i], f)))
        return True

    def holds(s, rule):
        """A rule on how a value is formed. Cheaters form it alike, unless a play says otherwise."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def carries(s, m, G):
        """The least holder carries a piece into the key. With the rule dropped, two builds read the rule of the base in two ways."""
        return s.i == (min(G) if s.holds("the least holder carries") or s.i % 2 == 0 else G[m % len(G)])

    def sigma(s, G):
        k = s.store
        return H("sigma", k["kid"], G, [x for U, x in sorted(k["seeds"].items()) if not set(U) & set(G)])

    def pair(s, j):
        if s.store["pair"] and j not in s.store["pair"]:
            raise Refused("base")  # a key that it does not hold
        return s.store["pair"][j] if s.store["pair"] else s.sigma(tuple(sorted((s.i, j))))

    def mac(s, label, name, a, b, x): return H(s.pair(a + b - s.i), label, name, (a, b) if s.holds("names in a MAC") else (), x)

    def ours(s): return s.store["desc"].get("version", "wider") == "wider"

    def mine(s, table, h, turn):
        """The run in memory under this handle, if this step is its next one. The step uses the state up."""
        o = table.get(h)
        base(s, o and o["turn"] == turn)
        o["turn"] = None
        return o

    @step("kid", "names")
    def offer(s, kid, names):
        N, T = s.store["desc"]["row"][:2]
        base(s, kid == s.store["kid"] and s.i in names and set(names) <= set(range(1, N + 1)) and list(names) == sorted(set(names)))
        s.need(protocol=s.ours(), list_of_a_run=len(names) == N or len(names) == T and (not s.store["desc"]["sets"] or names in s.store["desc"]["sets"]))
        nonce = s.fresh()
        s.open[nonce] = dict(turn="join", L=names)
        return nonce

    @step("h", "nonces")
    def join(s, h, nonces):
        o = s.mine(s.open, h, "join")
        base(s, len(nonces) == len(o["L"]) and h in nonces)
        s.need(own_place=nonces[o["L"].index(s.i)] == h)
        run = o["run"] = H("run", s.store["kid"], o["L"], nonces)
        o.update(turn="keys", keys={}, due=[])
        out = {}
        for G in (G for G in family(s.store["desc"], o["L"]) if s.i in G):
            maker, second = G[sum(G) % len(G)], G[(sum(G) + 1) % len(G)]
            if s.i in (maker, second):
                o["keys"][G] = H(s.pair(maker + second - s.i), "key", run, G)
            else:
                o["due"].append((G, maker))
            for j in set(G) - {maker, second} if s.i == maker else ():
                out[j, G] = xor(s.lie.get("key", lambda *a: a[-1])(j, G, o["keys"][G]), H(s.pair(j), "send", run, G, s.i, j))
        return out

    def held(s, o, j): return H("held", [H("mark", o["run"], G, k) for G, k in sorted(o["keys"].items()) if j in G])

    @step("h", "boxes")
    def keys(s, h, boxes):
        o = s.mine(s.open, h, "keys")
        if sorted(boxes) != sorted(G for G, _ in o["due"]) or any(len(x) != 32 for x in boxes.values()):
            raise Refused("base")
        o["keys"].update({G: xor(boxes[G], H(s.pair(j), "send", o["run"], G, j, s.i)) for G, j in o["due"]}), o.update(turn="keep")
        return {j: s.mac("echo", o["run"], s.i, j, s.held(o, j)) for j in o["L"] if j != s.i}

    @step("h", "macs")
    def keep(s, h, macs):
        o = s.mine(s.open, h, "keep")
        s.need(echo_of_the_set_up=all(macs.get(j) == s.mac("echo", o["run"], j, s.i, s.held(o, j)) for j in o["L"] if j != s.i), never_replaced=o["run"] not in s.runs)
        s.runs[o["run"]] = dict(L=o["L"], keys=o["keys"])
        return o["run"]

    def group(s, o, G):
        """The key of a group that holds this party, as the pool o reads it."""
        if len(G) == 2:
            return s.pair(sum(G) - s.i)
        if o["run"] is None:
            return s.sigma(G)
        found = [r["keys"][G] for n, r in reversed(s.runs.items()) if G in r["keys"] and (n == o["run"] or G not in s.runs[o["run"]]["keys"] and not s.holds("this run only"))]
        if not found:
            raise Refused("this run only")
        return found[0]


def keygen(net, make, desc, C):
    """Key generation as an ideal step, after each honest party has taken the description."""
    N, _, _, Tp, kind, _ = desc["row"]
    K, rng, L = {i: make(net, i, i in C) for i in range(1, N + 1)}, net.rng, net.layer
    if not all(x.describe(desc=desc) for x in K.values()):
        return None
    seeds = {} if kind == "teams" else {U: rng.bytes(32) for U in combinations(K, Tp - 1)}
    pieces = [(G, L.piece(rng, G[0])) for G in holders(desc) if G]
    inside = [(G, x) for m, (G, x) in enumerate(pieces) for i in G if i in K and K[i].carries(m, G)]  # a number with no party carries nothing
    pairs, key = {G: rng.bytes(32) for G in combinations(K, 2)}, sum(x for _, x in inside)
    pk, kid = L.public(key, rng), H("kid", desc, rng.bytes(32))
    for i, x in K.items():
        x.store = dict(kid=kid, desc=desc, pk=pk, seeds={U: v for U, v in seeds.items() if i not in U}, pieces=[(G, v) for G, v in pieces if i in G],
                       pair=kind == "teams" and {sum(G) - i: v for G, v in pairs.items() if i in G})
    net.pieces = inside
    return K


def setup(K, names, edit=lambda stage, to, x: x, nonces=None, only=None):
    """One run of the set-up through a coordinator. Gives the name at the first honest party that kept it, or None."""
    kid, who = K[names[0]].store["kid"], only or names
    h = {i: K[i].offer(kid=kid, names=names) for i in who}
    sent = {i: K[i].join(h=h[i], nonces=edit("nonces", i, nonces(h) if nonces else [h[j] for j in names])) or {} for i in who}
    macs = {i: K[i].keys(h=h[i], boxes=edit("boxes", i, {G: x for m in sent.values() for (j, G), x in m.items() if j == i})) or {} for i in who}
    setup.last = sent, macs
    kept = {i: K[i].keep(h=h[i], macs=edit("macs", i, {j: m[i] for j, m in macs.items() if i in m})) for i in who}
    return next((r for i, r in kept.items() if r and not K[i].corrupt), None)


class Coins:
    """The engine as an ideal step on the points that signers hand in. It reads a bit from honest points, which must fit the degree."""

    def __init__(s, net): s.net, s.runs = net, {}
    def start(s, x, o, points): s.runs.setdefault(o["pid"], dict(S=o["S"], deg=o["deg"], pts={}))["pts"][x.i] = points

    def read(s, pid, name):
        r = s.runs[pid]
        order = sorted(r["pts"], key=lambda j: j in s.net.C)
        some = {r["S"].index(j) + 1: r["pts"][j][name] for j in order[:r["deg"] + 1]}
        fits = all(ints(at(TWO, some, r["S"].index(j) + 1)) == ints(r["pts"][j][name]) for j in order if j not in s.net.C)
        return ints(at(TWO, some)) if fits and max(ints(at(TWO, some)), default=0) < 2 else None

    def result(s, pid):
        r = s.runs.get(pid)
        if r and "d" not in r and set(r["S"]) - s.net.C <= set(r["pts"]) and len({tuple(x) for x in r["pts"].values()}) == 1:
            got = {name: s.read(pid, name) for name in next(iter(r["pts"].values()))}
            r["d"] = None
            if None not in got.values():
                r["bits"], number = got, lambda x: sum(v << l for l, v in enumerate(x))
                r["E"] = {n[1:]: number(x) if x else s.net.layer.coin(s.net.rng) for n, x in got.items() if n[0] == "fair"}
                r["d"] = {bk: (E + sum(number(x) for n, x in got.items() if n[:3] == ("rho", *bk))) % 2**s.net.layer.bits for bk, E in r["E"].items()}
        return r and r.get("d")

    def dealt(s, x, o):
        """The engine on dealt bits as an ideal step: uniform bits on uniform polynomials, and the values d, once all honest signers have started."""
        r, n, rng = s.runs[o["pid"]], s.net.layer.bits, s.net.rng
        if not set(o["S"]) - s.net.C <= set(r["pts"]):
            return None
        if "d" not in r:
            r["poly"] = {i: {0: rng.integers(2, size=x.owned(o, i)), **{j: rng.integers(32, size=x.owned(o, i)) for j in range(1, o["deg"] + 1)}} for i in x.provers(o)}
            rho = lambda i, t: sum(int(v) << l for l, v in enumerate(r["poly"][i][0][n * t:n * t + n]))
            r["d"] = {(b, k): (s.net.layer.coin(rng) + sum(rho(i, x.tries(o, i).index((b, k))) for i in o["A"][b])) % 2**n for b, size in enumerate(o["sizes"]) for k in range(size)}
        mine = r["poly"].get(x.i)
        return dict(coin=r["d"], dig=H("dig", o["pid"]), small={i: at(TWO, y, x.x(o)) for i, y in r["poly"].items()}, own=mine and ints(mine[0]), spread=mine and {j: at(TWO, mine, x.x(o, j)) for j in o["S"]})


bare = lambda m: H("last", {k: v for k, v in m.items() if k != "poly"})


@lru_cache(4096)
def piece_of(L, m, n, key, G, label, kind):
    """The piece of a group, a function of its key and the label."""
    y = draw(P, n, key, G, label)
    return vec(m, y if kind == "field" else y % 2 if kind == "bit" else L.mask(y, label[0]))


class Pool(Holder):
    def at(s, o, deals, listed, own, j):
        """The point of j in the first of its own deals."""
        d = deals[0]
        return own if j == s.i else sub(d.m, d.draft(s.key(o), j), vec(d.m, d.parts(listed[0]).get(j, [0] * d.count)))

    def early_at(s, o, j): return (obj(o["lists4"][s.i]["masked"]) + s.at(o, s.pool_deal(o, s.i), o["listed pool"], o["early"], j)) % p
    def small_at(s, o, j): return o["spread"][j]

    def poly(s, o, point):
        """The form with no blind: both check polynomials of a prover, as their values at the first places."""
        return s.lie.get("poly", lambda o, point, x: x)(o, point, [[ints(point(j)[0]) for j in o["S"][:o["e"]]], [int(point(j)[1]) for j in o["S"][:o["deg"]]]])

    def less(s, o, m, first, second):
        if o["blind"]:
            return first, second
        one, two = m["poly"]
        s.need(count_in_a_polynomial=len(one) == o["e"] and len(two) == o["deg"])
        base(s, all(below(y, 3, p) for y in one) and below(two, len(two), 2**255))
        for w, y in zip(lag(TWO, tuple(range(len(two) + 1)), s.x(o))[1:], two):
            second ^= scale(w, y)
        return (first - FK.read(at(p, {0: [0] * 3, **dict(enumerate(one, 1))}, s.x(o)))) % p, second

    def x(s, o, j=None): return o["S"].index(j or s.i) + 1

    def seeded(s, o, sets, m, n, label, kind="field", owner=0, whole=False):
        """The point of a value from the keys of groups, or the value itself at its owner."""
        out = []
        for U in sets:
            if s.i not in U and owner not in U:
                G = tuple(j for j in o["S"] if j not in U)
                y = piece_of(s.L, m, n, s.group(o, G), G, label, kind)
                out.append(y if whole else mul(m, phi(m, tuple(s.x(o, u) for u in U if u in o["S"]), s.x(o)), y))
        return sum(out, vec(m, [0] * n)) if whole and kind == "mask" else total(m, out, n)

    def deal(s, o, m, i, degree, count, label, a=None): return Deal(m, o["S"], i, degree, a or o["a"], count, label)
    def key(s, o): return lambda G: s.group(o, G)

    def take(s, o, deals, root, got):
        """The points of deals that one root binds (T1)."""
        due = [s.i in d.U for d in deals]
        parts = got["parts"] if got else [None] * len(deals)
        s.need(parts_are_due=[q is not None for q in parts] == due, form_of_a_part=lambda: all(below(q, d.count, d.m or 32) for q, d in zip(parts, deals) if q is not None),
               part_under_its_root=lambda: not got or climb([d.label for d in deals], len(o["S"]), s.x(o) - 1, H("part", [d.label for d in deals], s.i, parts), got["path"]) == root)
        out = [d.draft(s.key(o), s.i) if q is None else sub(d.m, d.draft(s.key(o), s.i), vec(d.m, [v if d.m else v & 31 for v in q])) for d, q in zip(deals, parts)]
        return s.lie.get("points", lambda *a: a[-1])(o, deals, out)

    def give(s, o, deals, use):
        """Values, own points, the root and the listings of deals."""
        made = [d.make(s.key(o)) for d in deals]
        listed = s.lie.get(use, lambda o, deals, x: x)(o, deals, [m[0] for m in made])
        return [m[1] for m in made], [m[2] for m in made], bound_deals(deals, [d.parts(x) for d, x in zip(deals, listed)])[0], listed

    @step("kid", "S", "sizes", "run?", "active?", "row?", "lists?", "form?", "rules?")
    def begin(s, kid, S, sizes, run=None, active=None, row=None, lists=None, form=None, rules=None):
        d = s.store["desc"] if s.holds("row from the store") else {**s.store["desc"], **(row or {})}
        d = d if s.holds("no step of another protocol") or rules != "base" else {**d, "T0": len(S)}  # in the base the signers approve
        N, T, f, Tp, kind, F = d["row"]
        base(s, kid == s.store["kid"] and list(S) == sorted(set(S)) and len(S) == T and s.i in S and set(S) <= set(range(1, N + 1)) and 1 <= sum(sizes) <= 64)
        s.need(protocol=s.ours(), no_empty_block=min(sizes) >= 1)
        o = dict(turn="listed", S=S, sizes=sizes, d=d, f=f, e=T - f - 1, deg=(T - 1) // 2, a=d.get("a", 1), dealt=F == "dealt", cover=F == "cover", blocks={}, F=FK if F == "dealt" else FP,
                 blind=d["blind"] if s.holds("form from the row") or form is None else form, named=None, run=None)
        if kind in ("teams", "stock"):
            s.need(active_in_S=set(active) <= set(S), one_in_each_team=len(active) == Tp and all(len(set(t) & set(active)) == 1 for t in d["teams"]))
            o["named"], turns = tuple(sorted(active)), [tuple(sorted(active))]
        elif kind == "triangle":
            six = [tuple(sorted([sorted(x)[t % 2] for x in d["teams"][:-1]] + [j for n, j in enumerate(sorted(d["teams"][-1])) if n != t % 3])) for t in range(6)]
            turns = six if s.holds("workers from the rule") or not active else [active]
        else:
            turns = [tuple(S[(b + n) % T] for n in range(Tp)) for b in range(T if Tp < T else 1)]
        o["A"] = [turns[b % len(turns)] for b in range(len(sizes))]
        every = lambda i: list(combinations([j for j in S if j != i], f))
        o["lists"] = dict(coin=every(0), masks={i: every(i) for i in S}, bits={i: every(i) for i in S})
        if o["cover"]:
            o["lists"] = d["sets"].get(S) if s.holds("lists from the row") else lists or d["sets"].get(S)
            base(s, o["lists"])
        if not (on_seeds(d) if s.holds("source from the row") else run is None):
            if run not in s.runs:
                raise Refused("base")
            s.need(list_holds_S=set(S) <= set(s.runs[run]["L"]))
            o["run"] = run
            [s.group(o, G) for G in family({**d, "sets": {S: o["lists"]}}, S) if s.i in G]
        h = s.fresh()
        s.pools[h] = o
        return h

    def private(s, *name): return np.random.default_rng(num(H("draw", s.i, name, s.fresh())))  # row masks have a stream of their own
    def blocks(s, o, i): return [b for b, A in enumerate(o["A"]) if i in A]
    def provers(s, o): return [i for i in o["S"] if s.blocks(o, i)]
    def tries(s, o, i): return [(b, k) for b in s.blocks(o, i) for k in range(o["sizes"][b])]
    def twins(s, o, i): return s.L.bits * len(s.blocks(o, i))
    def owned(s, o, i): return s.L.bits * len(s.tries(o, i)) + s.twins(o, i) + s.L.tests

    @step("h", "names")
    def listed(s, h, names):
        o = s.mine(s.pools, h, "listed")
        base(s, len(names) == len(o["S"]) and names[s.x(o) - 1] == h)
        o["pid"] = pid = H("pool", s.store["kid"], o["S"], o["sizes"], names, o["named"] if s.holds("active signers in the name") else 0, o["run"] if s.holds("run in the name") else 0)
        every = [(b, k) for b, n in enumerate(o["sizes"]) for k in range(n)]
        if not o["dealt"]:
            pts = {("fair", *bk): s.seeded(o, o["lists"]["coin"], TWO, s.L.fair, ("fair", pid, bk), "bit") for bk in every}
            pts.update({("rho", b, k, i): s.seeded(o, o["lists"]["bits"][i], TWO, s.L.bits, ("bit", pid, b, k, i), "bit", i) for b, k in every for i in o["A"][b]})
            s.net.coins.start(s, o, pts), o.update(turn="roots", dig=pid)
            return {}
        return s.engine(o)

    def engine(s, o):
        s.net.coins.start(s, o, {}), o.update(turn="roots")
        return {}

    def passed(s, o): return s.net.coins.dealt(s, o)

    def share(s, A):
        whole = s.store["desc"]["row"][4] in ("teams", "stock")
        return sum(v if whole else v * inv(s.L.q, len(set(G) & set(A))) % s.L.q for G, v in s.store["pieces"])

    def rest(s, A): return s.share(A)

    def block_deals(s, o, i, b):
        keeper, n = o["blind"] and i in o["A"][b][:o["f"] + 1], s.L.later + s.L.rows + 3 * (2 * s.L.depth + 1)
        name = (o["pid"], "block", b)
        return [s.deal(o, p, i, o["e"], n, name)] + keeper * [s.deal(o, p, i, o["f"], 3, (name, "blind")), s.deal(o, TWO, i, len(o["S"]) - 1 - o["deg"], 51, (name, "blind"))]

    def pool_deal(s, o, i): return [s.deal(o, p, i, o["e"], s.L.nk + s.twins(o, i) + s.L.tests, (o["pid"], "pool"))]
    def sets(s, o, i): return sorted({o["A"][b] for b in s.blocks(o, i)})
    def masks(s, o, i, n, label, kind="mask", whole=False): return s.seeded(o, o["lists"]["masks"][i], P, n, label, kind, i, whole)

    @step("h")
    def roots(s, h):
        o = s.mine(s.pools, h, "roots")
        o.update(s.passed(o) or dict(coin=None) if o["dealt"] else dict(coin=s.net.coins.result(o["pid"])))
        if not o["coin"]:
            raise Refused("base")
        L, pid, out = s.L, o["pid"], dict(roots={}, kappa={})
        o["aux"] = {A: s.lie.get("kappa", lambda x: x)(L.shape(s.rest(A))) for A in s.sets(o, s.i)}
        for b in range(len(o["sizes"])):
            o["blocks"][b] = t = dict(turn="commit" if s.i in o["A"][b] else "idle")
            if s.i in o["A"][b]:
                t["tries"] = [s.lie.get("direction", lambda x: x)(L.draw(s.rng)) for _ in range(o["sizes"][b])]
                if o["dealt"]:
                    t["values"], t["points"], t["root"], t["listing"] = s.give(o, s.block_deals(o, s.i, b), "block")
                    s.lie.get("dealt", lambda *a: 0)(o, b, t)
                    t["leaves"] = [(s.fresh(), ints((obj(st["x"]) - t["values"][0][:L.early]) % p)) for st in t["tries"]]
                else:
                    t["leaves"] = [(s.fresh(), ints(obj(st["x"]) + s.masks(o, s.i, L.early, ("early", pid, b, s.i), whole=True))) for st in t["tries"]]
                top, t["paths"] = tree((pid, b, s.i), [H("leaf", pid, b, k, s.i, x) for k, x in enumerate(t["leaves"])])
                out["roots"][b] = H("both", top, t["root"]) if o["dealt"] else top
        if o["dealt"]:
            o["s"] = s.fresh()
            out, listed = dict(roots=out["roots"], com=H("com", pid, s.i, o["s"])), None
            for aux in o["aux"].values():
                o["twin"] = s.lie.get("twins", lambda x: x)(o["own"][-s.twins(o, s.i) - L.tests:])
                (v,), (o["early"],), out["root"], listed = s.give(o, s.pool_deal(o, s.i), "pool")
                out["masked"], o["listed pool"] = ints((obj(aux["kappa"] + o["twin"]) - v) % p), listed
            o.update(turn="toss", sent=out)
            return dict(out, listing=listed)
        out["kappa"] = {A: ints(obj(aux["kappa"]) + s.masks(o, s.i, L.nk, ("kappa", pid, A, s.i), whole=True)) for A, aux in o["aux"].items()}
        o.update(turn="toss", sent=out)
        return out

    def fits(s, o, i, v, n, room=None):
        room = len(o["lists"]["masks"][i]) * STEP + 2**20 if room is None or s.holds("lengths from the row") else room
        return s.L.fits(v, n, len(o["lists"]["masks"][i]), room)

    @step("h", "lists", "parts?")
    def toss(s, h, lists, parts=None):
        o = s.mine(s.pools, h, "toss")
        base(s, sorted(lists) == list(o["S"]) and all(sorted(m["roots"]) == s.blocks(o, i) for i, m in lists.items()))
        o.update(lists4=lists, lst=H("list", o["pid"], lists))
        if not o["dealt"]:
            base(s, lists[s.i] == o["sent"] and all(sorted(m["kappa"]) == s.sets(o, i) and all(s.fits(o, i, v, s.L.nk) for v in m["kappa"].values()) for i, m in lists.items()))
            o.update(turn="ready", tau=int(s.seeded(o, o["lists"]["coin"], P, 1, ("toss", o["lst"]))[0]))
            return o["tau"]
        s.need(own_entry_in_the_toss=lists[s.i] == o["sent"], form_of_entries=all(below(lists[i]["masked"], s.pool_deal(o, i)[0].count, p) for i in s.provers(o)))
        o["kept"] = {i: (obj(lists[i]["masked"]) + (o["early"] if i == s.i else s.take(o, s.pool_deal(o, i), lists[i]["root"], parts.get(i))[0])) % p for i in s.provers(o)}
        o["turn"] = "opened"
        return o["s"]

    @step("h", "line")
    def ready(s, h, line):
        o = s.mine(s.pools, h, "ready")
        s.need(count_of_coefficients=len(line) == o["deg"] + 1)
        base(s, below(line, len(line), P) and value(P, line, s.x(o)) == o["tau"])
        o.update(tr=H("turn", o["lst"], o["dig"], o["coin"], line), turn="ready pool", line=line)
        return True

    def link_deal(s, o, i, count):
        return [s.deal(o, p, i, o["e"], count + s.L.rows + 3 * (2 * levels(s.twins(o, i) + s.L.tests + count) + 1), (o["pid"], "link"))]

    def tests(s, o, i, n):
        m = s.twins(o, i)
        return np.unpackbits(np.frombuffer(flow(n * m, "tests", o["toss"], i), np.uint8))[:n * m].reshape(n, m).astype(np.int64)

    def link_point(s, o, i, m, early, late, prove=False):
        L, n = s.L, len(m["parity"])
        c, t = len(m["halves"]), s.twins(o, i)
        h = H("rows", H("link", o["toss"], i, m["parity"], m["halves"], m["root"]), m["rows"])
        R, h, fm = signs(h, len(m["z"]), L.nk), H("second", h, m["z"]), late[c + L.rows:].reshape(3, -1)
        x, y = np.concatenate([early[L.nk:L.nk + t + n], (obj(m["halves"]) + late[:c]) % p]), (obj(m["rows"]) + late[c:c + len(m["rows"])]) % p
        return fold(FK, *link_claim(x, early[:L.nk], y[:len(m["z"])], fm[:, -1:], s.tests(o, i, n), m["parity"], h, R, obj(m["z"])), h, fm, None if prove else m["fold"])

    @step("h", "opened")
    def opened(s, h, opened):
        o = s.mine(s.pools, h, "opened")
        s.need(each_opening=sorted(opened) == list(o["S"]) and all(H("com", o["pid"], j, x) == o["lists4"][j]["com"] for j, x in opened.items()))
        o.update(toss=H("turn", o["lst"], o["dig"] if s.holds("digest in the toss") else 0, o["coin"], opened), turn="link", sent={})
        if not s.blocks(o, s.i):
            return {}
        L, t, kappa = s.L, s.twins(o, s.i), next(iter(o["aux"].values()))["kappa"]
        n, hb = s.lie.get("tests", L.tests), s.lie.get("halves", ((t + 1) // 2).bit_length())
        R, other = s.tests(o, s.i, n), o["own"][-t - L.tests:]
        sums = obj(o["twin"][t:t + n]) + R.astype(object) @ obj(o["twin"][:t])
        parity = s.lie.get("parity", lambda sums, x: x)(sums, ints((obj(other[t:t + n]) + R.astype(object) @ obj(other[:t])) % 2))
        half = (sums - obj(parity)) * inv(p, 2) % p
        deals = s.link_deal(o, s.i, n * hb)
        (v,), (o["late"],), root, listed = s.give(o, deals, "link")
        o["link masks"] = v
        m = dict(parity=parity, halves=ints((obj(y >> u & 1 for y in half for u in range(hb)) - v[:n * hb]) % p), root=root)
        _, m["rows"], _, _, m["z"] = short_rows(obj(kappa), v[n * hb:n * hb + L.rows], H("link", o["toss"], s.i, parity, m["halves"], root), L.bk, s.private(9, o["pid"]), L.rows)
        m["z"] = s.lie.get("sums", lambda x: x)(m["z"])
        m["fold"] = s.link_point(o, s.i, m, obj(kappa + o["twin"]), v, True)
        if not o["blind"]:
            m["poly"] = s.poly(o, lambda j: (s.link_point(o, s.i, m, s.early_at(o, j), s.at(o, deals, listed, o["late"], j)), combine([big(bare(m), s.i, u) for u in range(n)],
                               np.bitwise_xor.reduce(R.astype(np.uint8) * s.small_at(o, j)[-t - L.tests:][:t], axis=1) ^ s.small_at(o, j)[-L.tests:][:n] ^ vec(TWO, parity))))
        o["sent"] = m
        return dict(m, listing=listed)

    @step("h", "links", "parts")
    def link(s, h, links, parts):
        o = s.mine(s.pools, h, "link")
        L, tr = s.L, H("linked", o["toss"], links)
        s.need(one_link_each=sorted(links) == s.provers(o), own_link=links.get(s.i, {}) == o["sent"])
        o["pool"], o["pool2"] = 0 * FK.one, 0
        for i, m in links.items():
            t, c = s.twins(o, i), len(m["halves"])
            s.need(count_of_tests=len(m["parity"]) == L.tests, count_of_halves=c == L.tests * ((t + 1) // 2).bit_length(), parities_are_bits=below(m["parity"], len(m["parity"]), 2),
                   form_of_entries=below(m["halves"], c, p) and below(m["rows"], L.rows, p) and folded(FK, m["fold"], levels(t + L.tests + c)),
                   count_of_rows_on_kappa=len(m["z"]) == L.rows, bound_of_rows_on_kappa=all(abs(z) <= 23 * L.bk for z in m["z"]))
            late = o["late"] if i == s.i else s.take(o, s.link_deal(o, i, c), m["root"], parts.get(i))[0]
            n, y = len(m["parity"]), o["small"][i][-t - L.tests:]
            first = s.link_point(o, i, m, o["kept"][i], late)
            sums = np.bitwise_xor.reduce(s.tests(o, i, n).astype(np.uint8) * y[:t], axis=1) ^ y[t:t + n] ^ vec(TWO, [v & 31 for v in m["parity"]])
            first, second = s.less(o, m, first, combine([big(tr if o["blind"] else bare(m), i, u) for u in range(n)], sums))
            o["pool"], o["pool2"] = (o["pool"] + FK.mul(FK.coins(1, tr, i), first)) % p, o["pool2"] ^ big_mul(big(tr, i), second)
        o.update(tr=tr, turn="ready pool")
        return True


class Signer(Pool):
    def block(s, h, b, turn):
        o = s.pools.get(h)
        base(s, o and o["turn"] == "ready pool")
        return o, s.mine(o["blocks"], b, turn)

    def pad(s, o, b, i, sd):
        return H("cm", o["pid"], b, i, sd), draw(P, o["sizes"][b] * (1536 if s.L.nk > 1 else 1), "pad", o["pid"], b, i, sd) % s.L.cells

    @step("h", "b")
    def commit(s, h, b):
        o, t = s.block(h, b, "commit")
        t["rot"] = [s.L.twist(o.get("toss", o["tr"]), b, k, s.i) for k in range(o["sizes"][b])]
        cells = np.concatenate([s.L.commit(s.store["pk"], o["aux"][o["A"][b]], st, r, s.rng) for st, r in zip(t["tries"], t["rot"])])
        t.update(sd=s.fresh(), turn="reveal")
        t["cm"], pad = s.pad(o, b, s.i, t["sd"])
        return dict(cm=t["cm"], cells=ints((cells + pad) % s.L.cells))

    def content(s, o, b, V, mu, cms, digest):
        s.need(count_of_approvers=len(V) == o["d"]["T0"], distinct_approvers=len(set(V)) == len(V), approvers_are_holders=all(1 <= j <= o["d"]["row"][0] for j in V))
        base(s, sorted(cms) == sorted(o["A"][b]))
        return H("content", o["tr"], b, mu, cms, digest, V if s.holds("approvers in the content") else 0)

    def approval(s, j, i, mu):
        return H(s.pair(i + j - s.i), "approval", s.store["kid"], mu if s.holds("message in the approval key") else 0, (j, i) if s.holds("ends in the approval key") else 0)

    @step("h", "b", "V", "cms", "sum", "text?", "mu?", "role?")
    def reveal(s, h, b, V, cms, sum, text=None, mu=None, role=None):
        o = s.pools.get(h)
        active = bool(o) and s.i in o["A"][b]
        o, t = s.block(h, b, "reveal" if active else "idle")
        if s.i in V if s.holds("role from the approvers") or role is None else role:
            base(s, (s.store["kid"], o["S"], text) in s.approved)
            s.need(short_context=len(text[0]) < 256)
            mu = s.L.mu(s.store["pk"], *text)
        else:
            base(s, active and isinstance(mu, bytes))
        t["ct"] = ct = s.content(o, b, V, mu, cms, H("sum", o["pid"], b, sum) if active else sum)
        gate = lambda j, i: H(s.pair(i + j - s.i), "gate", ct, j, i)
        if not active:
            t["turn"] = "answer"
            return {i: gate(s.i, i) for i in o["A"][b][:o["f"] + 1]}
        base(s, cms[s.i] == t["cm"])
        t.update(turn="score", mu=mu, cms=cms, sum=sum)
        out = t["sd"]
        for j in sorted(set(V) - set(o["A"][b])) if s.i in o["A"][b][:o["f"] + 1] and not s.corrupt else ():
            if j in o["S"] or s.holds("covers for approvers outside"):
                out = xor(out, H("cover", ct, j, s.i, gate(j, s.i) if j in o["S"] else s.approval(j, s.i, mu)))
        return out

    @step("kid", "to", "text")
    def approve(s, kid, to, text):
        base(s, kid == s.store["kid"] and (kid, "outside", text) in s.approved)
        s.need(protocol=s.ours(), short_context=len(text[0]) < 256, receivers_are_other_holders=all(1 <= i <= s.store["desc"]["row"][0] and i != s.i for i in to))
        return {i: s.approval(s.i, i, s.L.mu(s.store["pk"], *text)) for i in to if i != s.i}

    @step("h", "b", "sds")
    def score(s, h, b, sds):
        o, t = s.block(h, b, "score")
        pads = {i: s.pad(o, b, i, sds.get(i)) for i in o["A"][b]}
        base(s, all(pads[i][0] == t["cms"][i] for i in pads))
        cells = ((obj(t["sum"]) - sum(x for _, x in pads.values())) % s.L.cells).reshape(o["sizes"][b], -1)
        t["picks"] = [s.L.pick(s.store["pk"], t["mu"], c, len(pads))[0] for c in cells]
        t["n"] = [s.L.score(o["aux"][o["A"][b]], st, r, c, s.rng) for st, r, c in zip(t["tries"], t["rot"], t["picks"])]
        t["o"] = [(n + o["dealt"] * 2**(s.L.bits - 1) - sum(y << l for l, y in enumerate(s.rho(o, b, k)))) % 2**s.L.bits for k, n in enumerate(t["n"])]
        t["turn"] = "prove"
        return t["o"]

    def sums(s, o, b, k, i, whole=False): return s.seeded(o, o["lists"]["bits"][i], P, s.L.bits, ("bit", o["pid"], b, k, i), "bit", i, whole)
    def place(s, o, i, b, k): return s.L.bits * s.tries(o, i).index((b, k)), s.L.bits * s.blocks(o, i).index(b)

    def rho(s, o, b, k):
        return o["own"][s.place(o, s.i, b, k)[0]:][:s.L.bits] if o["dealt"] else ints(s.sums(o, b, k, s.i, True) % 2)

    def window(s, o, b, k, scores):
        base(s, k in range(o["sizes"][b]) and sorted(scores) == sorted(o["A"][b]) and below(list(scores.values()), len(scores), 2**s.L.bits))
        low, high = o["d"]["window"]
        base(s, low <= (o["coin"][b, k] + sum(scores.values()) - o["dealt"] * len(scores) * 2**(s.L.bits - 1)) % 2**s.L.bits < high)

    def cover_deals(s, o, i, b, ct, k): return [s.deal(o, P, i, d, 1, (o["pid"], use, b, ct, k), 1) for use, d in (("blind", o["f"]), ("zero", o["e"]))]

    def point(s, o, b, k, i, ct, c, score, m, masks, prove=None):
        """The point of the check value of i's proof m, or at the prover the folding."""
        L, F, leaf = s.L, o["F"], m["leaf"][1]
        pub = dict(rot=L.twist(o.get("toss", o["tr"]), b, k, i), ct=c, o=score, chi=m.get("chi"))
        h = H("first", o["pid"], b, i, ct, k, c, score, leaf, m["late"], m.get("chi"))
        if o["dealt"]:
            kept, n, at_ = prove or o["kept"][i], L.later, L.nk + s.place(o, i, b, k)[1]
            h = H("rows", h, m["rows"])
            R, h, fm = signs(h, len(m["z"]), L.short), H("second", h, m["z"]), masks[n + L.rows:].reshape(3, -1)
            x = (obj(leaf + m["late"] + m["rows"]) + masks[:n + len(m["rows"])]) % p
            return fold(F, *L.claim(F, x, obj(kept[:L.nk]), obj(kept[at_:at_ + L.bits]), fm[:, -1:], pub, h, R, m["z"]), h, fm, None if prove else m["fold"])
        w, A = bool(prove), o["A"][b]
        x = obj(leaf + m["late"]) - np.concatenate([s.masks(o, i, L.early, ("early", o["pid"], b, i), whole=w), s.masks(o, i, L.late, ("late", ct, k, i), whole=w)])
        fm = s.masks(o, i, 2 * L.levels + 1, ("fold", ct, k, i), "field", w).reshape(1, -1)
        kappa = obj(o["lists4"][i]["kappa"][A]) - s.masks(o, i, L.nk, ("kappa", o["pid"], A, i), whole=w)
        return fold(F, *L.claim(F, x % P, kappa % P, s.sums(o, b, k, i, w), fm[:, -1:], pub, h), h, fm, None if prove else m["fold"])

    def second(s, o, b, k, i, m, y, label):
        one, two = s.place(o, i, b, k)
        n, t = s.L.bits, s.L.bits * len(s.tries(o, i))
        return combine([big(label, i, l) for l in range(n)], y[one:one + n] ^ y[t + two:t + two + n] ^ vec(TWO, [v & 31 for v in m["chi"]]))

    @step("h", "b", "k", "scores")
    def prove(s, h, b, k, scores):
        o, t = s.block(h, b, "prove")
        s.window(o, b, k, scores)
        base(s, scores[s.i] == t["o"][k])
        L, A, c, rho, out = s.L, o["A"][b], t["picks"][k], s.rho(o, b, k), {}
        aux, st, m = o["aux"][A], t["tries"][k], dict(leaf=t["leaves"][k], path=t["paths"][k])
        if o["dealt"]:
            two = s.place(o, s.i, b, k)[1]
            twin, other = o["twin"][two:two + L.bits], o["own"][-s.twins(o, s.i) - L.tests:][two:two + L.bits]
            m["chi"] = s.lie.get("chi", lambda x: x)([u ^ v for u, v in zip(rho, other)])
            held = sum(u + v - 2 * u * v << l for l, (u, v) in enumerate(zip(twin, m["chi"])))
            v = s.lie.get("masks", lambda o, t: t["values"][0])(o, t)
            st = dict(st, x=ints(D.centred((obj(m["leaf"][1]) + v[:L.early]) % p)))
            n = s.lie.get("n", t["n"][k])
            late = L.entries(p, aux, st, t["rot"][k], c, n, (scores[s.i] + held - n - 2**(L.bits - 1)) >> L.bits, s.rng)
            m.update(root=t["root"], late=ints((obj(late) - v[L.early:L.later]) % p))
            short = D.centred((obj(st["x"] + late)[:L.short] - L.centre) % p)
            _, m["rows"], _, _, m["z"] = short_rows(short, v[L.later:L.later + L.rows], H("first", o["pid"], b, s.i, t["ct"], k, c, scores[s.i], m["leaf"][1], m["late"], m["chi"]), L.b0, s.private(8, o["pid"], b), L.rows)
            m["z"] = m["z"][:s.lie.get("rows")]
            m["fold"] = s.point(o, b, k, s.i, t["ct"], c, scores[s.i], m, v, aux["kappa"] + o["twin"])
            if not o["blind"]:
                mine = lambda j: {**o, "kept": {s.i: s.early_at(o, j)}}
                m["poly"] = s.poly(o, lambda j: (s.point(mine(j), b, k, s.i, t["ct"], c, scores[s.i], m, s.at(o, s.block_deals(o, s.i, b), t["listing"], t["points"][0], j)),
                                                 s.second(o, b, k, s.i, m, s.small_at(o, j), bare(m))))
            out = t["listing"]
        else:
            gap = scores[s.i] + sum(y << l for l, y in enumerate(rho)) - t["n"][k]
            late = L.entries(P, aux, st, t["rot"][k], c, t["n"][k], gap >> L.bits if gap % 2**L.bits == 0 or "carry" not in s.lie else gap * inv(P, 2**L.bits) % P, s.rng)
            m["late"] = ints(obj(late + ints(s.sums(o, b, k, s.i, True) // 2)) + s.masks(o, s.i, L.late, ("late", t["ct"], k, s.i), whole=True))
            m["fold"] = s.point(o, b, k, s.i, t["ct"], c, scores[s.i], m, None, True)
            if o["cover"] and s.i in A[:o["f"] + 1]:
                v, t["points"], m["root"], out = s.give(o, s.cover_deals(o, s.i, b, t["ct"], k), "blind")
                m["zero"] = int(v[1][0])
        t.update(turn="answer", k=k, c=c, score=scores[s.i], sent=m)
        return dict(m, listing=out)

    def zero(s, o, among, make, m):
        out = 0
        for j in among:
            if j != s.i:
                y = make(s.pair(j))
                out = out ^ y if not m else out + y if s.i < j else out - y
        return out

    @step("h", "b", "k", "c", "scores", "proofs", "parts?", "helper?", "room?", "tr?")
    def answer(s, h, b, k, c, scores, proofs, parts=None, helper=None, room=None, tr=None):
        o = s.pools.get(h)
        if helper:
            s.need(helpers_lie_outside_V=s.i not in helper["V"])
            if o and not s.holds("a helper is idle and unbound"):
                o["blocks"][b]["turn"] = "idle"
            o, t = s.block(h, b, "idle")
            ct = s.content(o if tr is None or s.holds("content on the own toss") else {**o, "tr": tr}, b, **helper)
        else:
            o, t = s.block(h, b, "answer")
            ct = t["ct"]
        L, F, A, parts, x = s.L, o["F"], o["A"][b], parts or {}, s.x(o)
        keepers = A[:o["f"] + 1]
        s.window(o, b, k, scores)
        base(s, sorted(proofs) == sorted(A))
        if "sent" in t and not helper:
            own = lambda m: {a: v for a, v in m.items() if a not in ("root", "zero")}
            base(s, (k, c, scores[s.i], own(proofs[s.i])) == (t["k"], t["c"], t["score"], own(t["sent"])))
            s.need(own_deals_in_the_view=proofs[s.i] == t["sent"])
        vw = H("view", ct, k, c, scores, proofs if s.holds("polynomials in the view") else {i: bare(m) for i, m in proofs.items()})
        delta, second, blind = (F.mul(F.coins(1, vw, 0), o["pool"]), big_mul(big(vw, 0), o["pool2"]), {}) if o["dealt"] else (0, 0, {})
        for i, m in proofs.items():
            top = climb((o["pid"], b, i), o["sizes"][b], k, H("leaf", o["pid"], b, k, i, m["leaf"]), m["path"])
            if o["dealt"]:
                s.need(deals_under_the_root_of_the_block=H("both", top, m["root"]) == o["lists4"][i]["roots"][b], chi_are_bits=below(m["chi"], L.bits, 2), count_of_rows=len(m["z"]) == L.rows,
                       form_of_entries=below(m["leaf"][1], L.early, p) and below(m["late"], L.later - L.early, p) and below(m["rows"], L.rows, p) and folded(F, m["fold"], L.depth),
                       bound_of_rows=all(abs(z) <= 23 * L.b0 for z in m["z"]))
                got = t["points"] if i == s.i and "sent" in t else s.take(o, s.block_deals(o, i, b), m["root"], parts.get(i))
                one, two = s.less(o, m, s.point(o, b, k, i, ct, c, scores[i], m, got[0]), s.second(o, b, k, i, m, o["small"][i], vw if o["blind"] else bare(m)))
                second, blind[i] = second ^ big_mul(big(vw, i), two), got[1:]
            else:
                base(s, "chi" not in m and top == o["lists4"][i]["roots"][b] and s.fits(o, i, m["leaf"][1], L.early) and s.fits(o, i, m["late"], L.late, room) and folded(F, m["fold"], L.levels))
                one = s.point(o, b, k, i, ct, c, scores[i], m, None)
                if o["cover"] and i in keepers:
                    s.need(one_zero_for_each_keeper="zero" in m)
                    got = t["points"] if i == s.i and "sent" in t else s.take(o, s.cover_deals(o, i, b, ct, k), m["root"], parts.get(i))
                    blind[i] = got[:1]
                    delta = delta + F.coins(1, vw, i, "zero") * (got[1][0] - m["zero"]) if "zero" in m else delta
            delta = (delta + F.mul(F.coins(1, vw, i), one)) % F.m
        weight, small, out = lag(F.m, tuple(range(1, len(o["S"]) + 1)), 0)[x - 1], lag(TWO, tuple(range(1, len(o["S"]) + 1)), 0)[x - 1], dict(keys={}, vw=vw)
        part = lambda i, j: (F.coins(1, s.pair(i + j - s.i), "key", vw, i, j), big(s.pair(i + j - s.i), "key", vw, i, j) if o["dealt"] else 0) if i != j else (0, 0)
        every = lambda use, i, w=False: s.seeded(o, o["lists"]["coin"], P, 1, (use, vw, i), "field", i * (use == "key"), w).reshape(1, 1)
        for i in keepers:
            if not o["dealt"] and not o["cover"]:
                one, two = weight * (every("key", i) + every("blind", i) * delta), 0
            elif o["blind"]:
                one, two = part(i, s.i)[0] + weight * F.mul(F.read(blind[i][0]), delta), o["dealt"] and part(i, s.i)[1] ^ scale(small, big_mul(wide(blind[i][1]), second))
            else:
                one, two = part(i, s.i) if not s.keeps("fresh bytes at a failed point") or not any(ints(delta)) and not second else (F.coins(1, s.fresh()), big(s.fresh()))
            out["keys"][i] = [ints((one + s.zero(o, o["S"], lambda y: F.coins(1, y, "pad", vw, i), 1)) % F.m), int(two) ^ s.zero(o, o["S"], lambda y: big(y, "pad", vw, i), 0)]
        if "sent" in t and not helper:
            z = L.respond(t["tries"][k], c, s.share(A)) + s.zero(o, A, lambda y: draw(L.q, L.width, y, "mask", vw), 1)
            if s.i in keepers and not s.corrupt:
                others = [part(s.i, j) for j in o["S"]]
                key = [ints(sum(y[0] for y in others) % F.m), int(np.bitwise_xor.reduce(obj(y[1] for y in others)))] if o["dealt"] or o["cover"] else [ints(every("key", s.i, True)), 0]
                z = z + draw(L.q, L.width, "lock", vw, s.i, key)
            out["z"] = ints(z % L.q)
        return out


class Run:
    """The coordinator of one pool. edit(stage, receiver, message) changes what it sends. It reads of a party only names and sizes that are public."""

    def __init__(r, K, S, sizes, edit=None, **more):
        r.K, r.S, r.sizes, r.edit, r.got, r.kid, r.net = K, S, sizes, edit or (lambda stage, to, m: m), {}, K[1].store["kid"], K[1].net
        r.L, r.h = r.net.layer, {}
        r.h = r.ask("begin", S, lambda i: dict(kid=r.kid, S=S, sizes=sizes, **more), False)

    def ask(r, stage, who, make, handle=True):
        out = {}
        for i in who:
            m = r.edit(stage, i, {**make(i), **({"h": r.h.get(i)} if handle else {})})
            y = getattr(r.K[i], stage)(**m) if m is not None else None
            if y is not None:
                out[i] = y
        r.got[stage] = out
        return out

    def o(r, i): return r.K[i].pools[r.h[i]]
    def word(r, i, text): return r.kid, r.S if i in r.S else "outside", text

    def split(r, sent, deals):
        """Messages less their listings, and for each receiver its parts with paths."""
        lists, parts = {i: {a: v for a, v in m.items() if a != "listing"} for i, m in sent.items() if m}, {j: {} for j in r.S}
        for i, m in sent.items():
            if m.get("listing"):
                ds = deals(r.K[i], r.o(i), i)
                for j, y in bound_deals(ds, [d.parts(x) for d, x in zip(ds, m["listing"])])[1].items():
                    parts[j][i] = y
        return lists, parts

    def engine(r, sent): return True

    def pool(r):
        S, every = r.S, lambda out: len(out) == len(r.S)
        if not every(r.h) or not every(sent := r.ask("listed", S, lambda i: dict(names=[r.h[j] for j in S]))):
            return False
        dealt = r.o(S[0])["dealt"]
        if dealt and not r.engine(sent) or not every(sent := r.ask("roots", S, lambda i: {})):
            return False
        lists, parts = r.split(sent, lambda x, o, i: x.pool_deal(o, i))
        if not every(sent := r.ask("toss", S, lambda i: dict(lists=lists, **({"parts": parts[i]} if dealt else {})))):
            return False
        if not dealt:
            line = coefficients(P, {n + 1: sent[j] for n, j in enumerate(S[:r.o(S[0])["deg"] + 1])})
            return every(r.ask("ready", S, lambda i: dict(line=line)))
        if not every(sent := r.ask("opened", S, lambda i: dict(opened=sent))):
            return False
        lists, parts = r.split(sent, lambda x, o, i: x.link_deal(o, i, len(sent[i]["halves"])))
        return every(r.ask("link", S, lambda i: dict(links=lists, parts=parts[i])))

    def scores(r, b, V, text, keys=None):
        """Commit, Reveal and Score. Gives the scores of all attempts."""
        K, L, o = r.K, r.L, r.o(r.S[0])
        A, pk = o["A"][b], K[1].store["pk"]
        r.A, r.V, r.mu, r.text = A, V, L.mu(pk, *text), text
        if len(com := r.ask("commit", A, lambda i: dict(b=b))) < len(A):
            return None
        r.cms, r.sum = {i: m["cm"] for i, m in com.items()}, ints(sum(obj(m["cells"]) for m in com.values()) % L.cells)
        r.digest = H("sum", o["pid"], b, r.sum)
        sent = r.ask("reveal", [i for i in r.S if i in A or i in V], lambda i: dict(b=b, V=V, cms=r.cms, sum=r.sum if i in A else r.digest, **({"text": text} if i in V else {"mu": r.mu})))
        keepers, sds = A[:o["f"] + 1], {}
        gates = {**r.ask("approve", [j for j in V if j not in r.S and j in K], lambda j: dict(kid=r.kid, to=keepers, text=text), False), **{j: m for j, m in sent.items() if j not in A}, **(keys or {})}
        for i in set(A) & set(sent):
            sds[i] = sent[i]
            for j in set(gates) & set(V) - set(A) if i in keepers and i not in r.net.C else ():
                sds[i] = xor(sds[i], H("cover", r.o(i)["blocks"][b]["ct"], j, i, gates[j].get(i)))
        if len(got := r.ask("score", A, lambda i: dict(b=b, sds=sds))) < len(A):
            return None
        cells = (obj(r.sum) - sum(K[i].pad(o, b, i, sds[i])[1] for i in A)) % L.cells
        r.picks = [L.pick(pk, r.mu, c, len(A)) for c in cells.reshape(r.sizes[b], -1)]
        return [{i: got[i][k] for i in A} for k in range(r.sizes[b])]

    def total(r, b, k, scores): return (r.o(r.S[0])["coin"][b, k] + sum(scores.values()) - r.o(r.S[0])["dealt"] * len(scores) * 2**(r.L.bits - 1)) % 2**r.L.bits

    def call(r, b, k, scores):
        """Prove and Answer. Gives the sum of the responses less the locks as a signature, if it meets the key, or the image of the shares at work."""
        A, L, o, c = r.A, r.L, r.o(r.S[0]), r.picks[k][0]
        if len(sent := r.ask("prove", A, lambda i: dict(b=b, k=k, scores=scores))) < len(A):
            return None
        proofs, parts = r.split(sent, lambda x, o, i: x.block_deals(o, i, b) if o["dealt"] else x.cover_deals(o, i, b, o["blocks"][b]["ct"], k))
        helper = lambda i: {} if i in A or i in r.V else dict(helper=dict(V=r.V, mu=r.mu, cms=r.cms, digest=r.digest))
        if len(got := r.ask("answer", r.S, lambda i: dict(b=b, k=k, c=c, scores=scores, proofs=proofs, parts=parts[i], **helper(i)))) < len(r.S):
            return None
        r.sums = {i: [ints(sum(obj(m["keys"][i][0]) for m in got.values()) % o["F"].m), int(np.bitwise_xor.reduce(obj(m["keys"][i][1] for m in got.values())))] for i in A[:o["f"] + 1]}
        if any("z" not in got[i] for i in A):
            return None
        z = (sum(obj(got[i]["z"]) for i in A) - sum(draw(L.q, L.width, "lock", got[A[0]]["vw"], i, key) for i, key in r.sums.items() if i not in r.net.C)) % L.q
        return L.combine(r.pk if hasattr(r, "pk") else r.K[1].store["pk"], r.picks[k], z)

    def sign(r, V, text, keys=None):
        """Blocks in turn, until one signs."""
        low, high = r.o(r.S[0])["d"]["window"]
        for b in range(len(r.sizes)):
            for k, scores in enumerate(r.scores(b, V, text, keys) or ()):
                if low <= r.total(b, k, scores) < high:
                    if sig := r.call(b, k, scores):
                        return sig
                    break
