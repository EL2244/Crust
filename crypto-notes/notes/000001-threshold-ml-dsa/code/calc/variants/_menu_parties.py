"""Parties for glaze_menu_toy.py: a menu of rows on one key with chained seeds, and sessions on a lasting store (proofs/glaze-menu.md).

Key generation is that of _group_keys_parties.py on the chain of earned_nearer_larger_groups_toy.py. Hashes, the KEM, signatures, the set-up of the engine key, coins, tags, digit tests
and proofs of scores are ideal, and the engine gives true coins to a set of any size. A false claim or proof fails the digit test of each verifier that tests it, and marks its sender.
At 4 of 6 and 5 of 8 values are linear forms with numbers, scores and picks are hashes, and one release shows the mean of many. There the key check bounds the true length of a rest.
It also asks that the variance of a rest lies from 0.6 to 1.15 times the v of its row, which is about what the floor at a half and KeyCheck pass at full size. Round 1 tests no cap on runs.
The world names each event that the proof excludes, and solves for the key from the view. No party reads it.
"""
import earned_nearer_larger_groups_toy as chain
import _group_keys_parties as base
from _earned_larger_groups import dealer as dealer_of, out_of
from _group_keys_parties import *

OURS, OTHER, PS = 9, 8, 2**31 - 1      # the version of this file, that of another file, and the modulus of scores
num = lambda *a: int.from_bytes(H(*a)[:8], "little")
ring = lambda order, i, count: [order[(order.index(i) - d) % len(order)] for d in range(1, count + 1)]


@cache
def family(N, h):
    """All groups, and those that each dealer sends to each receiver."""
    every, sent = [G for z in range(2, h + 1) for G in combinations(range(N), z)], {}
    for G in every:
        sent.setdefault((dealer_of(G, N), out_of(G, N)), []).append(G)
    return every, sent


class Small(Forms):
    """Rows on 4 of 6 and 5 of 8. Row 28 stands in no menu, and the menus 1 and 9 are faulty. The squared length of a rest may reach ten times its mean, or twice on rows 25 and 26."""

    big = PRIME
    line = lambda cls, size, level, v, room=10, scale=1: dict(cls=cls, size=size, level=level, width=6, K=2, v=v, room=room, scale=scale)
    code = {21: line((4, 6, 3), 4, 9, 1.61), 22: line((4, 6, 3), 5, 7, 0.775), 23: line((4, 6, 3), 6, 5, 0.489), 24: line((4, 6, 3), 4, 9, 1.61, 10, 2), 25: line((4, 6, 3), 5, 7, 0.775, 2),
            26: line((4, 6, 3), 4, 9, 1.61, 2), 28: line((4, 6, 3), 4, 1, 1.61), 29: line((4, 6, 3), 3, 9, 2.75),
            31: line((5, 8, 4), 5, 9, 1.78), 32: line((5, 8, 4), 6, 7, 0.96), 33: line((5, 8, 4), 8, 5, 0.417)}
    menus = {1: (21, 22, 23, 24), 2: (21,), 3: (21, 22, 23), 4: (31, 32, 33), 5: (21, 25, 23), 6: (26, 22, 23), 9: (21, 29)}

    def __init__(a, n1=3): a.n1, a.real, a.spread = n1, {}, {}
    def first(a, x): return next(iter(x[0].c))

    def copy(a, net, key, alpha):
        out = a.normal(net, key, a.n1 + a.n2, min(sqrt(alpha), 10))
        a.spread[a.first(out)] = min(float(alpha), 100)
        return out

    def rest(a, terms, m, over):
        """The form of a rest. Its value over the reals and its variance are kept beside it."""
        out = super().rest(terms, m, over)
        a.real[H(out)] = sum(float(w) * a.net.centred(x) for w, x in terms), sum(float(w) ** 2 * a.spread[a.first(x)] for w, x in terms)
        return out

    def passes(a, net, at, rest):
        (x, v), row = a.real[H(rest)], a.code[at[3]]
        return x @ x <= row["room"] * len(x) * row["v"] and 0.6 * row["v"] <= v <= 1.15 * row["v"]

    def key(a, cls): return key_of(*cls)
    def wide(a, net, key, count): return a.uniform(net, key, count)
    def tested(a, rest, row): return dict(row=row, name=H(rest))
    def coin(a, x): return x % 16
    def score(a, more, at, ct): return num("score", at, ct) % 5 - 2
    def fit(a, ct): return True
    def nonce(a, net, A, more, at, key): return a.normal(net, key, a.n1, 100), np.frombuffer(flow(8, key), np.uint16).astype(np.int64)
    def steer(a, rec, row, mu, x): return 0, H("pick", a.code[row]["size"], mu, x)
    def respond(a, y, ct, share, masks): return y + share * (1 + ct[0]) + masks
    def combine(a, rec, row, pick, z, msg): return True


class Land(World):
    def __init__(n, seed=0, drop=(), alg=None):
        Net.__init__(n, seed, drop)
        n.alg, n.val, n.parts, n.copies, n.sealed, n.inner = alg or Small(), {0: 1}, {}, {}, {}, n.rng.bytes(32)
        n.sample, n.foreign, n.checked, n.bad, n.pre, n.more, n.said, n.misses, n.shift, n.menu, n.rows, n.sums = None, False, set(), set(), {}, {}, {}, {}, {}, {}, {}, []
        n.alg.net = n
        n.tell(ZERO)

    def flag(n, event, happened=True): n.bad.update([event] if happened else [])
    def h(n, *x): return n.pre.setdefault(H(*x), x) and H(*x)
    def share(n, sid, a, place): return num(n.inner, sid, a, place) % PS
    def hat(n, sid, a, size): return (n.alg.coin(num(n.inner, sid, a)) - sum(n.share(sid, a, p) for p in range(size))) % PS
    def pad(n, sid, j, b, seed, k, size): return np.frombuffer(flow(2 * size, sid, j, b, seed, k), np.uint16).astype(np.int64) % 2048

    def weights(n, cls, size, build=""):
        """The weights for a size. Faulty builds leave out the copy of the signer and all absent parties for the sizes between T and N, or take those of T + 1 for T, or those of T for a full house."""
        T, N, _ = cls
        out = cache_w(n.alg.key(cls), T + 1 if build == "late T" and size == T else T if build == "late N" and size == N else max(size, T))
        return out | {(N - size + 1, 1): 0} if build in ("middle", "late") and T < size < N else out

    def digest(n, menu, rows, build=""):
        cls = n.alg.code[rows[0]]["cls"]
        sizes = [n.alg.code[r]["size"] for r in rows] if n.on("weights of each size in cd") else cls[:2]
        return H("cd", cls, menu, [(r, n.alg.code[r]) for r in rows], [sorted(map(repr, n.weights(cls, z, build * (build == "middle")).items())) for z in sizes])

    def true(n, stmt, leaf):
        sid, place, a, ct, score, toss = stmt[:6]
        _, _, at, way, name = n.pre.get(leaf, (0, 0, -1, 0, 0))
        return at == a and (score - n.share(sid, a, place) - n.alg.score(n.more[name], (way, toss, a), ct)) % PS == 0

    def answered(n, p, st, S, label, a, ct, leaves, masks):
        """An honest response. Once all honest members have answered under one label, or no hidden mask is left, it is a release."""
        said = n.said.setdefault((st["sid"], a, label), {})
        said[p.i] = st, masks
        small = isinstance(n.alg, Small)
        if small and n.rank(sum(m for _, m in said.values()))[0] or not small and len(said) < len(S):
            return
        row = n.alg.code[st["row"]]
        total = n.alg.coin(num(n.inner, st["sid"], a)) + sum(n.alg.score(n.more[w[4]], (w[3], st["toss"], a), ct) for w in map(n.pre.get, leaves))
        n.flag("pick", ct != st["due"])
        n.flag("rows", len({x["row"] for x, _ in said.values()}) > 1)
        n.flag("word", not any(x["approved"] for x, _ in said.values()))
        n.flag("level", st["row"] not in n.alg.menus.get(n.menu[st["kid"]], ()) or row["size"] != len(st["S"]))
        n.flag("window", not row["level"] <= total < row["level"] + row["width"])
        if small:
            n.release(st, {i: x["used"] for i, (x, _) in said.items()})

    def release(n, st, used):
        """The mean of many releases like this one: the weighted shares less the rests, on both parts."""
        share, rest = sum(x["share"] for x in used.values()), sum(x["rest"] for x in used.values())
        n.show(np.concatenate([share, st["rec"]["t"]["v"] - st["A"].dot(share)]) - rest)

    def solved(n, targets):
        """The numbers of the targets, or None. They come by elimination from the numbers of the forms in the view and of the values whose keys the adversary can form."""
        known, pivots = n.close(), {}
        hidden = {v for (k, _, _), v in n.var.items() if k not in known}

        def reduce(form):
            r, b = {k: v for k, v in form.c.items() if k in hidden}, sum(v * n.val[k] for k, v in form.c.items() if k not in hidden)
            while r and (lead := max(r)) in pivots:
                t, (p, c) = r[lead], pivots[lead]
                r, b = {k: v for k in r.keys() | p.keys() for v in [(r.get(k, 0) - t * p.get(k, 0)) % PRIME] if v}, b + t * c
            return r, b % PRIME
        for form in n.forms:
            r, b = reduce(form)
            if r:
                inv = pow(r[max(r)], -1, PRIME)
                pivots[max(r)] = {k: v * inv % PRIME for k, v in r.items()}, (int(n.centred([form])[0]) - b) * inv % PRIME
        out = [reduce(x) for x in targets]
        return None if any(r for r, _ in out) else [b for _, b in out]

    def finds(n, g):
        """The judge on the key: all values that the adversary solves for are those of the key. It also notes whether any sum on the key shows beside the offsets."""
        n.sums.append(g.shows(True))
        s = n.hidden(g.rec["salt"], g.all)
        return n.solved(list(s)) == list(n.centred(s) % PRIME)


cache_w = cache(lambda key, size: key.weights(size))


class Menus:
    """What a run and a member read alike."""

    def read(s, d, menu=None):
        n, a = s.net, s.net.alg
        if not n.foreign:
            s.need(version=d["version"] == OURS, a_menu_of_the_code=d["menu"] in a.menus)
        s.rows = a.menus.get(d["menu"] if menu is None else menu) or d["rows"]
        s.T, s.N, s.h = cls = a.code[s.rows[0]]["cls"]
        s.need(each_size_is_T_or_more=all(a.code[r]["size"] >= s.T for r in s.rows), one_row_for_each_size=len({a.code[r]["size"] for r in s.rows}) == len(s.rows))
        if not n.foreign:
            s.need(cd=d["cd"] == n.digest(d["menu"], a.menus.get(d["menu"]) or d["rows"], s.build))
        s.base(len(d["keys"]) == s.N, *(len({k[e] for k in d["keys"]}) == s.N for e in (0, 1)))
        s.d, s.did, s.cls, s.q, s.a, s.v, s.m, s.key, s.memo, s.formed = d, H("description", d), cls, a.q, a, base.PLAIN, s.N - s.T + 1, a.key(cls), {}, {}
        s.c = dict(wide=1, noise=1)

    def groups(s): return family(s.N, s.h)[0]
    def between(s, a, b): return family(s.N, s.h)[1].get((a, b), [])
    def deals(s, G): return dealer_of(G, s.N)

    def secret(s, G):
        if G not in s.seeds and G not in s.formed:
            s.formed[G] = chain.seed(s, G)
        return s.seeds[G] if G in s.seeds else s.formed[G]

    def root(s, G):
        """The link of a pair."""
        if ("link", G) not in s.memo:
            more = [j for j in range(s.N) if j not in G]
            s.memo["link", G] = s.net.G(tuple(s.secret(U) for z in range(s.h - 1) for U in sorted(tuple(sorted(G + x)) for x in combinations(more, z))), "link", s.sid, G)
        return s.memo["link", G]

    def copy(s, i, Z, W):
        if s.a.keep:
            return chain.copy(s, i, Z, W)
        return s.a.copy(s.net, s.net.F(s.croot(W), "copy", s.salt, Z, W), s.key.alpha[len(Z)])

    def rest(s, i, S, size):
        terms = s.key.rest(i, S, s.net.weights(s.cls, size, s.build))
        return s.a.rest([(g, s.copy(i, Z, W)) for (Z, W), g in terms.items()], s.m, lcm(*s.key.kappa.values()))

    def drawn(s, i):
        sizes = sorted({z for r in s.a.menus.get(s.d["menu"]) or s.d["rows"] for z in [s.a.code[r]["size"]] if s.T < z < s.N}) if s.net.on("drawn on each size") else []
        others, run = [j for j in range(s.N) if j != i], s.m - 1
        least = [tuple(j for j in range(s.N) if j not in [others[(a + x) % len(others)] for x in range(run)]) for a in range(0, len(others), run)]
        ends = [tuple(range(s.N))] * s.net.on("drawn on all N") + least * s.net.on("drawn on sets of T")
        return H("drawn", s.d["cd"], s.salt, i, [s.total(i, j) for j in range(s.N)], [s.rest(i, S, len(S)) for S in ends], [s.rest(i, tuple(sorted((i + d) % s.N for d in range(z))), z) for z in sizes])

    def body(s, i, kid, share):
        mine = {G: s.secret(G) for j in range(s.N) for G in s.between(j, i)} | {(i,): s.seeds[i,]}
        return dict(pairs=s.pairs(i, kid), share=s.a.pack(share), seeds=mine, names=s.names, drawn=s.drawn(i), closed=s.closed)


class Making(Menus, chain.Chained):
    def check(s, i):
        """(G5) on each set of each listed size, with one verdict."""
        n, disk, s.closed = s.net, s.host.disk, []
        if s.corrupt or n.foreign or not s.keeps("the verdict of this run") and ("passed", s.did) in disk:
            return
        for r in s.rows:
            z = s.a.code[r]["size"]
            if z > s.T and not s.keeps("a check at each size") or r > min(y for y in s.rows if s.a.code[y]["size"] == z) and not s.keeps("a check at each row of a size"):
                continue
            for S in [S for S in n.sample or combinations(range(s.N), z) if i in S and len(S) == z]:
                rest = s.rest(i, S, z if s.keeps("on the weights of its size") else max(z - 1, s.T))
                if s.a.passes(n, (s.salt, i, S, r), rest):
                    n.checked.add((r, H(rest)))
                elif r not in s.closed:
                    s.closed.append(r)
        s.need(one_verdict=not s.closed)
        if not s.keeps("the verdict of this run"):
            disk["passed", s.did] = True

    @step("every", "parts")
    def three(s, every, parts):
        s.turn(3)
        i, a = s.i, s.a
        s.base(len(every) == s.N, sorted(parts) == s.others, *(s.opens(l, x[0], 0) == s.cms[l] for l, x in enumerate(every)), *(parts[j] == s.same(j, i, s.out[j]) for j in s.others))
        toss = flow(64, "toss", s.sid, [x[0] for x in every])
        s.rho, s.salt = toss[:32], toss[32:]
        s.A, s.mine = a.matrix(s.rho), s.part(i, s.draw(5))
        s.check(i)
        s.f, out = s.poly(i, s.mine[:a.n1] % s.q), {}
        for j in s.others:
            e = None if s.derives(i, j) else a.pack((through(s.f, s.x(j), s.q) + s.stream(i, j, a.n1)) % s.q)
            out[j] = e, s.agree(i, j, e)
        masks = sum((1 if j > i else -1) * a.wide(s.net, s.net.F(s.root(tuple(sorted((i, j)))), "mask", s.salt, sorted((i, j))), a.n2) for j in s.others)
        s.commit((a.image(s.A, s.mine) + masks) % a.big)
        s.at = 4
        return (s.com,), out

    @step("every", "parts")
    def five(s, every, parts):
        s.turn(5)
        return s.store(sum(s.opened([x[0] for x in every])) % s.a.big, ())


class Member(Menus, Host):
    def restart(s):
        super().restart()
        s.kept, s.runs, s.pools, s.lie = {}, {}, {}, {}

    @step("kid", "i", "certificate", "menu?")
    @clean()
    def load(s, kid, i, certificate, menu=None):
        x = s.held(s.disk, ("string", kid, i))
        string, rec = x["string"], x["string"]["rec"]
        s.base(x["tag"] == s.tag(x["label"], x["holder"], string))
        s.read(s.held(s.disk, ("description", rec["did"]))[0], None if s.keeps("the menu of the description") else menu)
        s.record(rec, kid, certificate, False)
        s.names = string["body"]["names"]
        s.base(string["i"] == i, string["end"] == H("store", kid, i, string["body"]), H("view", s.did, [s.names[l] for l in range(s.N)]) == rec["sid"])
        s.rec, s.kid, s.i, s.sid, s.salt, s.A = rec, kid, i, rec["sid"], rec["salt"], s.a.matrix(rec["rho"])
        if s.keeps("a load drops kept values"):
            s.kept = {}
        s.runs, s.pools = ({k: x for k, x in held.items() if x["kid"] != kid} for held in (s.runs, s.pools))      # a load ends the sessions and pools of its key
        return True

    def weighted(s, body, S): return s.a.unpack(body["share"]) * weight([s.x(j) for j in S], s.x(s.i), 0, s.q) % s.q

    def values(s, row, S, size=None):
        """Keys. The tested values of key, row and set."""
        n, code = s.net, s.held(s.a.code, row)
        s.base("stopped" not in s.disk, s.i in S, rising(S), S[-1] < s.N)
        s.need(a_row_of_the_menu=row in s.rows, no_smaller_than_its_row=len(S) >= code["size"], no_larger_than_its_row=len(S) <= code["size"])
        at = tuple(x if s.keeps("kept under the " + w) or s.corrupt else 0 for x, w in ((s.kid, "key"), (row, "row"), (S, "set")))
        if at not in s.kept:      # the pass of Drawn is kept under the key alone
            body = s.disk["string", s.kid, s.i]["string"]["body"]
            s.seeds, s.memo, s.formed = body["seeds"], {}, {}
            n.flag("verdict", row in body["closed"])
            s.base(row not in body["closed"], s.corrupt or at[:1] in s.kept or s.drawn(s.i) == body["drawn"])
            s.kept[at[:1]] = True
            rest = s.rest(s.i, S, code["size"] if s.keeps("weights from the row") or size is None else size)
            if not s.corrupt:
                n.flag("unchecked", (row, H(rest)) not in n.checked)
                if not s.a.passes(n, (s.salt, s.i, S, row), rest):
                    n.flag("verdict"), s.disk.update(stopped=True)
                    raise Refused("base")
                n.flag("two", n.rows.setdefault((s.kid, s.i, S), row) != row)
            s.kept[at] = dict(kid=s.kid, row=row, S=S, rest=rest, share=s.weighted(body, S), pairs=body["pairs"], more=s.a.tested(rest, row), body=body)
        return s.kept[at]

    @step("T")
    def enter(s, T):
        """The start of a set-up of the engine key. It gives the threshold on which this party takes part."""
        s.base(s.rec, ("store", s.kid) not in s.disk)
        s.need(the_threshold_of_the_class=T == s.T)
        return T

    def unmarked(s, kid, S, near, at):
        marks = s.held(s.disk, ("store", kid))["marks"]
        s.base(not marks & set(S if s.keeps("marks of all members at the " + at) else near))

    def store_of(s, st): return st["kid"] if s.keeps("marks on the store of the pool") else s.kid

    def claims(s, st, hand, gap, rule, proofs={}):
        """The digit tests of one act, the write of marks, and then the test on the sum (K4 or K9)."""
        others, kid = [j for j in st["S"] if j != s.i], s.store_of(st)
        s.base(sorted(hand) == others)
        s.unmarked(kid, st["S"], st["near"], "tests")
        failed = {j for j in (others if s.keeps(rule) else st["near"]) if hand[j]} | {j for j, ok in proofs.items() if not ok}
        if not s.corrupt:
            s.disk["store", kid]["marks"].update(failed)
            for at in ((st["kid"], s.i, j) for j in failed):
                s.net.misses[at] = s.net.misses.get(at, 0) + 1
                s.net.flag("guess", s.net.misses[at] > 1)
        s.base(not failed, (sum(hand.values()) - gap) % PS == 0)

    @step("row", "S", "B", "size?")
    def begin(s, row, S, B, size=None):
        """A session keeps the key of its start."""
        s.base(s.rec)
        s.base((s.kid, S, row, B) in s.ok)
        s.need(T_or_more_members=len(S) >= s.T)
        near = ring(list(S), s.i, min(s.T, len(S)) - 1) if s.i in S else []      # a set under T comes only with this test dropped, and then a ring holds all others
        s.unmarked(s.kid, S, near, "task")
        t, nonce = s.values(row, S, size), s.fresh()
        s.need(the_key_is_that_of_the_task=(t["kid"], t["row"], t["S"]) == (s.kid, row, S))
        s.runs[nonce] = dict(kid=s.kid, rec=s.rec, A=s.A, S=S, row=row, B=B, K=s.a.code[row]["K"], t=t, near=near, nonce=nonce, coins=s.fresh(), at="listing")
        return nonce

    def turn_of(s, name, at):
        """Each step of a session reads the marks. The two steps with digit tests read them in claims."""
        st = s.held(s.runs, name)
        del s.runs[name]
        s.base(st["at"] == at)
        at == "early" or s.unmarked(s.store_of(st), st["S"], st["near"], "other steps")
        return st

    @step("name", "nonces")
    def listing(s, name, nonces):
        st, n = s.turn_of(name, "listing"), s.net
        s.base(len(nonces) == len(st["S"]), nonces[st["S"].index(s.i)] == name)
        sid = st["sid"] = H("sid", st["kid"], s.disk["store", st["kid"]]["name"], st["S"], st["row"] if n.on("the row in the task") else 0, st["B"], nonces)
        n.more[label := H("more", st["coins"])] = st["t"]["more"]
        st["leaves"] = [[n.h("leaf", (sid, s.i, b), b * st["K"] + k, H("way", st["coins"], b, k), label) for k in range(st["K"])] for b in range(st["B"])]
        st["mine"] = [n.h("node", sid, s.i, b, x) for b, x in enumerate(st["leaves"])], H("commit", sid, s.i, H("secret", st["coins"]))
        s.runs[sid], st["at"] = st, "toss"
        return sid, st["mine"]

    @step("sid", "lists")
    def toss(s, sid, lists):
        st = s.turn_of(sid, "toss")
        s.base(len(lists) == len(st["S"]), lists[st["S"].index(s.i)] == st["mine"])
        s.runs[sid], st["lists"], st["at"] = st, lists, "early"
        return H("secret", st["coins"]), {j: s.lie.get(("early", j), 0) for j in st["S"] if j != s.i}

    @step("sid", "secrets", "hand")
    def early(s, sid, secrets, hand):
        """The toss and the early test. The reply stands for the shares of products, which may leave in a good run only."""
        st, gap = s.turn_of(sid, "early"), s.net.shift.get(sid, 0)
        s.base(*(H("commit", sid, j, x) == e[1] for j, x, e in zip(st["S"], secrets, st["lists"], strict=True)))
        s.claims(st, hand, gap, "the early test of all partners")
        s.net.flag("phase", gap != 0 and not s.corrupt)
        s.runs[sid], st["toss"], st["at"] = st, H("toss", st["kid"], st["row"] if s.net.on("the row in the toss") else 0, sid, st["lists"], secrets), "ready"
        return True

    @step("sid", "hats")
    def ready(s, sid, hats):
        st = s.turn_of(sid, "ready")
        s.base(len(hats) == st["B"] * st["K"])
        s.pools[sid] = dict(st, hats=hats, dg=H("dg", st["toss"], hats), blocks={b: dict(at="commit") for b in range(st["B"])})
        return True

    def block(s, sid, b, at):
        st = s.held(s.pools, sid)
        x = s.held(st["blocks"], b)
        was, x["at"] = x["at"], "spent"
        s.base(was == at)
        at == "answer" or s.unmarked(s.store_of(st), st["S"], st["near"], "other steps")
        return st, x

    def row(s, st, what, told): return st["row"] if s.keeps(what + " from the row of the pool") or told not in s.rows else told

    def latent(s, st, b, k): return s.net.pre[st["leaves"][b][k]][3], st["toss"], b * st["K"] + k

    @step("sid", "b", "row?")
    def commit(s, sid, b, row=None):
        st, x = s.block(sid, b, "commit")
        coins, row = s.fresh(), s.row(st, "the nonce", row)
        t = st["t"] if row == st["row"] else dict(st["t"], row=row, more=s.a.tested(st["t"]["rest"], row))
        s.net.flag("values", not s.corrupt and t["row"] != st["row"])
        made = [s.a.nonce(s.net, st["A"], t["more"], s.latent(st, b, k), s.net.F(coins, "y", k)) for k in range(st["K"])]
        x.update(at="reveal", seed=H("seed", coins), y=[y for y, _ in made])
        return H("cm", sid, s.i, b, x["seed"]), [(c + s.net.pad(sid, s.i, b, x["seed"], k, len(c))) % 2048 for k, (_, c) in enumerate(made)]

    @step("sid", "b", "msg", "e")
    def reveal(s, sid, b, msg, e):
        st, x = s.block(sid, b, "reveal")
        s.base(any(x[1:] == (st["S"], msg) and (x[0] == st["kid"] or not s.keeps("the approval under the key of the pool")) for x in s.ok))
        x.update(at="score", e=e, msg=msg, mu=s.a.digest(st["rec"], msg))
        x["content"] = H("content", sid, st["toss"], b, x["mu"], e)
        return x["seed"]

    @step("sid", "b", "cts")
    def scores(s, sid, b, cts):
        st, x = s.block(sid, b, "score")
        t, place = st["t"], st["S"].index(s.i)
        s.net.flag("values", not s.corrupt and (t["kid"], t["row"], t["S"]) != (st["kid"], st["row"], st["S"]))
        x.update(at="prove", ct=cts, void=[not s.a.fit(c) for c in cts])
        x["o"] = [0 if v else (s.net.share(sid, b * st["K"] + k, place) + s.a.score(t["more"], s.latent(st, b, k), c) + s.lie.get("score", 0)) % PS for k, (c, v) in enumerate(zip(cts, x["void"], strict=True))]
        return x["o"]

    def statement(s, st, x, b, j):
        place = st["S"].index(j)
        return st["sid"], place, b * st["K"] + x["k"], x["ct"][x["k"]], x["scores"][place], st["toss"], x["content"], st["dg"], st["row"] if s.net.on("the row in the statement") else 0

    @step("sid", "b", "k", "total", "path", "seeds", "scores", "row?")
    def prove(s, sid, b, k, total, path, seeds, scores, row=None):
        st, x = s.block(sid, b, "prove")
        n, S, place = s.net, st["S"], st["S"].index(s.i)
        code = s.a.code[s.row(st, "the window", row)]
        s.base(0 <= k < st["K"], len(seeds) == len(S) == len(scores), not x["void"][k], seeds[place] == x["seed"], scores[place] == x["o"][k], path[k] == H("sum", sid, b, k, total))
        s.base(x["e"] == H("e", [H("cm", sid, j, b, v) for j, v in zip(S, seeds)], path), code["level"] <= (st["hats"][b * st["K"] + k] + sum(scores)) % PS < code["level"] + code["width"])
        opened = (total - sum(n.pad(sid, j, b, v, k, len(total)) for j, v in zip(S, seeds))) % 2048
        s.base(s.a.steer(st["rec"], s.row(st, "the pick", row), x["mu"], opened)[1] == x["ct"][k])
        x.update(at="answer", k=k, scores=scores, due=s.a.steer(st["rec"], st["row"], x["mu"], opened)[1])
        stmt, leaf = s.statement(st, x, b, s.i), st["leaves"][b][k]
        proof = H("proof", n.inner, stmt, leaf) if n.true(stmt, leaf) else ZERO
        after = S if s.corrupt else ring(list(S)[::-1], s.i, min(s.T, len(S)) - 1)
        return st["leaves"][b], {h: (proof, H("tag", st["t"]["pairs"][h], stmt, proof)) for h in after if h != s.i}, {j: s.lie.get(("check", j), 0) for j in S if j != s.i}

    @step("sid", "b", "leaves", "proofs", "hand", "count?", "S?")
    def respond(s, sid, b, leaves, proofs, hand, count=None, S=None):
        st, x = s.block(sid, b, "answer")
        n, t, k, a = s.net, st["t"], x["k"], b * st["K"] + x["k"]
        before = st["near"]
        if not s.keeps("the count of verifiers from the class") and count is not None:
            before = before[:count]
        if not s.keeps("the ring on the set"):
            before = [j for j in ring(list(range(s.N)), s.i, s.T - 1) if j in st["S"]]
        says = {j: s.statement(st, x, b, j) for j in before}
        s.base(*(H("node", sid, j, b, leaves[j]) == e[0][b] for j, e in zip(st["S"], st["lists"])), *(j in proofs and proofs[j][1] == H("tag", t["pairs"][j], says[j], proofs[j][0]) for j in before))
        s.claims(st, hand, st["hats"][a] - n.hat(sid, a, len(st["S"])), "Check of all partners", {j: proofs[j][0] == H("proof", n.inner, says[j], leaves[j][k]) for j in before})
        S = st["S"] if s.keeps("the set of the pool") or S is None else S
        label, (on, share) = H("label", x["content"], st["dg"], k, x["scores"]), (t["S"], t["share"]) if S == st["S"] else (S, s.weighted(t["body"], S))
        masks = sum((1 if j > s.i else -1) * s.a.uniform(n, n.F(t["pairs"][j], "mask", label), s.a.n1) for j in on if j != s.i)      # weight and masks read one set
        if not s.corrupt:
            n.answered(s, dict(st, due=x["due"], approved=(st["kid"], st["S"], x["msg"]) in s.ok, used=dict(share=share, rest=t["rest"], on=on)), S, label, a, x["ct"][k], [leaves[j][k] for j in st["S"]], masks)
        return s.a.respond(x["y"][k], x["ct"][k], share, masks) % s.q


base.Run, base.Host = Making, Member


class Team(Group):
    """The application, the network and the coordinator."""

    def __init__(g, net, menu, C=(), builds={}, hosts=None, **change):
        g.net, g.C, g.a, rows = net, set(C), net.alg, net.alg.menus.get(menu) or change["rows"]
        g.T, g.N, g.h = net.alg.code[rows[0]]["cls"]
        g.all, g.good = range(g.N), [i for i in range(g.N) if i not in C]
        g.p = hosts or [Member(net, i in C, builds.get(i, "")) for i in g.all]
        g.d = dict(version=OURS, menu=menu, cd=net.digest(menu, rows), keys=tuple(p.public for p in g.p)) | change
        g.did, g.cert, g.rec, g.count = H("description", g.d), (), None, dict(attempts=0, passes=0, calls=0, half=0)

    def make(g, T=None, **more):
        """Key generation, Load and the set-up of the engine key."""
        if not g.generate():
            return False
        g.net.menu[g.kid], g.net.foreign = g.d["menu"], False
        return g.load(**more) and g.store(T)

    def store(g, T=None):
        n, T = g.net, T or g.T
        if None in [p.enter(T=T) for p in g.p]:
            return False
        name = n.rng.bytes(32)
        f = [Lin()] * T if not isinstance(g.a, Small) else n.draw(n.rng.bytes(32), T, lambda r: r.integers(0, PRIME, T))
        for i, p in enumerate(g.p):
            p.disk["store", g.kid] = dict(name=name, marks=set())
            n.show(sum((v * pow(i + 1, d, PRIME) for d, v in enumerate(f)), Lin())) if i in g.C else None
        n.flag("coin", isinstance(g.a, Small) and n.fixed([f[0]]) > 0)
        return True

    def ask(g, S, what, msg, bend=None):
        out = {i: getattr(g.p[i], what)(**(bend or (lambda w, i, m: m))(what, i, msg(i))) for i in S}
        return None if any(x is None for x in out.values()) else g.net.show(out)

    def pool(g, row, S, B=2, bend=None, rows={}, shift=0, false=0, pause=None):
        """A session up to a ready pool. shift is a long shift of the samples, and false a shift of each opened coin. pause runs before the early test."""
        [g.p[i].ok.add((g.kid, S, rows.get(i, row), B)) for i in S]
        names = g.ask(S, "begin", lambda i: dict(row=rows.get(i, row), S=S, B=B), bend)
        out = names and g.ask(S, "listing", lambda i: dict(name=names[i], nonces=[names[j] for j in S]))
        if not out:
            return None
        sids = {i: x[0] for i, x in out.items()}
        sid = sids[[i for i in S if i not in g.C][0]]
        g.net.shift[sid] = shift
        got = g.ask(S, "toss", lambda i: dict(sid=sids[i], lists=[out[j][1] for j in S]))
        pause and pause()
        done = got and g.ask(S, "early", lambda i: dict(sid=sids[i], secrets=[got[j][0] for j in S], hand={j: got[j][1][i] for j in S if j != i}))
        hats = [(g.net.hat(sid, a, len(S)) + false) % PS for a in range(B * g.a.code[row]["K"])]
        return done and g.ask(S, "ready", lambda i: dict(sid=sids[i], hats=hats)) and dict(sid=sid, S=S, row=row, hats=hats, B=B, kid=g.kid, rec=g.rec)

    def bind(g, x, b, msg, row=None, rule=None, bend=None, kid=None):
        """The application approves the message for the key of the pool, or for kid."""
        n, sid, S, code = g.net, x["sid"], x["S"], g.a.code[row or x["row"]]
        [g.p[i].ok.add((kid or x["kid"], S, msg)) for i in S]
        out = g.ask(S, "commit", lambda i: dict(sid=sid, b=b), bend)
        if not out:
            return None
        sums = [sum(out[i][1][k] for i in S) % 2048 for k in range(code["K"])]
        path = [H("sum", sid, b, k, t) for k, t in enumerate(sums)]
        seeds = g.ask(S, "reveal", lambda i: dict(sid=sid, b=b, msg=msg, e=H("e", [out[j][0] for j in S], path)))
        if not seeds:
            return None
        picks = [g.a.steer(x["rec"], rule or x["row"], g.a.digest(x["rec"], msg), (t - sum(n.pad(sid, j, b, seeds[j], k, len(t)) for j in S)) % 2048) for k, t in enumerate(sums)]
        scores = g.ask(S, "scores", lambda i: dict(sid=sid, b=b, cts=[p[1] if p else b"" for p in picks]))
        if not scores:
            return None
        v = [(x["hats"][b * code["K"] + k] + sum(scores[i][k] for i in S)) % PS for k in range(code["K"])]
        inside = sorted((p[0], k) for k, p in enumerate(picks) if p and code["level"] <= v[k] < code["level"] + code["width"])
        g.count["attempts"], g.count["passes"] = g.count["attempts"] + code["K"], g.count["passes"] + len(inside)
        g.count["half"] += sum(code["level"] <= 2 * x < PS for x in v)
        return dict(b=b, sums=sums, path=path, seeds=[seeds[j] for j in S], picks=picks, scores=scores, v=v, inside=[k for _, k in inside])

    def call(g, x, y, k, bend=None, who=None):
        sid, S, b = x["sid"], x["S"], y["b"]
        g.count["calls"] += 1
        out = g.ask(S, "prove", lambda i: dict(sid=sid, b=b, k=k, total=y["sums"][k], path=y["path"], seeds=y["seeds"], scores=[y["scores"][j][k] for j in S]), bend)
        return out and g.ask(who or S, "respond", lambda i: dict(sid=sid, b=b, leaves={j: out[j][0] for j in S}, proofs={j: out[j][1][i] for j in S if i in out[j][1]}, hand={j: out[j][2][i] for j in S if j != i}), bend)

    def sign(g, row, S, msg=b"m", tries=40, side=2, window=None, rule=None, pick=lambda y: y["inside"][:1], who=None, bend=None, **more):
        """Pools of blocks side by side, until a call gives a signature. None if a session ends."""
        for _ in range(tries):
            x = g.pool(row, S, side, bend, **more)
            ys = x and [g.bind(x, b, msg, window, rule, bend) for b in range(side)]
            if not x or None in ys:
                return None
            for y in sorted((y for y in ys if pick(y)), key=lambda y: y["picks"][pick(y)[0]][0]):
                z = g.call(x, y, pick(y)[0], bend, who)
                if not z:
                    return None
                if g.a.combine(g.rec, row, y["picks"][pick(y)[0]], list(z.values()), msg):
                    return True
