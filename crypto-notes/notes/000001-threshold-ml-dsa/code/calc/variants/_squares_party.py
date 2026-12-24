"""The parties of silent_squares_inputs.py. A batch or a request is a generator: it yields (kind, message) and takes the reply."""
from _inputs_kit import Net, Party, Refused, rising, wire
from _squares_parts import *

N_, T_, CE, LP = 48, 4, 2, 4            # rows, columns, noise polynomials, coefficients in a leaf of a product tree
W_ = CE * T_
ROOTS = tuple(pow(G, (q - 1) // (2 * N_) * (2 * i + 1), q) for i in range(N_))
ZS = tuple(pow(G, (q - 1) // T_ * i, q) for i in range(T_))
GADGET = np.array([[16 ** (l % 6) * (l // 6 == c) for c in range(2)] for l in range(12)], np.int64)
POOL, SLACK, HALF = 260, 40, inv(2)
plan = lambda name, setup="light", form="hash", parts=1, stock=2, shared=False: dict(name=name, setup=setup, form=form, parts=parts, stock=stock, shared=shared)
PLANS = [plan("L"), plan("L2", parts=2, stock=1), plan("LB", form="bind"), plan("P", "places"), plan("P2", "places", parts=2, stock=1)]
def matrix(rho): return draw(H("A", rho), 2, 2)
def digits(x, count, width=4): return [int(x) >> width * i & (1 << width) - 1 for i in range(count)]


def weight(h, places, m):
    out = 1
    for x in places:
        out = out if x == h else out * x * pow(x - h, -1, m) % m
    return out


def keygen(net, N, T):
    """The ideal key generation. The key is (s1, s2) with two values each. A second sharing of s1 modulo q2 stands for Moulin's shares modulo q."""
    s, chi, rho = net.rng.integers(-2, 3, 4), net.rng.integers(0, q, 2), net.rng.bytes(32)
    full = np.concatenate([s % q, chi, kmul(chi, A64(s).reshape(2, 2)).ravel()])
    t = (mm(matrix(rho), s[:2]) + s[2:]) % q
    share = lambda v, m: [[int(x)] + [int(c) for c in net.rng.integers(0, m, T - 1)] for x in v]
    f, g = share(full, q), share(s[:2] % q2, q2)
    at = lambda polys, x, m: np.array([sum(c * pow(x, e, m) for e, c in enumerate(p)) % m for p in polys], np.int64)
    pairs, name = net.rng.bytes(32), net.rng.bytes(32)
    net.key, net.chi, net.public = A64(s), chi, dict(rho=rho, t=t, T=T, places=tuple(range(1, N + 1)), plans=PLANS, name=name)
    out = {}
    for j in range(1, N + 1):
        st = dict(net.public, me=j, sh=at(f, j, q), sq=at(g, j, q2), pairs={l: H(pairs, min(j, l), max(j, l)) for l in range(1, N + 1)})
        out[j] = dict(st, end=H("stored", st))
    return out


def within(x):
    if isinstance(x, np.ndarray):
        return x.dtype == np.int64 and bool(((0 <= x) & (x < q)).all())
    return all(within(y) for y in (x.values() if isinstance(x, dict) else x)) if isinstance(x, (dict, list, tuple)) else True


def shaped(values, *shapes):
    """Refuses values of another shape than the party forms."""
    for v in values:
        if [np.shape(y) for y in (v if len(shapes) > 1 else [v])][:len(shapes)] != list(shapes):
            raise Refused("fields")


class Run:
    """The memory of one batch at one party."""


class Signer(Party):
    def __init__(s, net, store, corrupt=False):
        super().__init__(net, store["me"], corrupt)
        s.disk, s.lie = store, {}
        s.start()

    def start(s):
        """A start reads the store, and draws a new life."""
        s.st = wire(s.disk)
        s.need(store_hash=lambda: s.st["end"] == H("stored", {k: v for k, v in s.st.items() if k != "end"}))
        s.kd = H("key", {k: s.st[k] for k in ("rho", "t", "T", "places", "plans", "name")})
        s.approved = set()
        s.renew()

    def renew(s):
        s.life, s.delta, s.count = s.fresh(64), s.field(2), 0
        s.links, s.runs, s.stock, s.attempts = {}, {}, {}, {}

    def fail(s):
        if s.keeps("end keys"):
            s.renew()

    def field(s, *shape): return s.net.rng.integers(0, q, shape)
    def alter(s, what, value, *more): return s.lie[what](value, *more) if what in s.lie else value
    def live(s, b): return s.runs.get(getattr(b, "live", b.name)) is b

    def ask(s, b, kind, out, *fields):
        """One round. The coordinator may ask for a coin early, or to leave a step out. The rule on the order of this step refuses both."""
        sent = wire(s.alter("out " + kind, out, b))
        m = wire((yield kind, sent))
        if not s.live(b):
            raise Refused("ended")
        if set(m) - {"early", "skip"} != set(fields):
            raise Refused("fields")
        for f in ("all", "got"):
            if f in m and set(m[f]) != (set(b.S) if f == "all" else set(b.others)):
                raise Refused("fields")
        s.need(range=lambda: within({k: v for k, v in m.items() if k != "ideal"}))
        book, listed = getattr(b, "shared", b), m.get("all")
        if listed is not None and s.form("own in digest"):      # the own entry comes from memory, so a cheater hashes what the honest parties have sent
            listed = listed | ({j: s.net.view[kind][j]["all"] for j in b.others if j not in s.net.bad} if s.corrupt else {s.name: sent["all"]})
        book.dg = H(book.dg, kind, listed, m.get("sum"))
        if "skip" in m:
            s.need(**{m["skip"]: False})
            b.skips.add(m["skip"])
        if "early" in m:
            s.need(**{"coin " + m["early"].split("/")[0]: False})
            yield from s.toss(b, m["early"], m["early"].split("/")[0] in ("vole", "tie", "rows", "chi"))
        return m

    def form(s, rule):
        """A rule on how all parties form a value. Corrupt parties follow the form in use."""
        s.net.met.add(rule)
        return rule not in s.net.drop

    def names(s, b, sender, use, receiver=None): return (b.name, use) + ((sender, receiver) if s.form("sender named") else ())
    def commit(s, b, use, value, to=None): salt = s.fresh(64); return H("com", s.names(b, s.name, use, to), salt, value), salt
    def opens(s, b, j, use, com, salt, value, to=None): return com == H("com", s.names(b, j, use, to), salt, value)

    def toss(s, b, use, pair=False):
        """A coin of the set, or one coin with each partner. Gives a string, or a string for each partner."""
        use = "%s@%d" % (use, b.part)
        if use in b.coins:
            return b.coins[use]
        box, to = ("got", "to") if pair else ("all", "all")
        who = b.others if pair else [None]
        piece = {j: s.fresh(64) for j in who}
        com = {j: s.commit(b, use, piece[j], j) for j in who}
        pack = lambda d: d if pair else d[None]
        m = yield from s.ask(b, "commit " + use, {to: pack({j: c[0] for j, c in com.items()})}, box)
        s.need(all_commitments=lambda: all(m[box][j] is not None for j in b.others))
        o = yield from s.ask(b, "open " + use, {to: pack({j: (piece[j], com[j][1]) for j in who})}, box)
        got = {j: o[box][j][0] for j in b.others}
        s.need(piece_opens=lambda: all(len(got[j]) == 64 and (m[box][j] is None or s.opens(b, j, use, m[box][j], o[box][j][1], got[j], s.name if pair else None)) for j in b.others))
        add = lambda xs: sum(int.from_bytes(x, "little") for x in xs) % 2 ** 512
        if pair:
            b.coins[use] = {j: H("coin", b.name, use, add([piece[j], got[j]])) for j in b.others}
        else:
            mine = piece[None] if s.keeps("own piece") else o["all"][s.name][0]
            b.coins[use] = H("coin", b.name, use, add([mine, *got.values()]))
        return b.coins[use]

    def tweak(s, b, builder, owner, *more):
        count = tuple(b.counts[j] for j in sorted((builder, owner)))
        link = b.links[owner if builder == s.name else builder][0]
        return lambda level: H("tweak", link, builder, count, more, level)

    def opened(s, b, kind, share, public=0):
        """Openings that the coordinator adds. The sums are free."""
        m = yield from s.ask(b, kind, dict(sum=A64(share)), "sum")
        if np.shape(m["sum"]) != np.shape(share):
            raise Refused("fields")
        return (m["sum"] + public) % q

    def shown(s, b, kind, V, first=False, bound=None):
        """Opens the authenticated vector V: shares to all and tags to each partner, commit-first while the trees are not checked, hashed on a message. Gives the sum."""
        x, rule = s.alter("share " + kind, V.x, b, V), kind.split("@")[0]
        dg = getattr(b, "shared", b).dg if s.form("digest") else b""
        if first:
            m = yield from s.ask(b, kind, dict(all=x), "all")
            shaped(m["all"].values(), x.shape)
            yield from s.bound_tags(b, kind, V.M, {j: tagged(s.delta, V.K[j], m["all"][j]) for j in b.others})
        else:
            seal = lambda M, j, h: (M, dg) if bound is None else H("tags", b.name, kind, j, h, M, bound, dg)
            m = yield from s.ask(b, kind, dict(all=x, to={h: seal(s.alter("tags " + kind, V.M[h], b, h, V, x), s.name, h) for h in b.others}), "all", "got")
            shaped(m["all"].values(), x.shape)
            s.need(**{"tags " + rule: lambda: all(H(m["got"][j]) == H(seal(tagged(s.delta, V.K[j], m["all"][j]), j, s.name)) for j in b.others)})
        mine = x if s.keeps("own " + rule) else m["all"][s.name]
        return (sum(m["all"][j] for j in b.others) + mine + V.c) % q

    def bound_tags(s, b, kind, mine, expect):
        """Commit-first: the verifier commits to the tags that it expects, the prover sends its tags, the verifier opens on a match, the prover compares."""
        dg = b.dg
        com = {j: s.commit(b, kind, (s.alter("expect " + kind, expect[j], b, j), dg), j) for j in b.others}
        c = yield from s.ask(b, "expect " + kind, dict(to={j: v[0] for j, v in com.items()}), "got")
        s.need(verifier_bound=lambda: all(v is not None for v in c["got"].values()))
        t = yield from s.ask(b, "tags " + kind, dict(to=mine), "got")
        s.need(first_tags=lambda: all(np.array_equal(t["got"][j], expect[j]) for j in b.others))
        o = yield from s.ask(b, "reveal " + kind, dict(to={j: (com[j][1], expect[j]) for j in b.others}), "got")
        s.need(prover_compares=lambda: all(np.array_equal(o["got"][j][1], mine[j]) and (c["got"][j] is None or s.opens(b, j, kind, c["got"][j], o["got"][j][0], (mine[j], dg), s.name)) for j in b.others))

    def batch(s, key, plan, S, helpers, places=None, rho=None, counts=None):
        """Join. places, rho and counts are copies that the party drops while it keeps the rules which form them."""
        st, b = s.st, Run()
        s.need(key_named=key == s.kd, plan_stored=plan in st["plans"], set_size=rising(S) and len(S) == st["T"] and s.name in S)
        s.need(listed=all(j in st["places"] for j in S))
        b.S, b.others, b.plan, b.part, b.skips, b.coins, b.passed = tuple(S), [j for j in S if j != s.name], plan, 0, set(), {}, set()
        b.places = dict(zip(S, S if s.form("listed") or places is None else places))
        b.A = matrix(st["rho"]) if s.form("matrix stored") or rho is None else A64(rho)
        uses = (["seed"] if plan["setup"] == "light" else []) + ["final%d" % i for i in range(plan["parts"])]
        if set(helpers) != set(uses):
            raise Refused("fields")
        s.last, b.book = b, []
        held = {use: None if helpers[use] == "transfers" else s.take(b, helpers[use]) for use in uses}
        named = [id(v) for v in held.values() if v]
        s.need(helper_unspent=len(set(named)) == len(named))
        [v.update(spent=True) for v in held.values() if v]
        s.count += 1
        mine = (s.life, s.count if s.keeps("own count") or counts is None else counts, s.alter("links", {j: s.links.get(j, (None,))[0] for j in b.others}))
        b.name, b.dg, b.helpers = ("joining", s.count), b"", held
        s.runs[b.name] = b
        m = yield from s.ask(b, "hello", dict(all=mine), "all")
        s.need(own_entry=H(m["all"][s.name]) == H(mine))
        b.counts = {j: m["all"][j][1] for j in S}
        del s.runs[b.name]
        b.name = b.dg = H("batch", key, plan, S, [m["all"][j][not s.form("life named"):] for j in S], helpers)
        s.runs[b.name] = b
        new = [j for j in b.others if mine[2][j] is None or m["all"][j][2][s.name] != mine[2][j]]
        s.need(new_link_ends=not new or not any(held.values()))
        offset = {j: int.from_bytes(s.fresh(16), "big") for j in new}
        m = yield from s.ask(b, "base", dict(ideal={j: (offset[j], [d for x in s.delta for d in digits(x, 6)], b.name) for j in new}), "ideal")
        made = {j: (H("link", b.name, min(j, s.name), max(j, s.name)), m["ideal"][j], offset[j]) for j in new}
        b.links = {j: made.get(j) or s.links[j] for j in b.others}
        if s.form("link first"):
            s.store_links(b, made)
        code = draw((yield from s.toss(b, "code")), CE, T_, N_)
        code[0] = np.eye(N_, dtype=np.int64)[0]
        b.code = code
        yield from s.trees(b)
        yield from s.products(b)
        for use in uses[:len(uses) - plan["parts"] + 1]:
            b.helpers[use] = b.helpers[use] or (yield from s.from_transfers(b, use))
        if plan["setup"] == "light" and "seed first" not in b.skips:
            yield from s.seed_check(b)
        after = b.dg
        for b.part in range(plan["parts"]):
            b.dg = H(after, b.part)
            if b.part:      # a further part makes a call of the VOLE of its own
                b.pool, b.at, use = (yield from s.vole(b, s.field(48))), 0, "final%d" % b.part
                b.helpers[use] = b.helpers[use] or (yield from s.from_transfers(b, use))
            yield from s.circuit(b)
            steps = [s.final, s.load]
            for step in steps[::-1] if "final first" in b.skips else steps:
                yield from step(b)
        if not s.form("link first"):
            s.store_links(b, made)
        yield "done", {}

    def store_links(s, b, made):
        if s.keeps("new link ends"):
            s.runs = {k: r for k, r in s.runs.items() if r is b or not set(r.S) & set(made)}
            s.stock = {k: v for k, v in s.stock.items() if v["b"] is b or not set(v["S"]) & set(made)}
            s.attempts = {k: v for k, v in s.attempts.items() if v["b"] is b or not set(v["b"].S) & set(made)}
        s.links |= made

    def take(s, b, name):
        held = s.stock.get(tuple(name))
        if held is None or held["S"] != b.S:
            raise Refused("not held")
        s.need(helper_passed=held["part"] in held["b"].passed, helper_unspent=not held["spent"])
        return held

    def vole(s, b, x):
        """One call of the subfield VOLE for each ordered pair, on the lasting trees of the tag key, with its check."""
        part, end = b.part * s.form("call part"), " @%d" % b.part if b.part else ""
        b.drawn = getattr(b, "drawn", []) + [x]
        m = yield from s.ask(b, "vole" + end, dict(ideal={j: (b.links[j][1], s.tweak(b, j, s.name, "key", part)("x"), s.tweak(b, s.name, j, "key", part)("x"), len(x) + 2, s.keeps("choices once"), [d for y in s.delta for d in digits(y, 6)]) for j in b.others}), "ideal")
        full = {j: np.concatenate([x, s.field(2) * s.form("pad")]) for j in b.others}
        c = yield from s.ask(b, "vole fix" + end, dict(to={j: (full[j] - m["ideal"][j]["u"]) % q for j in b.others}), "got")
        shaped(c["got"].values(), (12, len(x) + 2))
        d = np.array([d for y in s.delta for d in digits(y, 6)], np.int64)[:, None]
        w = {j: (m["ideal"][j]["w"] + d * c["got"][j]) % q for j in b.others}
        coin = yield from s.toss(b, "vole", True)
        wt = {j: np.concatenate([draw(coin[j], len(x), 2), np.eye(2, dtype=np.int64)]) for j in b.others}
        o = yield from s.ask(b, "vole tie" + end, dict(to={j: (mm(full[j], wt[j]), mm(m["ideal"][j]["v"], wt[j])) for j in b.others}), "got")
        shaped(o["got"].values(), (2,), (12, 2))
        s.need(vole_tie=lambda: all(np.array_equal(mm(w[j], wt[j]), (o["got"][j][1] + d * o["got"][j][0]) % q) for j in b.others))
        return Auth(x, {j: -mm(m["ideal"][j]["v"].T, GADGET)[:-2] % q for j in b.others}, {j: -mm(w[j].T, GADGET)[:-2] % q for j in b.others})

    def masks(s, b, count):
        b.at += count
        return b.pool[b.at - count:b.at]

    def trees(s, b):
        b.u = s.alter("places", s.net.rng.integers(0, N_, 3 * W_), b)
        b.v = s.net.rng.integers(1 if b.plan["setup"] == "light" else 0, q, 3 * W_)
        V = yield from s.vole(b, np.concatenate([b.v, s.field(POOL)]))
        b.pay, b.pool, b.at = V[:3 * W_], V[3 * W_:], 0
        bits = [[1 - (int(u) >> (DEPTH - l) & 1) for l in range(1, DEPTH + 1)] for u in b.u]
        call = lambda j: (b.links[j][0], sorted((l, b.counts[l]) for l in (j, s.name)) if s.form("call number") else 0)
        m = yield from s.ask(b, "cot", dict(ideal={j: (b.links[j][1], call(j), s.alter("strings", None, b, j)) for j in b.others}), "ideal")
        f = yield from s.ask(b, "choices", dict(to={j: np.array(bits) ^ m["ideal"][j]["r"] for j in b.others}), "got")
        shaped(f["got"].values(), (3 * W_, DEPTH))
        for j in b.others:
            m["ideal"][j]["K"] = [[k ^ (int(e) & 1) * b.links[j][2] for k, e in zip(*z)] for z in zip(m["ideal"][j]["K"], f["got"][j])]
        whole = False if not s.form("whole levels") else True if s.form("padding in fix") else "no fix"
        tw = lambda h, j, i: s.tweak(b, h, j, "tags", i if s.form("tree number") else 0)
        made = {j: [grow(tw(s.name, j, i), b.links[j][2], m["ideal"][j]["K"][i], N_, whole, b.pay.K[j][i]) for i in range(3 * W_)] for j in b.others}
        o = yield from s.ask(b, "trees", dict(to={j: [x[1] for x in made[j]] for j in b.others}), "got")
        b.sent, b.strings, b.tw, b.whole = o["got"], m["ideal"], tw, whole
        got = {j: [unfold(tw(j, s.name, i), int(b.u[i]), m["ideal"][j]["M"][i], o["got"][j][i], N_, whole, b.pay.M[j][i]) for i in range(3 * W_)] for j in b.others}
        b.nodes = {j: [g[1] for g in got[j]] for j in b.others}
        x = np.zeros((3 * W_, 2 ** DEPTH), np.int64)
        x[np.arange(3 * W_), b.u] = b.v
        b.made = made
        full = Auth(x[:, :N_].ravel(), {j: np.concatenate([g[0][:N_] for g in got[j]]) for j in b.others}, {j: np.concatenate([g[0][:N_] for g in made[j]]) for j in b.others})
        b.sets = [full[i * W_ * N_:(i + 1) * W_ * N_] for i in range(3)]
        Y = vander(ROOTS, N_)
        at = np.einsum("kzy->yzk", np.array([[mm(Y, b.code[k, z]) for z in range(T_)] for k in range(CE)]))
        E = (at[:, :, :, None] * vander(ZS, T_)[None, :, None, :] % q)[..., None] * Y[:, None, None, None, :] % q
        E = E.reshape(N_ * T_, W_ * N_)
        b.lane, b.mask, b.used = b.sets[0].lin(E), Auth.cat([b.sets[1].lin(E), b.sets[2].lin(E)]), 0

    def column(s, b, r, z):
        """The matrix that reads the polynomial of column z at the point r from a set."""
        pw = powers(r, N_)
        out = [kmul(mm(b.code[k, z], pw), pw) * pow(ZS[z], i, q) % q for k in range(CE) for i in range(T_)]
        return np.concatenate(out).T

    def multiply(s, b, use, jobs):
        """Products on encoded digits, with the tie. jobs[j] = (vector that the party sends or None, its values as receiver or None, length of the partner's vector, tagged).
        A vector with tags is an Auth, whose keys the receiver reads. Gives shares of value times vector, for each role."""
        count = lambda j: -(-(23 * jobs[j]["m"] + SLACK) // 4)
        dig = {j: s.net.rng.integers(0, 16, count(j)) for j in jobs if jobs[j]["values"] is not None}
        m = yield from s.ask(b, "digits " + use, dict(ideal={j: dict(d=dig.get(j), send=jobs[j]["send"] is not None, size=jobs[j]["n"] + 2, asked=count(j), keeps=s.keeps("encoding length")) for j in jobs}), "ideal")
        dig = {j: d[:len(m["ideal"][j]["w"])] for j, d in dig.items()}
        pad = {(j, h): s.masks(b, 2) for j in b.S for h in b.S if j != h}
        full = {j: np.concatenate([jobs[j]["send"], pad[s.name, j].x * s.form("pad")]) for j in jobs if jobs[j]["send"] is not None}
        c = yield from s.ask(b, "digits fix " + use, dict(to={j: (full[j] - m["ideal"][j]["u"]) % q if j in full else None for j in b.others}), "got")
        [shaped([c["got"][j]], (len(d), jobs[j]["n"] + 2)) for j, d in dig.items()]
        coin = yield from s.toss(b, "tie/" + use, True)
        wt = {j: np.concatenate([draw(coin[j], jobs[j]["n"], 2), np.eye(2, dtype=np.int64) * s.form("pad")]) for j in jobs}
        tags = lambda j, pair, f: mm(wt[j].T, np.concatenate([getattr(jobs[j]["auth"], f)[j], getattr(pad[pair], f)[j]])) if jobs[j]["auth"] is not None else None
        o = yield from s.ask(b, "tie " + use, dict(to={j: (mm(full[j], wt[j]), mm(m["ideal"][j]["v"], wt[j]), tags(j, (s.name, j), "M")) if j in full else None for j in b.others}), "got")
        [shaped([o["got"][j]], (2,), (len(d), 2)) for j, d in dig.items()]
        w = {j: (m["ideal"][j]["w"] + d[:, None] * c["got"][j]) % q for j, d in dig.items()}
        s.need(tie_digits=lambda: all(np.array_equal(mm(w[j], wt[j]), (o["got"][j][1] + d[:, None] * o["got"][j][0]) % q) for j, d in dig.items()),
               tie_tags=lambda: all(jobs[j]["auth"] is None or np.array_equal(o["got"][j][2], tagged(s.delta, tags(j, (j, s.name), "K"), (o["got"][j][0] - mm(jobs[j].get("shift", np.zeros(jobs[j]["n"], np.int64)), wt[j][:-2])) % q)) for j in dig))
        coin = yield from s.toss(b, "rows/" + use, True)
        g = lambda j, f: draw(coin[j], jobs[j]["m"], len(m["ideal"][j][f]))
        o = yield from s.ask(b, "encoded " + use, dict(to={j: (jobs[j]["values"] - mm(g(j, "w"), dig[j])) % q if j in dig else None for j in b.others}), "got")
        [shaped([o["got"][j]], (jobs[j]["m"],)) for j in full]
        b.encoded = {j: (g(j, "v"), o["got"][j]) for j in full}
        return ({j: mm(g(j, "w"), w[j][:, :-2]) for j in dig}, {j: (o["got"][j][:, None] * full[j][:-2] - mm(g(j, "v"), m["ideal"][j]["v"][:, :-2])) % q for j in full})

    def products(s, b):
        u, v, light = b.u[:W_], b.v[:W_], b.plan["setup"] == "light"
        zero = np.zeros((W_, W_, LP), np.int64)
        if light:      # adder, vector OLE and trees are one ideal step, in which a partner may add a vector on the leaf of the point
            m = yield from s.ask(b, "product", dict(ideal={j: dict(u=u, v=v, err=s.alter("leaf error", zero, b, j)) for j in b.others}), "ideal")
        else:
            low = lambda j: s.name < j      # the lower party is the receiver, and its points are the rows
            got, gave = yield from s.multiply(b, "pay", {j: dict(m=W_, n=W_, values=v if low(j) else None, send=None if low(j) else s.alter("payloads", v, b, j), auth=b.pay[:W_]) for j in b.others})
            seed = yield from s.toss(b, "point")
            b.rho = next(r for i in range(99) for r in [draw(H(seed, i), LP)] if not s.form("good point") or good(r))
            gam = {j: s.field(W_, LP) for j in b.others}
            m = yield from s.ask(b, "product", dict(ideal={j: dict(u=u, pay=(got | gave)[j], gam=gam[j], rho=b.rho, err=s.alter("leaf error", zero, b, j)) for j in b.others}), "ideal")
            if "trees checked" not in b.skips:
                yield from s.check_trees(b)
            if "rows first" not in b.skips:
                yield from s.check_rows(b, gam, m["ideal"])
        S = np.zeros((CE, CE, T_, 2 * N_), np.int64)
        for i in range(W_):
            for k in range(W_):
                cell = S[i // T_, k // T_, (i + k) % T_]
                cell[(u[i] + u[k]) % (2 * N_)] += v[i] * v[k] % q
                cell += 2 * sum(m["ideal"][j]["share"][i, k] for j in b.others)
        S %= q
        poly = lambda f, g: np.convolve(f, g) % q
        b.sq = np.array([sum(poly(poly(b.code[k, z], b.code[l, z]), mm([pow(ZS[z], e, q) for e in range(T_)], S[k, l])) for k in range(CE) for l in range(CE)) % q for z in range(T_)])
        b.sq = np.pad(b.sq, ((0, 0), (0, 2)))
        b.squares = lambda: mm(vander(ROOTS, 4 * N_), b.sq.T).ravel()

    def points(s, b, r, sets=3):
        """The values payload times r to the place, for each point apart, with the tags of the trees."""
        pw = powers(r, N_).T
        return Auth.cat([b.sets[i // W_][i % W_ * N_:(i % W_ + 1) * N_].lin(pw) for i in range(sets * W_)])

    def check_trees(s, b):
        V = s.points(b, b.rho) - s.masks(b, 3 * W_ * LP)
        m = yield from s.ask(b, "trees open", dict(all=V.x), "all")
        shaped(m["all"].values(), V.x.shape)
        yield from s.bound_tags(b, "trees", V.M, {j: tagged(s.delta, V.K[j], m["all"][j]) for j in b.others})

    def check_rows(s, b, gam, trees):
        coin = yield from s.toss(b, "chi", True)
        chi = {j: draw(coin[j], 2, W_, LP) for j in b.others}      # chi[j][0] weighs the points of the higher party, chi[j][1] those of the lower
        zeta, u, sides = pow(G, (q - 1) // LP, q), b.u[:W_], {j: [] for j in b.others}
        basis = np.eye(LP, dtype=np.int64)
        cross = kmul(basis[:, None], basis[None])
        fold = lambda M: np.einsum("cie,cef->if", M.reshape(LP, W_, LP), cross) % q      # shares of Y times each entry
        pw = powers(b.rho, 2 * N_)
        own = lambda j: chi[j][int(s.name < j)]
        lanes = []
        for k in range(LP):
            theta = b.rho * pow(zeta, k, q) % q
            P, long = s.points(b, theta, 1), powers(theta, 2 * N_)
            lanes.append(("row%d" % k, P.x.reshape(W_, LP), lambda j, P=P: P.x.reshape(W_, LP), P, {j: mm(trees[j]["share"], long) for j in b.others}))
        sigma = pw[::LP]
        check = {j: kmul(trees[j]["lane"], sigma).sum(2) % q for j in b.others}
        lanes.append(("gamma", None, lambda j: pw[u], None, check))
        lanes.append(("place", None, lambda j: kmul(gam[j], pw[u]), None, None))
        acc = {}
        for name, vec, entry, auth, Z in lanes:
            send = lambda j: (vec if vec is not None else kmul(gam[j], pw[u]) if name == "gamma" else pw[u]).ravel()
            got, gave = yield from s.multiply(b, name, {j: dict(m=LP, n=W_ * LP, values=kmul(own(j), entry(j)).sum(0) % q, send=send(j), auth=auth) for j in b.others})
            for j in b.others:
                if Z is not None:      # rows of the own points, then rows of the partner's points
                    low = s.name < j
                    acc[j] = [kmul(Z[j], chi[j][int(not low)][None]).sum(1) % q, kmul(Z[j], own(j)[:, None]).sum(0) % q]
                acc[j] = [(acc[j][0] - fold(gave[j])) % q, (acc[j][1] - fold(got[j])) % q]
                if name != "gamma":
                    sides[j] += acc[j] if s.name < j else [-acc[j][1] % q, -acc[j][0] % q]
        sides = {j: s.alter("side", np.array(v), b, j) for j, v in sides.items()}
        com = {j: s.commit(b, "side", sides[j], j) for j in b.others}
        c = yield from s.ask(b, "side commit", dict(to={j: v[0] for j, v in com.items()}), "got")
        s.need(side_bound=lambda: all(v is not None for v in c["got"].values()))
        o = yield from s.ask(b, "side open", dict(to={j: (com[j][1], sides[j]) for j in b.others}), "got")
        s.need(sides_equal=lambda: all(np.array_equal(o["got"][j][1], sides[j]) and (c["got"][j] is None or s.opens(b, j, "side", c["got"][j], o["got"][j][0], sides[j], s.name)) for j in b.others))

    def from_transfers(s, b, use):
        """Whole helpers in K, from all products of two polynomials."""
        f, pts = s.masks(b, 2 * (T_ + 1)), tuple(range(2 * T_ + 1))
        low = lambda j: s.name < j
        got, gave = yield from s.multiply(b, "help " + use, {j: dict(m=len(f), n=len(f), values=f.x if low(j) else None, send=None if low(j) else f.x, auth=f) for j in b.others})
        ext, basis = mm(vander(pts, T_ + 1), interpolate(pts[:T_ + 1])), np.eye(2, dtype=np.int64)
        mine = mm(ext, f.x.reshape(-1, 2))
        share = kmul(mine, mine)
        for M in (got | gave).values():
            cross = np.einsum("xcye,cef->xyf", M.reshape(T_ + 1, 2, T_ + 1, 2), kmul(basis[:, None], basis[None])) % q
            share = (share + 2 * np.array([mm(row, np.array([mm(row, c) for c in cross])) for row in ext])) % q
        mask = s.masks(b, 2 * len(pts))
        o = yield from s.opened(b, "help bind " + use, share.ravel() - mask.x)
        seed = yield from s.toss(b, "outside/" + use)
        r = next(r for i in range(99) for r in [draw(H(seed, i), 2)] if r[1])
        read = lambda count: np.concatenate([mulmat(w) for w in mm(interpolate(pts[:count]).T, powers(r, count))], 1)
        v = yield from s.shown(b, "helpers@" + use, Auth.cat([f.lin(read(T_ + 1)), (mask + o).lin(read(len(pts)))]))
        s.need(helper_square=lambda: np.array_equal(kmul(v[:2], v[:2]), v[2:]))
        return dict(whole=True, a=f[2:], sq=(mask + o)[2:2 * T_ + 2])

    def point_test(s, b, name, r, wt, claim, held, more=None, first=False):
        X = Auth.cat([b.sets[0].lin(s.column(b, r, z)) for z in range(T_)])
        three = (0, 1, 2)
        if not held.get("whole"):
            X = X.lin(np.kron(np.eye(T_, dtype=np.int64), vander(three, 2)))
        b.tested = X
        d = yield from s.opened(b, "d " + name, (X - held["a"]).x, (X - held["a"]).c)
        rel = X - held["a"] - d if more is None else Auth.cat([X - held["a"] - d, more])
        coin = yield from s.toss(b, "zero/" + name)
        W0 = rel.lin(draw(coin, len(rel), 2).T)
        if held.get("whole"):
            dd = d.reshape(T_, 2)
            sq = Auth.cat([held["a"][2 * z:2 * z + 2].lin(mulmat(2 * dd[z] % q)) for z in range(T_)]) + held["sq"] + kmul(dd, dd).ravel()
        else:
            back = mm(np.array([[1, 0, G], [0, 1, 0]]), interpolate(three))
            sq = (held["a"] * (2 * d) + held["sq"] + d * d).lin(np.kron(np.eye(T_, dtype=np.int64), back))
        W = claim - sq.lin(np.concatenate([mulmat(w) for w in wt], 1))
        tag = "%s%d" % (name, b.part)
        v = yield from s.shown(b, "W0@" + tag, W0, first)
        if "W0 first" not in b.skips:
            s.need(zero_W0=not v.any())
        v1 = yield from s.shown(b, "W@" + tag, W, first)
        s.need(zero_W0=not v.any(), zero_W=not v1.any())

    def seed_check(s, b):
        coin = yield from s.toss(b, "r0")
        r, wt = draw(H(coin, 0), 2), draw(H(coin, 1), 2, T_, 2)
        mask = s.masks(b, 2 * T_ + 4)
        sums = Auth.cat([b.sets[1 + i].lin(sum(mm(mulmat(wt[i, z]), s.column(b, r, z)) for z in range(T_)) % q) for i in (0, 1)]) - mask[2 * T_:]
        o = yield from s.opened(b, "seed bind", np.concatenate([mm(b.sq, powers(r, 4 * N_)).ravel() - mask.x[:2 * T_], sums.x]))
        chi = draw((yield from s.toss(b, "chi0")), T_, 2)
        claim = (mask[:2 * T_] + o[:2 * T_]).lin(np.concatenate([mulmat(w) for w in chi], 1))
        yield from s.point_test(b, "seed", r, chi, claim, b.helpers["seed"], sums - o[2 * T_:], True)

    def circuit(s, b):
        """Step 5 on a small circuit. Columns 0 and 1 hold single squares, and columns 2 and 3 differences."""
        size = N_ // b.plan["parts"]
        b.rows = rows = list(range(b.part * size, (b.part + 1) * size))
        single, pairs = [y * T_ + z for y in rows for z in (0, 1)], [y * T_ + 2 for y in rows]
        b.claims, b.linear, b.sqs = {}, [], s.alter("squares", b.squares(), b)
        def mask(count): b.used += count; return b.mask[b.used - count:b.used]
        def cut(pool, count): out = pool[:count]; del pool[:count]; return out

        def show(kind, items):
            """items: (authenticated vector, lanes or None, factor of the square, difference). Records the claims."""
            sq = lambda ls, diff: (b.sqs[ls] - (b.sqs[np.array(ls) + 1] if diff else 0)) % q
            share = np.concatenate([(V.x + (0 if ls is None else A64(k) * sq(ls, diff))) % q for V, ls, k, diff in items])
            o = yield from s.opened(b, "%s@%d" % (kind, b.part), share, np.concatenate([V.c for V, *_ in items]))
            out, at = [], 0
            for V, ls, k, diff in items:
                g = o[at:at + len(V)]
                at += len(V)
                out.append(g)
                if ls is None:
                    b.linear.append(V - g)
                else:
                    C = (-V + g) * [inv(x) for x in np.broadcast_to(A64(k), len(V))]
                    b.claims |= {l: C[i] for i, l in enumerate(ls)}
            return out
        zero = lambda count: b.lane[:count] * 0
        nxt = lambda ls: [l + 1 for l in ls]
        bits, nu, hl = cut(single, 16), cut(single, 4), cut(single, 6 + 12 * b.plan["stock"])
        kp, ep = cut(pairs, 6), cut(pairs, 2)
        M, al, al2 = mask(10), mask(len(hl)), mask(len(hl))
        ev = vander((0, 1, 2), 2)
        X, Y = Auth.cat([M[4:6].lin(ev)] * 2), M[:4].lin(np.kron(np.eye(2, dtype=np.int64), ev))
        g, o1, d, d2, spare, _ = yield from show("r1", [(zero(16), bits, 1, 0), (b.lane[hl] - al, None, 0, 0), ((X + Y) * HALF - b.lane[kp], None, 0, 0), ((X - Y) * HALF - b.lane[nxt(kp)], None, 0, 0),
                                                        (zero(len(single)), single, 1, 0), (zero(len(pairs)), pairs, 1, 1)])
        s.need(square_form=lambda: all(x and is_square(x) for x in g) and all(is_square(x) for x in spare))
        B = b.lane[bits] * [inv(2 * square_root(x)) if x and is_square(x) else 0 for x in g] + HALF
        km, EX, EY = mask(6), B[[6, 14]] + 1, B[[7, 15]] * 2 + 1
        f, f2 = [2, 4, 10, 12], [3, 5, 11, 13]
        e, o2, ok, h, h2 = yield from show("r2", [(B[f] + B[f2] - b.lane[nu], None, 0, 0), (b.lane[hl] * (-2 * o1) + o1 * o1 - al2, hl, 1, 0),
                                                  (b.lane[kp] * (2 * d) - b.lane[nxt(kp)] * (2 * d2) + (d * d - d2 * d2) - km, kp, 1, 1),
                                                  ((EX + EY) * HALF - b.lane[ep], None, 0, 0), ((EX - EY) * HALF - b.lane[nxt(ep)], None, 0, 0)])
        xi, xm, em, m = mask(4), mask(4), mask(2), B[[0, 1, 8, 9]]
        prod = (b.lane[nu] * (2 * e - 1) + (e * e - e)) * HALF
        ox, oe = yield from show("r3", [((xi - m).lin(np.kron(np.eye(2, dtype=np.int64), b.A)) + prod - xm, nu, HALF, 0), (b.lane[ep] * (2 * h) - b.lane[nxt(ep)] * (2 * h2) + (h * h - h2 * h2) - em, ep, 1, 1)])
        back = mm(np.array([[1, 0, G], [0, 1, 0]]), interpolate((0, 1, 2)))
        b.key = dict(M=M, mm=(km + ok).lin(np.kron(np.eye(2, dtype=np.int64), back)), mult=mask(2))
        group = lambda i, k: dict(a=al[i:i + k], sq=(al2 + o2)[i:i + k], S=b.S, b=b, part=b.part, spent=False)
        b.keyhelp = getattr(b, "keyhelp", []) + [group(0, 6)]
        s.stock |= {(b.name, b.part, i): group(6 + 12 * i, 12) for i in range(b.plan["stock"])}
        b.new = [dict(b=b, part=b.part, xi=xi[2 * i:2 * i + 2], x=(xm + ox)[2 * i:2 * i + 2], E=(em + oe)[i], m=m[2 * i:2 * i + 2], spent=False, ready=False) for i in (0, 1)]
        b.mu, b.qmask = mask(2), mask
        b.book.append((b.claims, b.linear))

    def final(s, b):
        coin = yield from s.toss(b, "weights")
        w, lin = draw(H(coin, 0), 3, 2), Auth.cat(b.linear)
        if b.plan["shared"]:
            w[1] = w[0]
        b.wt = wt = np.array([w[0], w[1], w[2], -w[2] % q])
        b.lw = draw(H(coin, 1), len(lin), 2)
        R = [sum((b.claims[y * T_ + z].lin(w[z][:, None]) for z in (1, 2)), b.claims[y * T_].lin(w[0][:, None])) for y in b.rows]
        R[0] = R[0] + lin.lin(b.lw.T)
        ys = tuple(ROOTS[y] for y in b.rows)
        Q = s.alter("Q", mm(divider(ys), mm(b.sq.T, wt)), b)
        if b.plan["form"] == "bind":
            mask = b.qmask(Q.size)
            o = yield from s.opened(b, "Q@%d" % b.part, Q.ravel() - mask.x)
            r = draw(H((yield from s.toss(b, "r1")), 0), 2)
            Qr = (mask + o).lin(np.concatenate([mulmat(x) for x in powers(r, len(Q))], 1))
        else:
            r, y, later = yield from s.hash_form(b, Q)
            Qr = -b.mu + y
        pw = powers(r, len(ys) + 1)
        at = mm(interpolate(ys).T, pw[:-1])
        claim = Qr.lin(mulmat(mm(vanishing(ys), pw))) + Auth.cat(R).lin(np.concatenate([mulmat(x) for x in at], 1))
        yield from s.point_test(b, "final", r, wt, claim, b.helpers["final%d" % b.part])
        if b.plan["form"] == "hash" and "columns wait" not in b.skips:
            yield from later
        b.passed.add(b.part)

    def hash_form(s, b, Q):
        P = np.zeros((RUN * RUNS, 2), np.int64)
        P[:len(Q)] = Q
        P[0] = (P[0] + b.mu.x) % q
        data = [np.concatenate([P[RUN * a:RUN * a + RUN, c], s.field(OPEN)]) for a in range(RUNS) for c in (0, 1)] + list(s.field(4, ROW))
        rows = mm(interpolate(DATA), np.array(data).T)
        table = s.alter("table", at_columns(rows), b)
        leaves = [s.commit(b, ("column", b.part, i), table[i]) for i in range(4 * ROW)]
        tree = merkle([x[0] for x in leaves])
        root = (yield from s.ask(b, "root@%d" % b.part, dict(all=tree[-1][0]), "all"))["all"]
        coin = yield from s.toss(b, "r1")
        r, eye = draw(H(coin, 0), 2), np.eye(2, dtype=np.int64)
        pw = powers(r, RUN * RUNS)
        test, point = np.concatenate([draw(H(coin, 1), 8, 2), eye]), np.concatenate([kmul(pw[RUN * a], eye) for a in range(RUNS)])
        lam = lambda row: kmul(at_data(row), pw[:RUN]).sum(0) % q
        named = (mm(rows, test), lam(mm(rows[:, :6], point)), lam(rows[:, 6:8]))
        b.form = dict(r=r, lam=lam, rows=rows, named=named, table=table, leaves=leaves, tree=tree)
        m1 = (yield from s.ask(b, "named@%d" % b.part, dict(all=named), "all"))["all"]
        coin = yield from s.toss(b, "b")
        beta = next(x for i in range(99) for x in [draw(H(coin, i), 2)] if x.any())
        b.form["beta"], both = beta, np.concatenate([point, kmul(beta, eye)])
        m2 = (yield from s.ask(b, "row@%d" % b.part, dict(all=mm(rows[:, :8], both)), "all"))["all"]
        s.need(row_length=lambda: all(len(m1[j][0]) == len(m2[j]) == ROW for j in b.others),
               row_value=lambda: all(np.array_equal(lam(m2[j]), (m1[j][1] + kmul(beta, m1[j][2])) % q) for j in b.others))
        y = (sum(m1[j][1] for j in b.others) + (named[1] if s.keeps("own named") else m1[s.name][1])) % q

        def later():
            cols = columns((yield from s.toss(b, "columns")))
            m = (yield from s.ask(b, "columns@%d" % b.part, dict(all=[(i, table[i], leaves[i][1], path(tree, i)) for i in cols]), "all"))["all"]
            for j in b.others:
                at = cols if s.keeps("column place") else [x[0] for x in m[j]]
                if len(m[j]) != OPEN:
                    raise Refused("fields")
                sym = np.array([x[1] for x in m[j]])
                s.need(column_path=lambda: all(climb(H("com", s.names(b, j, ("column", b.part, i)), x[2], x[1]), i, x[3]) == root[j] for i, x in zip(at, m[j])),
                       test_row=lambda: np.array_equal(at_columns(m1[j][0])[at], mm(sym, test)), point_row=lambda: np.array_equal(at_columns(m2[j])[at], mm(sym[:, :8], both)))
        return r, y, later()

    def zero_share(s, b, label, count, m=q):
        part = lambda j: draw(H(s.st["pairs"][j], label, b.name, b.part, b.dg), count) % m * (1 if s.name < j else -1)
        return sum(part(j) for j in b.others) * s.form("zero shares") % m

    def load(s, b):
        """Step 7."""
        M, xs, eye = b.key["M"], list(b.places.values()), np.eye(2, dtype=np.int64)
        field = (weight(b.places[s.name], xs, q) * s.st["sh"] - M.x + s.zero_share(b, "load", 10)) % q
        b.weak = weight(b.places[s.name], xs, q2)
        m = yield from s.ask(b, "load@%d" % b.part, dict(sum=field), "sum", "helpers")
        held = b.keyhelp[b.part if s.form("key helpers") else m["helpers"]]
        while True:
            D = m["sum"]
            shaped([D], (10,))
            L = M + D
            for i, a in enumerate(b.new):
                s.attempts[b.name, b.part, i] = a | dict(s1=L[:2], dg=None)
            dh, dc = D[:4].reshape(2, 2), D[4:6]
            gap = Auth.cat([b.key["mm"][2 * i:2 * i + 2] + M[2 * i:2 * i + 2].lin(mulmat(dc)) + M[4:6].lin(mulmat(dh[i])) + kmul(dc, dh[i]) - L[6 + 2 * i:8 + 2 * i] for i in (0, 1)])
            b.kw = w = draw((yield from s.toss(b, "key")), 2, 2)
            ev = vander((0, 1, 2), 2)
            X = gap.lin(np.concatenate([mulmat(x) for x in w], 1)).lin(ev)
            Y = (b.key["mult"] if s.form("multiplier") else b.key["mult"] * 0 + [1, 0]).lin(ev)
            d = yield from s.shown(b, "key d@%d" % b.part, Auth.cat([(X + Y) * HALF, (X - Y) * HALF]) - held["a"])
            m = yield from s.ask(b, "go@%d" % b.part, {}, "sum")
            if m["sum"] is None:
                break
            s.need(load_once=False)
        sq = held["a"] * (2 * d) + held["sq"] + d * d
        v = yield from s.shown(b, "key product@%d" % b.part, (sq[:3] - sq[3:]).lin(mm(np.array([[1, 0, G], [0, 1, 0]]), interpolate((0, 1, 2)))))
        s.need(zero_product=not v.any())
        for i in (0, 1):
            s.attempts[b.name, b.part, i] |= dict(ready=b.part in b.passed, dg=b.dg)
        b.loaded = getattr(b, "loaded", set()) | {b.part}

    def approve(s, message, S): s.approved.add((s.kd, tuple(S), message))

    def sign(s, attempts, message, mu=None, t=None):
        """A request on a list of attempts. mu and t are copies that the party drops."""
        attempts = [tuple(k) for k in attempts]
        held = [s.attempts.get(k) for k in attempts]
        if not held or not rising(attempts) or any(a is None or a["b"] is not held[0]["b"] or not s.live(a["b"]) for a in held):
            raise Refused("not held")
        s.need(approved=(s.kd, held[0]["b"].S, message) in s.approved, ready=all(a["ready"] for a in held), unspent=not any(a["spent"] for a in held))
        [a.update(spent=True) for a in held]
        b = Run()
        vars(b).update(vars(held[0]["b"]))
        batch, b.name = b.name, H("request", b.name, attempts, s.fresh())
        s.runs[b.name] = b
        mu = H("mu", s.st["rho"], s.st["t"], message) if s.form("mu formed") or mu is None else mu
        t = s.st["t"] if s.form("t stored") or t is None else A64(t)
        bound = (batch, attempts, mu if s.form("message in tags") else 0)
        b.dg, local, b.name = H("sign", [a["dg"] if a["ready"] else 0 for a in held], bound), b.name, batch
        b.live = local
        if not s.form("request digest"):
            b.shared = held[0]["b"]
        E = yield from s.shown(b, "E@", Auth.cat([a["E"] for a in held]), bound=bound)
        [a.update(c=challenge(mu, E[i:i + 1]), seen=E[i:i + 1]) for i, a in enumerate(held)]
        A = matrix(s.st["rho"])
        v = yield from s.shown(b, "psi@", Auth.cat([x for a in held for x in (a["xi"] + a["s1"] * a["c"], a["x"] - (-a["s1"].lin(A) + t) * a["c"])]), bound=bound)
        v = v.reshape(-1, 4)
        fit = [passes(x) or not s.keeps("public test") for x in v]
        if not all(fit) and not s.form("no refusal"):
            raise Refused("rejected")
        fit = fit if s.form("release apart") else [any(fit)] * len(fit)
        if any(fit):
            yield "release", {k: dict(m=a["m"].x, c=a["m"].c, psi=x, challenge=a["c"]) for k, a, x, f in zip(attempts, held, v, fit) if f}
        yield "done", {}


def good(r):
    """The public test of the point in step 3 of section 4."""
    pw = powers(r, 2 * N_)
    back = powers(kinv(r), 2 * N_)[1:] if r.any() else pw
    vals = {tuple(x * e % q) for x in np.concatenate([pw, back]) for e in (1, q - 1)}
    sg = powers(pw[LP], 2 * N_ // LP + 1)
    return len(vals) == 2 * (4 * N_ - 1) and all(not len(solve(sg[[0, 1, D, D + 1]].T)) for D in range(2, 2 * N_ // LP, 2))


@functools.cache
def vanishing(ys): return functools.reduce(lambda f, y: np.convolve(f, [-y % q, 1]) % q, ys, np.array([1], np.int64))


@functools.cache
def divider(ys):
    """The matrix that gives the quotient by the product of Y - y."""
    f, rest, out = vanishing(ys), np.eye(4 * N_, dtype=np.int64), np.zeros((4 * N_ - len(ys), 4 * N_), np.int64)
    for e in range(4 * N_ - 1, len(ys) - 1, -1):
        out[e - len(ys)] = rest[e]
        rest[e - len(ys):e + 1] = (rest[e - len(ys):e + 1] - f[:, None] * rest[e] % q) % q
    return out


def columns(coin):
    out, i = [], 0
    while len(out) < OPEN:
        x, i = int.from_bytes(H(coin, i)[:4], "big") % (4 * ROW), i + 1
        out += [x] * (x not in out)
    return out


def challenge(mu, E): return 1 + H("challenge", mu, E)[0] % 16
def passes(v): return bool(v[0] < q // 2 and v[2] < q // 2)      # stands for the windows of the public test


class World(Net):
    """The coordinator, the ideal parts and the view. Honest parties speak first in each round."""

    def setup(n, N, T, corrupt):
        n.disk = keygen(n, N, T)
        n.p, n.link, n.view, n.hook, n.bad = {}, {}, {}, {}, set(corrupt)
        return n

    def party(n, j):
        if j not in n.p:
            n.p[j] = Signer(n, n.disk[j], j in n.bad)
        return n.p[j]

    def run(n, gens, until=None, on=None):
        """Drives generators {party: generator} round by round. on(kind, party, reply) may change a reply. Stops before the reply to the round until. Gives the parties that are done."""
        state = gens if isinstance(gens, list) else [gens, {j: None for j in gens}]
        gens, reply = state
        n.state = state
        while True:
            outs, kind = {}, None
            for j in sorted(gens, key=lambda j: j in n.bad):
                try:
                    k, outs[j] = gens[j].send(reply[j])
                except Refused as e:
                    n.refused.append((j, "step", e.args[0]))
                    if reply[j] is not None and (e.args[0] != "ended" or not n.p[j].keeps("late message")):
                        n.p[j].fail()
                    return set()
                if kind not in (None, k):
                    return set()
                kind = k
                n.view.setdefault(k, {})[j] = outs[j]
            if kind == "done":
                return set(gens)
            new = n.answer(kind, outs)
            for j in gens:
                reply[j] = on(kind, j, new[j]) if on else new[j]
            if kind == until:
                return set()

    def answer(n, kind, outs):
        out = {j: {} for j in outs}
        for j, o in out.items():
            some = next(iter(outs.values()))
            if "all" in some:
                o["all"] = {l: v["all"] for l, v in outs.items()}
            if "to" in some:
                o["got"] = {l: v["to"][j] for l, v in outs.items() if l != j}
            if "sum" in some:
                o["sum"] = sum(v["sum"] for v in outs.values()) % q
            if "ideal" in some:
                o["ideal"] = {}
            if kind.startswith("load"):
                o["helpers"] = int(kind[-1])
            if kind.startswith("go"):
                o["sum"] = None
        for a in outs:
            for b in outs:
                if a != b and b in outs[a].get("ideal", ()) and a in outs[b]["ideal"]:
                    getattr(n, kind.split()[0])(a, b, outs[a]["ideal"][b], outs[b]["ideal"][a], out[a]["ideal"].setdefault(b, {}), out[b]["ideal"].setdefault(a, {}), out)
        return out

    def base(n, a, b, x, y, oa, ob, out):
        if a < b:
            name = n.rng.bytes(16)
            n.link[name] = {a: x, b: y, "seed": n.rng.bytes(32)}
            out[a]["ideal"][b] = out[b]["ideal"][a] = name

    def vole(n, a, b, x, y, oa, ob, out):      # a holds the values, b the digits of its key; the streams read the tweak only
        L = n.link[x[0]]
        u, v = draw(H(L["seed"], a, x[1]), 2, 12, x[3])
        u2, v2 = draw(H(L["seed"], a, y[2]), 2, 12, x[3])
        oa |= dict(u=u, v=v)
        ob["w"] = (v2 + np.array(L[b][1] if x[4] else y[5])[:, None] * u2) % q      # the choices of the link, unless the grower takes new ones

    def cot(n, a, b, x, y, oa, ob, out):      # a gets random bits and strings, which read the name of the call only; b holds the offset; a corrupt chooser may name its strings
        L = n.link[x[0]]
        def made(call):
            raw = flow(17 * 3 * W_ * DEPTH, L["seed"], a, call)
            at = lambda i, l: raw[17 * (i * DEPTH + l):17 * (i * DEPTH + l + 1)]
            return [[(x[2] or {}).get((i, l)) or int.from_bytes(at(i, l)[:16], "big") for l in range(DEPTH)] for i in range(3 * W_)], np.array([[at(i, l)[16] & 1 for l in range(DEPTH)] for i in range(3 * W_)])
        (oa["M"], oa["r"]), (M, r) = made(x[1]), made(y[1])
        ob["K"] = [[m ^ int(bit) * L[b][0] for m, bit in zip(*z)] for z in zip(M, r)]

    def digits(n, a, b, x, y, oa, ob, out):      # a sends, b holds digits; a corrupt sender may ask for fewer digits
        if x["send"]:
            count = len(y["d"]) if y["keeps"] else min(len(y["d"]), x["asked"])
            u, v = n.rng.integers(0, q, (2, count, x["size"]))
            oa |= dict(u=u, v=v)
            ob["w"] = (v + y["d"][:count, None] * u) % q

    def product(n, a, b, x, y, oa, ob, out):
        if a < b:
            at = x["u"][:, None] + y["u"][None]
            full, i, k = np.zeros((W_, W_, 2 * N_ + 40), np.int64), *np.indices((W_, W_))
            full[i, k, at] = x["v"][:, None] * y["v"][None] % q if "v" in x else (x["pay"] + y["pay"]) % q
            for e in range(LP):
                full[i, k, at // LP * LP + e] += x["err"][..., e] + y["err"].transpose(1, 0, 2)[..., e]
            mask = n.rng.integers(0, q, (W_, W_, 2 * N_))
            oa["share"], ob["share"] = mask, ((full[..., :2 * N_] - mask) % q).transpose(1, 0, 2)
            if "gam" in x:
                lane, pw = np.zeros((W_, W_, 2 * N_ // LP + 10, LP), np.int64), powers(x["rho"], LP)
                lane[i, k, at // LP] = kmul(x["gam"][:, None] + y["gam"][None], pw[at % LP])
                mask = n.rng.integers(0, q, (W_, W_, 2 * N_ // LP, LP))
                oa["lane"], ob["lane"] = mask, ((lane[:, :, :2 * N_ // LP] - mask) % q).transpose(1, 0, 2, 3)

    def batch(n, S, name="L", helpers=None, until=None, on=None, ask=None, **more):
        pl = next(p for p in PLANS if p["name"] == name) if isinstance(name, str) else name
        uses = (["seed"] if pl["setup"] == "light" else []) + ["final%d" % i for i in range(pl["parts"])]
        req = dict(key=n.party(S[0]).kd, plan=pl, S=tuple(S), helpers=dict.fromkeys(uses, "transfers") | (helpers or {})) | more
        return n.run({j: n.party(j).batch(**wire(req | (ask or {}).get(j, {}))) for j in S}, until, on)

    def sign(n, S, attempt, message, until=None, on=None, ask=None, **more):
        """A request on one attempt, or on a list. Gives the releases of each party."""
        n.view.pop("release", None)
        many = isinstance(attempt, list)
        n.run({j: n.party(j).sign(**wire(dict(attempts=attempt if many else [attempt], message=message) | more | (ask or {}).get(j, {}))) for j in S}, until or "release", on)
        return {j: x if many else x[attempt] for j, x in n.view.get("release", {}).items()}
