"""The preparation of a party in proofs/freshet.md with the changes of section 7, for freshet_variants_inputs.py. Each step takes one message."""
import copy
import functools

import numpy as np

from _freshet_variants_values import draws, fit, fold
from _inputs_kit import H, Party, Refused, flow, rising, step, xor

KEPT = "net name corrupt i par lie sk vk keys at rec disk N f T D nu e rho lid terms pk tab entries s1 y t0 row col moved file".split()


def slots(nu): return [-1 - u for u in range(nu)]
def nu_of(par, f): return 1 if par["variant"] == "one" else 2 if f == 1 else 3
def locks(par): return (6, 6) if par["variant"] == "six" else (3, 1)
def rounds(par): return ["hello", "join", "deal", "check", "echo_deal", "spares", "echo_plan"] + ["test", "echo_list"] * (par["variant"] == "pairs") + ["open", "table"]
def count(terms): return -(-terms["views"] // terms["span"])


class Role(Party):
    def rule(s, name):
        """A rule on how a value is formed, which cheaters follow too when they run the code."""
        s.net.met.add(name)
        return name not in s.net.drop

    def G(s, *a, size=32): return flow(size, s.par["variant"] + s.par["form"] if s.rule("prefix") else "", *a)
    def kind(s, k): return k if k.startswith("plain") or not s.rule("context") else (k, s.par["variant"], s.par["form"])
    def list_id(s, keys): return s.G("list", keys, {k: v for k, v in s.par.items() if k not in ("variant", "form")} if s.par["variant"] != "base" and s.rule("values") else None)
    def valid(s, l, sig, k, *m): return l in range(1, len(s.keys) + 1) and s.net.valid(s.keys[l - 1], sig, s.kind(k), *m)

    def base(s, test):
        """A test of the base that no row changes."""
        if not (s.corrupt or test):
            raise Refused("base")

    def sort(s, deal, i):
        """Kept and spare lots of dealer i: one group of key lots for each key, then nonce lots."""
        par, k = s.par, count(s.terms)
        g, nk = np.random.default_rng(list(s.G("spares", deal, i))), 1 + par["xs"]
        key, y = [u * nk + int(g.integers(nk)) for u in range(k)], (k * nk + g.permutation(par["ny"] + par["xy"])).tolist()
        return dict(key=key, skey=[a for a in range(k * nk) if a not in key], sy=y[:par["xy"]], y=y[par["xy"]:])

    def nonces(s, P): return min(count(s.terms) * s.terms["block"] * (2 if s.par["variant"] == "pairs" else 1), len(P) * s.par["ny"] // s.D)

    def nonce(s, plan, P, lots, n):
        """Dealer, lot and rotation at each place of nonce n. A lot that does not exist is left out."""
        g = draws(s.D, 512, s.G("spins", plan, n))
        return [(P[x % len(P)], lots[P[x % len(P)]]["y"][x // len(P)], int(g[x % s.D])) for x in range(n * s.D, n * s.D + s.D) if x // len(P) < s.par["ny"]]

    def pairs(s, plan, P):
        g = np.random.default_rng(list(s.G("pairs", plan)))
        row = g.permutation(s.nonces(P)).tolist()
        return int(g.integers(512)), list(zip(row[0::2], row[1::2]))

    def lines(s, plan, P, g, pairs):
        """g and the pairs of round 8."""
        mine = s.pairs(plan, P)
        return mine[0] if s.keeps("g formed") or g is None else g, mine[1] if s.keeps("pairs formed") or pairs is None else pairs

    def serves(s, n, two):
        """The nonce that a number of the table names. A number past the pairs names no lot."""
        return n if s.par["variant"] != "pairs" or not s.rule("first only") else two[n][0] if 0 <= n < len(two) else 1 << 20

    def listed(s, plan, P, lots, pairs, void, i): return [a for j in void if j < len(pairs) for n in pairs[j] for d, a, _ in s.nonce(plan, P, lots, n) if d == i]

    def tested(s, pts):
        """The values under the test at degree f, and those under the test at degree e."""
        lock = pts["lock"] if s.rule("all twelve") or s.par["variant"] != "six" else pts["lock"][:, [0, 1, 2, 6]]
        low, high, one = [*pts["sd"].values(), *pts["op"].values(), pts["master"], lock], list(pts["x"].values()), s.par["variant"] == "one"
        low += high if one and s.rule("lots tested") else []
        return [np.concatenate([np.ravel(v) for v in part]) if part else np.zeros(0, np.int64) for part in (low, [] if one else high)]

    def scores(s, head, i, pts): return [[(pts["mask"][u][r] + s.net.dot(draws(len(v), s.net.m, s.G("weights", head, i, u, r)), v)) % s.net.m for r in range(2)] for u, v in enumerate(s.tested(pts))]

    def sums(s, dig, i, points):
        """Two sums with no mask. On forms they are left out, since one root has no coefficients to fold."""
        if s.net.el == 1 or not points:
            return np.zeros(2, np.int64)
        v = np.concatenate([np.ravel(x) for x in points])
        return np.array([s.net.dot(draws(len(v), s.net.m, s.G("spot", dig, i, r)), v) for r in range(2)])


def turn(*fields):
    """A round of the preparation. It comes once and in order, and a failed test ends the part."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **msg):
            number = rounds(s.par).index(f.__name__) + 1
            try:
                s.base(s.at is not None)
                s.need(order=s.at == number - 1)
                out = f(s, **msg)
            except Refused:
                s.at = None
                raise
            s.at = number
            return out
        return step(*fields)(run)
    return mark


class Dealer(Role):
    def __init__(s, net, i, par, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.par, s.lie, s.rec, s.moved, s.disk, s.file = i, par, {}, {}, {}, {}, None
        s.sk, s.vk = net.pair("sig")

    def begin(s, keys, terms): s.keys, s.terms, s.at, s.row = keys, dict(terms), 0, None
    def sign(s, k, *m): return s.net.sign(s.sk, s.kind(k), *m)
    def tags(s, d): return {l: s.G("echo", k, d) for l, k in s.out.items()}
    def holds(s, d, tags): return sum(tags.get(i) == s.G("echo", k, d) for i, k in s.into.items()) >= s.T - 1
    def point(s, i, a): return s.pts[i]["x"][a]
    def add(s, lots): return sum((s.net.spin(s.point(i, a), g) for i, a, g in lots), s.net.zero(s.nu)) % s.net.m
    def read(s): s.net.show([v for k, v in vars(s).items() if k not in ("net", "lie", "par")])

    @turn()
    def hello(s):
        s.base(len(s.keys) == s.par["N"])
        s.N = len(s.keys)
        s.f = (s.N - 1) // 3
        s.T, s.D, s.nu = s.N - s.f, s.f + 1, nu_of(s.par, s.f)
        s.e, s.rho, s.lid = s.f + s.nu - 1, s.G("rho", s.par["domain"]), s.list_id(s.keys)
        s.once, s.life = s.net.pair("sig")
        return s.life

    @turn("lives")
    def join(s, lives):
        t = s.terms
        s.base(len(lives) == s.N and lives[s.i - 1] == s.life and (t["span"] == t["block"] or s.par["variant"] == "clean" and t["span"] > t["block"]))
        s.need(at_most_L=t["block"] <= s.par["L"])
        s.lives, s.sid = lives, s.G("session", s.rho, s.lid, lives, t)
        s.kem = {i: s.net.pair("kem") for i in range(1, s.N + 1) if i != s.i}
        eks = {i: k[1] for i, k in s.kem.items()}
        return dict(keys=eks, sig=s.sign("join", s.sid, s.i, eks))

    @turn("joins")
    def deal(s, joins):
        net, par, nk, P = s.net, s.par, count(s.terms) * (1 + s.par["xs"]), list(range(1, s.N + 1))
        s.base(len(joins) >= s.T - 1 and all(l != s.i and s.valid(l, j["sig"], "join", s.sid, l, j["keys"]) for l, j in joins.items()))
        seed, after = s.fresh(), [1 + (s.i + u) % s.N for u in range(s.f)]
        share = lambda at, v, *label: net.move(at + after, P, np.concatenate([v, net.hidden(seed, (s.f,) + v.shape[1:], *label)]))
        low = lambda v, *label: share([0], v[None], *label)
        master, row, cm, back = net.hidden(seed, (net.short,), "master"), dict(x={}, sd={}, op={}), {}, {}
        for a in range(nk + par["ny"] + par["xy"]):
            sd, how = net.hidden(seed, (net.short,), "sd", a), s.lie.get(("lot", a), s.lie.get("lots", {}) if a >= nk else {})
            x, op, image = net.lot(s.sid, s.i, a, sd, par["ws"] if a < nk else par["wy"], s.nu, 0 if a < nk else par["bw"], how.get("vector"))
            row["sd"][a], row["x"][a] = low(sd, "a", a), share(slots(s.nu), x, "b", a)
            if a < nk:
                row["op"][a], cm[a], back[a] = low(op, "c", a), s.G("commit", s.sid, s.i, a, op), (image + net.pad(net.m, s.sid, s.i, a, op)) % net.m
            else:
                m = 1 << par["bw"]
                back[a] = ((image + how.get("body", 0) + net.pad(m, s.sid, s.i, a, op)) % m, xor(op, s.G("listed", s.sid, s.i, a, master, size=48)))
        s.own = net.hidden(seed, (s.D, s.terms["views"], sum(locks(par)), net.el), "rows")      # values at 0 to f
        rest = dict(master=low(master, "e"), lock=net.move(range(s.D), P, s.own))
        masks = [low(net.hidden(seed, (2,), "m"), "f"), share(slots(s.nu), net.hidden(seed, (s.nu, 2), "n"), "g")]
        true = lambda l: {k: {a: v[l - 1] for a, v in part.items()} for k, part in row.items()} | {k: v[l - 1] for k, v in rest.items()} | dict(mask=[v[l - 1] for v in masks])
        mine = {l: s.lie.get("points", lambda l, p: p)(l, true(l)) for l in P}
        s.out, s.into, parcels = {}, {}, {}
        for l in joins:
            ct, ss = net.encaps(joins[l]["keys"][s.i], s.fresh())
            s.out[l], parcels[l] = net.F(ss, "link", s.sid, s.i, l), (ct, net.box(net.F(ss, "stream", s.sid, s.i, l), mine[l]))
        head = dict(cm=H(cm), back=H(back), parcels={l: H(p) for l, p in parcels.items()})
        at = {l: s.scores(H(head), s.i, mine[l] if s.lie.get("scored") else true(l)) for l in P[:s.e + 1]}
        head["scores"] = [np.array([at[l][u] for l in P[:d + 1]]) for u, d in enumerate((s.f, s.e))]
        s.pts, s.cm, s.heads, s.flagged = {s.i: true(s.i)}, {s.i: cm}, {s.i: H(head)}, set(joins)
        seal, s.once = net.sign(s.once, s.sid, s.i, head), None
        return dict(head=head, seal=seal, cm=cm, back=back, parcels=parcels)

    @turn("fronts")
    def check(s, fronts):
        net = s.net
        for i, (head, seal, cm, parcel) in fronts.items():
            if i in s.flagged and net.valid(s.lives[i - 1], seal, s.sid, i, head) and head["parcels"].get(s.i) == H(parcel) and head["cm"] == H(cm):
                ss = net.decaps(s.kem[i][0], parcel[0])
                got = net.unbox(net.F(ss, "stream", s.sid, i, s.i), parcel[1])
                mine = s.scores(H({k: v for k, v in head.items() if k != "scores"}), i, got)
                if s.corrupt or len(head["scores"]) == len(mine) and all(len(v) == d + 1 for v, d in zip(head["scores"], (s.f, s.e))) and all(net.same(net.move(range(1, len(v) + 1), [s.i], v)[0], np.array(x)) for v, x in zip(head["scores"], mine)):
                    s.pts[i], s.cm[i], s.heads[i], s.into[i] = got, cm, H(head), net.F(ss, "link", s.sid, i, s.i)
        s.kem = None
        return sorted(s.pts)

    @turn("salt", "dealers")
    def echo_deal(s, salt, dealers):
        s.base(len(salt) == 32 and rising(dealers) and len(dealers) >= s.T and set(dealers) <= set(s.pts))
        s.dealers, s.deal_ = dealers, s.G("deal", s.sid, salt, dealers, [s.heads[i] for i in dealers])
        return s.tags(s.deal_)

    def pad(s, key):
        """One stream for the columns of a link. Without the rule it starts again at each view."""
        views, n = s.terms["views"], sum(locks(s.par))
        stride = n if s.rule("new pad") else 0
        v = s.net.hidden(key, (views * n, s.net.el), "column")
        return np.array([[v[u * stride + k] for k in range(n)] for u in range(views)])

    @turn("tags")
    def spares(s, tags):
        s.base(s.holds(s.deal_, tags))
        s.lots, base = {i: s.sort(s.deal_, i) for i in s.dealers}, s.dealers[:s.T]
        s.col = s.net.move(base, range(s.N + 1), [s.pts[b]["lock"] for b in base])      # values at X = 0 to N
        s.row = s.own if s.i in base else None
        out = {j: (s.col[j] + s.pad(k)) % s.net.m for j, k in s.out.items() if j not in base}
        shown = {i: v["skey"] + v["sy"] for i, v in s.lots.items()}
        return dict(lots={i: dict(sd=[s.pts[i]["sd"][a] for a in v], op=[s.pts[i]["op"][a] for a in s.lots[i]["skey"]], sums=s.sums(s.deal_, i, [s.point(i, a) for a in v])) for i, v in shown.items()},
                    columns={j: (v, s.G("stamp", s.out[j], v)) for j, v in out.items()})

    @step("got")
    def columns(s, got):
        s.base(s.at == 6 and s.row is None)
        vals = {l: (v - s.pad(s.into[l])) % s.net.m for l, (v, tag) in got.items() if l in s.into and tag == s.G("stamp", s.into[l], v)} | {s.i: s.col[s.i]}
        who = fit(s.net, fold(s.net, vals), s.f, 2 * s.f + 1)
        s.row = who and s.net.move(who[:s.D], range(s.D), [vals[l] for l in who[:s.D]])
        return bool(who)

    @turn("total", "K", "P")
    def echo_plan(s, total, K, P):
        s.base(len(total) == count(s.terms) and len(set(P)) == len(P) and set(P) <= set(s.dealers) and len(K) == s.D and rising(K) and set(K) <= set(P))
        s.total, s.K, s.P, s.plan, s.void, s.ld = total, K, P, s.G("plan", s.deal_, total, K, P), [], None
        return s.tags(s.plan)

    def masters(s): return dict(master={i: s.pts[i]["master"] for i in s.P}, op=[[s.pts[i]["op"][s.lots[i]["key"][k]] for i in s.K] for k in range(count(s.terms))])

    @turn("tags", "g?", "pairs?")
    def test(s, tags, g=None, pairs=None):
        s.need(hold_plan=s.holds(s.plan, tags))
        s.g, s.two = s.lines(s.plan, s.P, g, pairs)
        y = lambda n: s.add(s.nonce(s.plan, s.P, s.lots, n))
        if not s.rule("memory"):
            s.file = {k: copy.copy(v) for k, v in vars(s).items() if k not in ("net", "file")} | dict(at=8)
        return dict(v=[(y(n) + s.net.spin(y(m), s.g)) % s.net.m for n, m in s.two], early=None if s.rule("masters late") else s.masters())

    @turn("void", "salt")
    def echo_list(s, void, salt):
        s.need(list=rising(void) and all(0 <= j < len(s.two) for j in void), salt=len(salt) == 32)
        s.void, s.ld = void, s.G("void", s.plan if s.rule("list names plan") else None, void, salt)
        return s.tags(s.ld)

    @turn("tags", "lots?")
    def open(s, tags, lots=None):
        if s.par["variant"] != "pairs":
            s.base(s.holds(s.plan, tags))
            return s.masters()
        s.need(hold_list=s.holds(s.ld, tags))
        if s.keeps("opened lots") or lots is None:
            lots = {i: s.listed(s.plan, s.P, s.lots, s.two, s.void, i) for i in s.P}
        return s.masters() | dict(lots={i: dict(sd=[s.pts[i]["sd"][a] for a in v], sums=s.sums(s.ld, i, [s.point(i, a) for a in v])) for i, v in lots.items()})

    @step("dealer", "round", "lots?")
    def show(s, dealer, round, lots=None):
        """Points of spares or of listed lots. Roots and leaves are left out."""
        s.base(s.par["variant"] != "one" and s.at in range(6, len(rounds(s.par))) and dealer in s.dealers and round in ((6, 10) if s.par["variant"] == "pairs" else (6,)))
        s.need(show_on_hold=s.at >= round)
        if s.keeps("shown lots") or lots is None:
            lots = s.lots[dealer]["skey"] + s.lots[dealer]["sy"] if round == 6 else s.listed(s.plan, s.P, s.lots, s.two, s.void, dealer)
        return {a: s.point(dealer, a) for a in lots}

    @turn("ops", "entries")
    def table(s, ops, entries):
        """An entry is (number, shift, w1), or (number, w) for the shift, or (number, shift, w) for four salts."""
        net, t, kind = s.net, s.terms, s.par["variant"]
        keys = [[(i, s.lots[i]["key"][k]) for i in s.K] for k in range(count(t))]
        s.base(s.row is not None and len(entries) == t["views"] and len(ops) == len(keys) and all(len(o) == s.D and all(s.G("commit", s.sid, i, a, op) == s.cm[i][a] for (i, a), op in zip(ks, o)) for ks, o in zip(keys, ops)))
        used, size = [(v, e[0]) for v, e in enumerate(entries) if e], t["block"] if kind != "clean" or s.rule("block of L") else t["span"]
        second = kind == "pairs" and not s.rule("first only")      # numbers then name nonces
        inside, rise = all(0 <= n < (len(s.two) if kind == "pairs" and not second else s.nonces(s.P)) for _, n in used), rising([n for _, n in used])
        block = all(n // (size * (1 + second)) == v // t["span"] for v, n in used)
        if kind == "pairs":
            s.need(numbers=inside, rise=rise, off_list=all(not (n in s.two[j] if second else n == j) for j in s.void if j < len(s.two) for _, n in used), block=block)
        else:
            s.base(inside and rise and block)
        if kind in ("shift", "four"):
            s.need(length=all(e[-1].shape == net.shape and bool(((0 <= e[-1]) & (e[-1] < 1 << s.par["bw"])).all()) for e in entries if e))
        s.base(kind == "shift" or all(0 <= e[1][0] < 512 and 0 <= e[1][1] < 16 for e in entries if e))
        ts = [(x - sum(net.pad(net.m, s.sid, i, a, op) for (i, a), op in zip(ks, o))) % net.m for x, ks, o in zip(s.total, keys, ops)]
        s.pk, s.t0, s.s1 = [net.pk(s.rho, x) for x in ts], [net.t0(x) for x in ts], [s.add([(i, a, 0) for i, a in ks]) for ks in keys]
        s.y, s.entries = {v: s.add(s.nonce(s.plan, s.P, s.lots, s.serves(n, getattr(s, "two", None)))) for v, n in used}, entries
        hashed = entries if kind not in ("shift", "four") or s.rule("w in tab") else [e and e[:-1] for e in entries]
        s.tab = s.G("table", s.plan, s.ld if s.rule("table names list") else None, s.pk, t, s.dealers[:s.T], hashed, size=64)
        net.vouched[s.i] = [[(s.sid, i, a) for i, a in ks] for ks in keys]      # for the judge of a play, and read by no party
        if kind != "pairs" or s.keeps("erase"):
            [vars(s).pop(k) for k in set(vars(s)) - set(KEPT)]
        s.store()
        return s.sign("vouch", s.lid, s.pk, s.terms, s.tab)
