"""The party and the verifier of proofs/robust-lots.md, for robust_lots_inputs.py. Each step takes one message and makes the tests of the dealing."""
import copy
import functools

import numpy as np

from _inputs_kit import H, Party, Refused, flow, rising, step, wire, xor
from _robust_lots import matrix
from _robust_lots_values import draws

ROUNDS = ("hello", "join", "deal", "check", "echo_deal", "spares", "echo_plan", "test", "echo_list", "open", "show", "table")
AGAIN = {7: "one plan", 9: "one list"}
KEPT = "net name corrupt i par lie disk sk vk keys boss cache at past approved voted N f T D nu rho lid pk terms tab entries s1 y echoed sid".split()


def slots(nu): return [-1 - u for u in range(nu)]
def nu_of(f): return 3 if f == 3 else min(5, f + 1)
def prefix(rule, par): return "tested-%s/" % par["form"].lower() if rule("prefix") else ""
def rho(rule, par): return H(prefix(rule, par), "rho", par["domain"])
def commit(net, kind, sid, i, a, op): return H(kind, sid, i, a, np.reshape(op % net.m, -1))
def lid(rule, par, keys): return H(prefix(rule, par), "list", keys, {k: v for k, v in par.items() if k != "domain"} if rule("values") else None)
def context(keeps, par, kind): return ("tested", par["form"], kind) if keeps("context") else kind
def chain(view, rest): return view.to_bytes(8, "big") + rest


def sort(par, deal, i):
    """Kept and spare lots of dealer i. Key lots come first, then nonce lots, then coins."""
    g, nk, ny = np.random.default_rng(list(H("spares", deal, i))), 1 + par["xs"], par["ny"] + par["xy"]
    key, y, c = int(g.integers(nk)), (nk + g.permutation(ny)).tolist(), (nk + ny + g.permutation(par["nc"] + par["xc"])).tolist()
    return dict(key=key, skey=[a for a in range(nk) if a != key], sy=y[:par["xy"]], y=y[par["xy"]:], sc=c[:par["xc"]], c=c[par["xc"]:])


class Layout:
    """Batches, lines, rotations and coins of a plan (Q1). A lot that does not exist has the number None."""

    def __init__(s, par, D, P, lots, plan, row, keeps=lambda rule: True):
        s.P, s.D, s.lots, s.plan, (s.n, s.r, d, text, cap), s.keeps = P, D, lots, plan, row, keeps
        s.M = matrix(s.n, s.r, d, text) if isinstance(text, str) else text
        s.k = s.M.shape[1] - s.r
        s.nb = min(cap if keeps("cap") else 1 << 30, len(P) * (par["ny"] // s.r) // s.n)
        s.coins = min(s.k * s.nb, len(P) * par["nc"] // D)
        s.tests = [(b, s.k + y) for b in range(s.nb) for y in range(s.r)]

    def kept(s, i, kind, at):
        mine = s.lots.get(i)
        row = [] if mine is None else mine[kind] if kind == "c" or s.keeps("nonce lots") else [mine["key"]] + mine[kind]
        return row[at] if at < len(row) else None

    def batch(s, b): return [(i, [s.kept(i, "y", s.r * (x // len(s.P)) + g) for g in range(s.r)]) for x in range(b * s.n, b * s.n + s.n) for i in [s.P[x % len(s.P)]]]
    def coin(s, j): return [(i, s.kept(i, "c", x // len(s.P))) for x in range(j * s.D, j * s.D + s.D) for i in [s.P[x % len(s.P)]]]
    def listed(s, i, void): return [a for b in void for d, lots in s.batch(b) if d == i for a in lots if a is not None]

    def line(s, b, x, spins=None):
        """Lots of line x of batch b, each with its sign and rotation."""
        g = draws((s.n, s.r), 512, "spins", spins or s.plan, b, *([] if s.keeps("one rotation") else [x]))
        return [(i, lots[u], int(s.M[a, x, u]), int(g[a, u])) for a, (i, lots) in enumerate(s.batch(b)) for u in range(s.r) if s.M[a, x, u]]


def weights(net, dig, i, count, nu): return draws((2, count), net.m, "alpha", dig, i), draws((2,) + net.width(nu), net.m, "beta", dig, i)


def sums(net, dig, i, points, nu):
    """Two sums over these points, with no mask. On forms they are left out, since one root has no coefficients to fold."""
    if net.short == 1 or not points:
        return np.zeros(2, np.int64)
    al, be = weights(net, dig, i, len(points), nu)
    return np.array([sum(int(al[t, u]) * int((be[t] * x % net.m).sum()) for u, x in enumerate(points)) % net.m for t in range(2)])


def root(sid, i, l, leaves): return H("root", sid, i, l, leaves)
def leaf(sid, i, l, grain, point): return H("leaf", sid, i, l, grain, point)


def turn(number, *fields):
    """A round of the preparation. It comes once and in order, and a failed test ends the part. A second plan and a second list have names of their own."""
    def mark(f):
        @functools.wraps(f)
        def run(s, **msg):
            try:
                s.need(**({AGAIN[number]: False} if number in AGAIN and number in s.past else dict(order=s.at == number - 1)))
                if s.at is None:
                    raise Refused("ended")
                out = f(s, **msg)
            except Refused:
                s.at = None
                raise
            s.at, s.past = number, s.past | {number}
            return out
        return step(*fields)(run)
    return mark


class Role(Party):
    def rule(s, name):
        """A rule on how a value is formed, which cheaters follow too when they run the code."""
        s.net.met.add(name)
        return name not in s.net.drop


class Place(Role):
    def __init__(s, net, i, par, corrupt=False):
        super().__init__(net, i, corrupt)
        s.i, s.par, s.lie, s.disk = i, par, {}, None
        s.sk, s.vk = net.pair("sig")
        s.approved, s.voted = None, {}

    def begin(s, keys, terms): s.keys, s.terms, s.at, s.past, s.boss, s.cache = keys, terms, 0, frozenset(), None, {}

    def host(s, frm, name, msg):
        """The host passes rounds and requests to show from the requester of round 1 only, and serves a repeat from its cache. It takes no drop from a request."""
        s.boss = s.boss or frm
        for rule, test in (("requester", name not in ROUNDS or frm == s.boss), ("drop by host", name != "drop")):
            if s.keeps(rule) and not test:
                return s.net.refused.append((s.name, name, rule))
        key = H(frm, name, msg) if name in ROUNDS and not s.corrupt else None
        if key in s.cache:
            return wire(s.cache[key])
        out = getattr(s, name)(**msg)
        if key and out is not None:
            s.cache[key] = out
        return out

    def base(s, test):
        """A test of the base that no row changes."""
        if not (s.corrupt or test):
            raise Refused("base")

    def sign(s, kind, *m): return s.net.sign(s.sk, context(s.rule, s.par, kind), *m)
    def good(s, l, sig, kind, *m): return s.net.valid(s.keys[l - 1], sig, context(s.rule, s.par, kind), *m)
    def tags(s, d): return {l: H("echo", k, d) for l, k in s.out.items()}
    def holds(s, d, tags): return d is not None and sum(tags.get(i) == H("echo", k, d) for i, k in s.into.items()) >= s.T - 1
    def point(s, i, a): return s.pts[i]["x"][a] if i in s.pts and a in s.pts[i]["x"] else s.net.zero(s.nu)
    def small(s, i, kind, a): return s.pts[i][kind][a] if i in s.pts and a in s.pts[i][kind] else s.net.values(np.zeros(s.net.short, np.int64))
    def add(s, line): return sum((t * s.net.spin(s.point(i, a), g) for i, a, t, g in line), s.net.zero(s.nu)) % s.net.m

    @turn(1)
    def hello(s):
        s.need(size=len(s.keys) == s.par["N"])
        s.N = len(s.keys)
        s.f = (s.N - 1) // 3
        s.T, s.D, s.nu, s.rho, s.lid = s.N - s.f, s.f + 1, nu_of(s.f), rho(s.rule, s.par), lid(s.rule, s.par, s.keys)
        s.once, s.life = s.net.pair("sig")
        return s.life

    @turn(2, "lives")
    def join(s, lives):
        s.base(len(lives) == s.N and lives[s.i - 1] == s.life)
        s.lives, s.sid = lives, H("session", s.rho, s.lid, lives, s.terms)
        s.kem = {i: s.net.pair("kem") for i in range(1, s.N + 1) if i != s.i}
        eks = {i: k[1] for i, k in s.kem.items()}
        return dict(keys=eks, sig=s.sign("join", s.sid, s.i, eks))

    @turn(3, "joins")
    def deal(s, joins):
        net, par, nk, P = s.net, s.par, 1 + s.par["xs"], list(range(1, s.N + 1))
        s.base(len(joins) >= s.T - 1 and all(l != s.i and 1 <= l <= s.N and s.good(l, j["sig"], "join", s.sid, l, j["keys"]) for l, j in joins.items()))
        seed, after = s.fresh(), [1 + (s.i + u) % s.N for u in range(s.f)]
        share = lambda at, v, *label: net.move(at + after, P, np.concatenate([v, net.hidden(seed, (s.f,) + v.shape[1:], *label)]))
        low = lambda v, *label: share([0], v[None], *label)
        master, row, cm, back, ops = net.hidden(seed, (net.short,), "master"), dict(x={}, sd={}, op={}), {}, {}, {}
        for a in range(nk + par["ny"] + par["xy"]):
            sd, how = net.hidden(seed, (net.short,), "sd", a), s.lie.get(("lot", a), {})
            x, op, image = net.lot(s.sid, s.i, a, sd, par["ws"] if a < nk else par["wy"], s.nu, 0 if a < nk else par["bw"], how.get("vector"))
            row["sd"][a], row["x"][a] = low(sd, "a", a), (share(slots(s.nu), x, "b", a) + how.get("points", 0)) % net.m
            if a < nk:
                told = op + s.lie.get("other", 0)
                ops[a], row["op"][a], cm[a], back[a] = op, low(told, "c", a), commit(net, "key", s.sid, s.i, a, told + s.lie.get(("key", a), 0)), (image + net.pad(net.m, s.sid, s.i, a, op)) % net.m
            else:
                m = 1 << par["bw"]
                back[a] = ((image + how.get("body", 0) + net.pad(m, s.sid, s.i, a, op)) % m, xor(op, flow(48, "listed", s.sid, s.i, a, master + s.lie.get("master", 0))))
        for a in range(len(back), len(back) + par["nc"] + par["xc"]):
            ops[a] = op = net.hidden(seed, (net.short,), "coin", a)
            row["op"][a], cm[a] = low(op, "d", a), commit(net, "coin", s.sid, s.i, a, op + s.lie.get("coin", 0))
        row["master"] = {0: low(master, "e")}
        mine = lambda l: {k: {a: v[l - 1] for a, v in part.items()} for k, part in row.items()}
        s.out, s.into, parcels, roots = {}, {}, {}, {}
        for l in P:
            ct, ss = net.encaps(joins[l]["keys"][s.i], s.fresh()) if l in joins else (None, s.fresh())
            sieve = net.F(ss, "sieve", s.sid, s.i, l)
            roots[l] = root(s.sid, s.i, l, [leaf(s.sid, s.i, l, net.F(sieve, a), v[l - 1]) for a, v in row["x"].items()])
            if l in joins:
                s.out[l], parcels[l] = net.F(ss, "link", s.sid, s.i, l), (ct, net.box(net.F(ss, "stream", s.sid, s.i, l), mine(l)))
            elif l == s.i:
                s.sieve = {l: sieve}
        head = dict(cm=H(cm), back=H(back), parcels={l: H(p) for l, p in parcels.items()}, roots=roots)
        s.pts, s.cm, s.heads, s.flagged = {s.i: mine(s.i)}, {s.i: cm}, {s.i: H(head)}, set(joins)
        seal = net.sign(s.once, s.sid, s.i, head)
        s.mine, s.once = (ops, s.once) if s.corrupt else (None, None)
        return dict(head=head, seal=seal, cm=cm, back=back, parcels=parcels)

    @turn(4, "fronts")
    def check(s, fronts):
        net, count = s.net, 1 + s.par["xs"] + s.par["nc"] + s.par["xc"]
        for i, (head, seal, cm, parcel) in fronts.items():
            if i in s.flagged and net.valid(s.lives[i - 1], seal, s.sid, i, head) and head["parcels"].get(s.i) == H(parcel) and (not s.keeps("sealed digests") or head["cm"] == H(cm) and len(cm) == count):
                ss = net.decaps(s.kem[i][0], parcel[0])
                got, sieve = net.unbox(net.F(ss, "stream", s.sid, i, s.i), parcel[1]), net.F(ss, "sieve", s.sid, i, s.i)
                if got and head["roots"][s.i] == root(s.sid, i, s.i, [leaf(s.sid, i, s.i, net.F(sieve, a), v) for a, v in got["x"].items()]):
                    s.pts[i], s.cm[i], s.heads[i], s.sieve[i], s.into[i] = got, cm, H(head), sieve, net.F(ss, "link", s.sid, i, s.i)
        return sorted(s.pts)

    @turn(5, "salt", "dealers")
    def echo_deal(s, salt, dealers):
        s.need(salt=len(salt) == 32, counted=rising(dealers) and len(dealers) >= s.T, found_good=set(dealers) <= set(s.pts))
        s.dealers, s.deal_ = dealers, H("deal", s.sid, salt, dealers, [s.heads.get(i) for i in dealers])
        return s.tags(s.deal_)

    @turn(6, "tags", "coins?")
    def spares(s, tags, coins=None):
        s.need(hold_deal=s.holds(s.deal_, tags))
        s.lots = {i: sort(s.par, s.deal_, i) for i in s.dealers}
        shown = {i: v["skey"] + v["sy"] for i, v in s.lots.items()}
        coins = {i: v["sc"] for i, v in s.lots.items()} if s.keeps("spare coins") or coins is None else coins
        return {i: dict(sd=[s.small(i, "sd", a) for a in v], sums=sums(s.net, s.deal_, i, [s.point(i, a) for a in v], s.nu), op=[s.small(i, "op", a) for a in s.lots[i]["skey"] + coins[i]]) for i, v in shown.items()}

    @turn(7, "total", "K", "P", "row?")
    def echo_plan(s, total, K, P, row=None):
        s.need(sum=total.shape == s.net.shape and bool(((0 <= total) & (total < s.net.m)).all()), distinct=len(set(P)) == len(P), dealers=set(P) <= set(s.dealers), makers=len(K) == s.D and rising(K), makers_in_P=set(K) <= set(P))
        if s.keeps("row") or row is None:
            fit = [r for r in s.par["rows"] if r[0] <= len(P)]
            s.need(row_fits=bool(fit))
            row = (fit or s.par["rows"][::-1])[0]
        s.total, s.K, s.plan, s.void, s.ld = total, K, H("plan", s.deal_, total, K, P), None, None
        s.lay = Layout(s.par, s.D, P, s.lots, s.plan, row, s.rule)
        return s.tags(s.plan)

    @turn(8, "tags", "lines?", "spins?")
    def test(s, tags, lines=None, spins=None):
        s.need(hold_plan=s.holds(s.plan, tags))
        s.spins = None if s.keeps("spins") else spins
        s.store()
        return [s.add(s.lay.line(b, x, s.spins)) for b, x in (s.lay.tests if s.keeps("lines") or lines is None else lines)]

    @turn(9, "void", "salt")
    def echo_list(s, void, salt):
        s.need(list=rising(void) and all(0 <= b < s.lay.nb for b in void), salt=len(salt) == 32)
        s.void, s.ld = void, H("void", s.plan if s.rule("list names plan") else None, void, salt)
        return s.tags(s.ld)

    @turn(10, "tags", "lots?")
    def open(s, tags, lots=None):
        s.need(hold_list=s.holds(s.ld, tags))
        mine = {i: s.lay.listed(i, s.void) for i in s.lay.P}
        lots, spot = mine if s.keeps("opened lots") or lots is None else lots, s.ld if s.rule("spot") else H(s.void)
        return dict(master={i: s.small(i, "master", 0) for i in s.lay.P}, op=[s.small(i, "op", s.lots.get(i, {}).get("key")) for i in s.K],
                    lots={i: dict(sd=[s.small(i, "sd", a) for a in v], sums=sums(s.net, spot, i, [s.point(i, a) for a in v], s.nu)) for i, v in lots.items()})

    @step("dealer", "round?", "lots?")
    def show(s, dealer, round=None, lots=None):
        """Without the rule on the round, the request names none, and the party shows for the last round that it has passed."""
        s.base(s.at in range(5, 11) and dealer in s.dealers and dealer in s.pts and (round in (6, 10) or not s.rule("show round")))
        round = round if s.rule("show round") else 10 if s.at == 10 else 6
        s.need(show_on_hold=s.at >= round)
        if s.keeps("shown lots") or lots is None:
            v = sort(s.par, s.deal_, dealer)
            lots = v["skey"] + v["sy"] if round == 6 else s.lay.listed(dealer, s.void) if s.at >= 9 else []
        grain = lambda a: s.net.F(s.sieve[dealer], a)
        return dict(round=round, dealer=dealer, leaves=[leaf(s.sid, dealer, s.i, grain(a), v) for a, v in s.pts[dealer]["x"].items()], lots=[(grain(a), s.lie.get("shown", lambda v: v)(s.point(dealer, a))) for a in lots])

    @turn(11, "ops", "entries")
    def table(s, ops, entries):
        net, lay, A, keys = s.net, s.lay, s.par["form"] == "A", [(i, s.lots.get(i, {}).get("key")) for i in s.K]
        s.need(key_count=len(ops) == s.D, key_form=all(net.form(op, (net.short,)) for op in ops),
               key_digest=all(commit(net, "key", s.sid, i, a, op) == s.cm.get(i, {}).get(a) for (i, a), op in zip(keys, ops)))
        used = [e[0] for e in entries if e is not None]
        s.need(numbers=all(0 <= j < lay.k * lay.nb for j in used), rise=rising(used), off_list=all(j // lay.k not in s.void for j in used))
        if A:
            s.base(len(entries) == s.terms[1] and all(0 <= e[1] < 512 and 0 <= e[2] < 16 for e in entries if e))
        else:
            s.need(indexes=len(entries) <= lay.coins and None not in entries, mark_size=all(len(e[1]) == 32 for e in entries if e))
        s.pk = net.pk(s.rho, s.total - sum(net.pad(net.m, s.sid, i, a, op) for (i, a), op in zip(keys, ops)))
        s.s1, s.entries = sum((s.point(i, a) for i, a in keys), net.zero(s.nu)) % net.m, entries
        s.y = {v: s.add(lay.line(e[0] // lay.k, e[0] % lay.k, s.spins)) for v, e in enumerate(entries) if e is not None}
        s.coins = {} if A else {j: [(i, a, s.small(i, "op", a), s.cm.get(i, {}).get(a)) for i, a in lay.coin(j)] for j in range(lay.coins if entries else 0)}
        s.tab, s.echoed = H("table", s.N, s.plan, s.ld if s.rule("table names list") else None, s.pk, s.terms, entries), {}
        net.vouched[s.i] = [(s.sid, i, a) for i, a in keys if a is not None]      # for the judge of a play, and read by no party
        if s.keeps("erase"):
            [vars(s).pop(k) for k in set(vars(s)) - set(KEPT) - (set() if A else {"out", "into", "coins"})]
        s.store()
        return s.sign("vouch", s.lid, s.pk, s.terms, s.tab if A else None)

    def store(s):
        """Under the rule "memory" only a holding of form A outlasts a restart, which restart() models. Without it the whole state goes to disk."""
        if not s.rule("memory"):
            s.disk = {k: copy.copy(v) for k, v in vars(s).items() if k not in ("net", "disk")} | dict(at=s.at + 1)

    def restart(s):
        keep = s.par["form"] == "A" and s.at == 11
        vars(s).update({k: copy.copy(v) for k, v in s.disk.items()} if s.disk else dict(cache={}, approved=None) | ({} if keep else dict(at=None)))

    def read(s): s.net.show([v for k, v in vars(s).items() if k not in ("net", "lay", "lie", "par")])

    def approve(s, j, ctx, msg): s.approved = (j, ctx, msg)

    @step("j", "w", "mu?")
    def echo(s, j, w, mu=None):
        s.base(s.at == 11 and s.par["form"] == "B" and s.approved is not None and len(s.approved[1]) < 256)
        s.need(index=j == s.approved[0], in_table=0 <= j < len(s.entries))
        s.need(dropped=j in s.y or j >= len(s.entries), length=w.shape == s.net.shape and bool(((0 <= w) & (w < 1 << s.par["bw"])).all()), mark=lambda: 0 <= j < len(s.entries) and H("mark", w) == s.entries[j][1])
        mu = s.net.mu(s.pk, *s.approved[1:]) if s.keeps("mu") or mu is None else mu
        rd = H("request", s.tab if s.rule("request names table") else None, j, mu, w)
        s.need(one_echo=s.echoed.get(j, [rd])[0] == rd)
        s.echoed[j] = [rd, mu, w, s.echoed.get(j, [0, 0, 0, False])[3] and s.echoed[j][0] == rd]
        return s.tags(rd)

    def gate(s, j, tags, rule):
        s.base(s.at == 11 and j in s.echoed)
        s.need(dropped=j in s.y or j >= len(s.entries))
        s.echoed[j][3] = s.echoed[j][3] or s.holds(s.echoed[j][0], tags)
        s.need(**{rule: s.echoed[j][3]})

    @step("j", "tags", "of?")
    def coin(s, j, tags, of=None):
        s.gate(j, tags, "hold coin")
        return [x[2] for x in s.coins.get(j if s.keeps("own coin") or of is None else of, [])]

    @step("j", "tags", "ops", "cms?", "w?")
    def answer(s, j, tags, ops, cms=None, w=None):
        s.gate(j, tags, "hold answer")
        net, (rd, mu, kept, _), mine = s.net, s.echoed[j], s.coins.get(j, [(None,) * 4] * s.D)      # no opening meets a digest that the party does not hold
        cms, w = [x[3] for x in mine] if s.keeps("own digests") or cms is None else cms, kept if s.keeps("kept request") or w is None else w
        meets = lambda op, u: commit(net, "coin", s.sid, *mine[u][:2], op) == cms[u]
        s.need(coin_count=len(ops) == s.D, coin_form=all(net.form(op, (net.short,)) for op in ops),
               coin_digest=lambda: all(meets(op, u) if s.keeps("coin order") else any(meets(op, v) for v in range(s.D)) for u, op in enumerate(ops[:s.D])))
        c, _ = net.challenge(w, mu, H("shift", rd if s.rule("shift names request") else None, ops), s.par["R"], s.par["bw"])
        s.last = c
        return (s.y.get(j, net.zero(s.nu)) + net.times(c, s.s1)) % net.m

    def drop(s, j): [getattr(s, k, {}).pop(j, None) for k in ("y", "coins", "echoed")]

    @step("view", "block")
    def notarize(s, view, block):
        v = view - s.terms[0]
        s.base(s.at == 11 and s.par["form"] == "A" and v in s.y and (view, 0) not in s.voted)
        dig = s.voted[view, 0] = H("digest", s.tab, view, block)
        s.net.votes.setdefault(dig, set()).add(s.i)
        return s.sign("notarize", s.tab, view, block, H("check", dig, s.i, s.net.phi(dig)))

    @step("view", "block", "phi", "sigs")
    def finalize(s, view, block, phi, sigs):
        v, net = view - s.terms[0], s.net
        s.base(s.at == 11 and s.par["form"] == "A" and v in s.y and (view, 1) not in s.voted)
        dig = H("digest", s.tab, view, block)
        s.base(sum(1 <= l <= s.N and s.good(l, g, "notarize", s.tab, view, block, H("check", dig, l, phi)) for l, g in sigs.items()) >= s.T)
        s.voted[view, 1] = True
        c = net.point(net.mu(s.pk, b"", flow(48, "salt", dig, phi) + chain(view, block)), s.entries[v][3])
        net.shut.setdefault((s.sid, view), {})[s.i] = (s.y[v] + net.times(c, s.s1)) % net.m
        return True


class Verifier(Role):
    """It holds the values of its deployment and a list. A message begins with its height or view."""

    def __init__(s, net, par, keys): super().__init__(net, "verifier"); s.par, s.keys = par, keys

    @step("pk", "terms", "tab", "vouches", "lid?")
    def card(s, pk, terms, tab, vouches, lid=None, form=lid):
        if (tab is None) == (s.par["form"] == "A"):
            raise Refused("fields")
        s.need(list_size=len(s.keys) == s.par["N"])
        name = form(s.rule, s.par, s.keys) if s.keeps("own list") or lid is None else lid
        m = (context(s.rule, s.par, "vouch"), name, pk, terms, tab)
        s.need(vouches=len({l for l, _ in vouches}) == len(vouches), signed=all(1 <= l <= len(s.keys) and s.net.valid(s.keys[l - 1], g, *m) for l, g in vouches), count=len(vouches) > (len(s.keys) - 1) // 3, rho=pk[:32] == rho(s.rule, s.par))
        return True


class Base(Verifier):
    """A verifier of range keys, whose vouch has the fields of form B. It knows no values, context or prefix of this design."""

    def rule(s, name): return False
