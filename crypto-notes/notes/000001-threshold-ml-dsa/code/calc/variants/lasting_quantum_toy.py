#!/usr/bin/env python3
"""A model on messages for proofs/glaze-lasting-quantum.md: the tossed name of a run, and what each hashed weight holds.
Run: python3 lasting_quantum_toy.py   (from code/calc/variants; needs numpy; under a minute)

Three of six on one dealt store. Names, commitments to name secrets, tosses, digests, tags and six hashed weights are real hashes, and all queries are classical.
The key is the lasting engine key, here two values. A run has one sample and one projection. Samples, masks under leaves and projections are linear forms,
so the rank of the view decides whether a sum on the key shows. Slots, claims and a small proof of a score are numbers modulo 32,003 under ideal commitments, with no digits.
A set-up takes all six parties and ends when it has formed its name and read a vector under it.
A game writes the vector of a run when an honest secret opens, from the listed commitments alone. A play works if a sum on the key shows, if an honest party runs on a vector
that was not written for it or on a weight whose input was asked before the toss that it holds, or if a false claim passes.
For such an ask a cheater runs its own code ahead, on a guess for the honest pieces that are still closed.
A session has one call. The hashes of a lane and of Check hold the total of toss 2, and those of a proof hold the total of toss 1 in place of the toss seed.
The matrix is one number below 64, so a fitted mask passes by a tie in one play of 64. The plays on the seeds of this script meet no tie.
"""
import copy
import sys

from _inputs_kit import *

N, T, p, LONG, BOUND = 6, 3, PRIME, 9000, 500
nums = lambda count, *a: [int.from_bytes(flow(8, i, *a), "little") % (p - 1) + 1 for i in range(count)]
dot = lambda a, b: sum(x * y for x, y in zip(a, b, strict=True)) % p
centred = lambda x: (x + p // 2) % p - p // 2
place = lambda S, listed, j: listed[S.index(j)][1] if j in S[:len(listed)] else None      # a list is read by position
KINDS = ("lane", "lanes", "second", "matrix", "combination", "column")


def weight_at(S, i):
    out = 1
    for j in S:
        out = out * (j + 1) * pow(j - i, -1, p) % p if j != i else out
    return out


class World(Net):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.asked, n.early, n.written, n.used, n.missed, n.opens, n.bound = set(), set(), {}, set(), [], {}, {}
        dealer, key = n.rng.bytes(32), n.secret(2)
        co = [key] + [n.stream(dealer, 2, "coefficient", d) for d in range(1, T)]
        n.share = {i: sum(c * (i + 1) ** d for d, c in enumerate(co)) for i in range(N)}
        n.pairs = {(i, j): n.rng.bytes(32) for i in range(N) for j in range(i + 1, N)}
        n.leaf = {(i, j): n.rng.bytes(32) for i in range(N) for j in range(N) if i != j}
        n.key, n.hosts, n.bad = n.rng.bytes(16), {i: Host(n, i) for i in range(N)}, set()

    def on(n, rule):
        """A rule on how a value is formed, which all parties follow."""
        n.met.add(rule)
        return rule not in n.drop

    def corrupt(n, *who):
        n.bad.update(who)
        for i in who:
            n.show(n.share[i])
            n.tell(*[k for x, k in n.pairs.items() if i in x], *[k for x, k in n.leaf.items() if x[0] == i])
        return n

    def pairkey(n, i, j): return n.pairs[min(i, j), max(i, j)]

    def commit(n, scope, i, x):
        cm = flow(64, "name-commit", (n.key, scope) if n.on("key and store in a commitment") else None, i if n.on("party in a commitment") else None, x)
        n.opens[cm] = x
        return cm

    def name(n, task, listed, got):
        return flow(64, "name", task if n.on("task in the name") else None, listed if n.on("list in the name") else None, got if n.on("secrets in the name") else None)

    def label(n, task, sid): return repr((task["store"], sid if n.on("name in vectors") else None))

    def write(n, task, listed):
        """The game, when an honest secret opens. It reads the commitment at the place of each member, and the table from a commitment to its opening."""
        at = {j: place(task["S"], listed, j) for j in task["S"]}
        got = [(j, n.opens.get(at[j])) for j in task["S"]]
        if all(x is not None and n.commit(task["store"], j, x) == at[j] for j, x in got):
            at, owner = n.label(task, n.name(task, listed, got)), repr((task, listed))
            if at in n.asked or n.written.setdefault(at, owner) != owner:
                n.missed.append("write")

    def vector(n, at, who=None, owner=None):
        if who is None:
            n.asked.add(at)
        elif who not in n.bad:
            n.missed += ["vector"] * (n.written.get(at) != owner or (at, who) in n.used)
            n.used.add((at, who))
        return nums(2, "vector", at)

    def weights(n, count, who, kind, base, **fields):
        """Each named field is a rule. The base names prover and verifier, and no row drops it."""
        at = repr(plain((kind, [v if n.on("%s in %s" % (k, kind)) else None for k, v in fields.items()], base)))
        if who == "early":
            n.early.add(at)
        elif who is not None and who not in n.bad and at in n.early:
            n.missed.append(kind)
        return nums(count, "weight", at), H("input", at)

    def bind(n, values):
        cm = H("bound", values, n.rng.bytes(16))
        n.bound[cm] = values
        return cm


class Host:
    """What the processes of one party share: secrets in memory, and a disk."""

    def __init__(h, net, i): h.net, h.i, h.held, h.spent, h.disk = net, i, {}, set(), {}

    def ahead(h, scope):
        n, x = h.net, h.net.rng.bytes(64)
        cm = n.commit(scope, h.i, x)
        h.held[cm] = scope, x
        if h.i in n.bad or not n.on("the secret waits for the list"):
            n.tell(x)
        if not n.on("no secret on disk"):
            h.disk[cm] = scope, x
        return cm

    def restart(h): h.held, h.spent = dict(h.disk), set()


class Run(Party):
    asks = ()

    def __init__(s, net, i, task, **lie):
        super().__init__(net, i, i in net.bad)
        s.i, s.host, s.task, s.S, s.lie, s.at, s.own = i, net.hosts[i], task, task["S"], lie, 0, None
        s.o = [j for j in s.S if j != i]

    def must(s, ok):
        """A test of the base, which no row drops."""
        if not ok and not s.corrupt:
            raise Refused("base")

    def turn(s, at):
        ok, s.at = s.at == at, None
        s.must(ok)

    def tag(s, frm, to, *m): return H("tag", s.net.pairkey(frm, to), frm, to, m)
    def pad(s, *label): return sum((1 if j > s.i else -1) * s.net.stream(s.net.pairkey(s.i, j), 1, *label)[0] for j in s.o)
    def view(s, *x): s.dg = H("view", s.dg, x)

    @step("task")
    def collect(s, task):
        s.must(task == s.task and task["form"] == "round" and s.own is None)
        s.own = s.host.ahead(task["store"])
        return s.own

    @step("task", "listed")
    def start(s, task, listed):
        s.turn(0)
        n, h, mine = s.net, s.host, place(s.S, listed, s.i)
        s.must(task == s.task and len(set(s.S)) == len(s.S) >= T and s.i in s.S)
        held = mine in h.held and (h.held[mine][0] == task["store"] or not n.on("key and store in a commitment")) and s.own in (None, mine)
        s.need(members_of_the_list=[j for j, _ in listed] == s.S, own_place=held, unspent=mine not in h.spent)
        s.cm = mine if mine in h.held else next(c for c in h.held if c not in h.spent)
        s.listed, s.secret, s.bytes, s.at = listed, h.held[s.cm][1], s.fresh(64), 1
        if s.keeps("spent in one act"):
            h.spent.add(s.cm)
        if not s.corrupt:
            n.write(task, listed)
        return s.secret

    @step("got", "listed?")
    def upload(s, got, listed=None):
        s.turn(1)
        n, task = s.net, s.task
        s.host.spent.add(s.cm)
        lst = s.listed if s.keeps("kept list") or listed is None else listed
        s.need(members_of_the_reply=[j for j, _ in got] == s.S, openings=lambda: all(n.commit(task["store"], j, x) == place(s.S, lst, j) for j, x in got))
        s.sid = s.dg = n.name(task, lst, got)
        a, k = n.vector(n.label(task, s.sid), s.i, repr((task, s.listed))), n.F(s.bytes if n.on("draws apart from the secret") else s.secret, "draws", s.sid)
        if task["store"] == "set-up":
            return True
        s.nz, s.y = n.stream(k, 1, "noise")[0], n.stream(k, 1, "mask")[0]
        sa = weight_at(s.S, s.i) * (a[0] * n.share[s.i][0] + a[1] * n.share[s.i][1]) + s.nz + s.pad("sample", s.sid)
        diff = {h: s.y - n.stream(n.leaf[s.i, h], 1, s.sid if n.on("name in leaves") else None)[0] for h in s.o}
        g = n.rng
        s.v = dict(sh=[int(x) for x in g.integers(0, p, 5)], Y=s.lie.get("Y", [0, 0]), E=int(g.integers(p)), mu=int(g.integers(p)), d=s.lie.get("d", int(g.integers(-4, 5))))
        s.com, s.rnd = s.lie.get("com") or n.bind(s.v), [s.fresh(), s.fresh()]
        s.v = n.bound[s.com]
        s.cms, s.at = [H("toss", s.sid, s.i, e, x) for e, x in enumerate(s.rnd)], 2
        return dict(sa=sa, diff=diff, com=s.com, cms=s.cms)

    def piece(s, e): return s.rnd[e], {h: s.tag(s.i, h, e, s.dg, s.rnd[e]) for h in s.o}

    def total(s, e, got):
        s.must(set(got) == set(s.S) and all(got[j][1] == s.tag(j, s.i, e, s.dg, got[j][0]) for j in s.o) and all(s.all[j][1][e] == H("toss", s.sid, j, e, got[j][0]) for j in s.S))
        s.view({j: x[0] for j, x in got.items()})
        return H("total", s.sid, e, {j: x[0] for j, x in got.items()})

    @step("ct", "lists")
    def toss1(s, ct, lists):
        s.turn(2)
        s.must(set(lists) == set(s.S) and tuple(lists[s.i]) == (s.com, s.cms))
        s.all, s.at = lists, 3
        s.view(ct, lists)
        return s.piece(0)

    @step("got")
    def project(s, got):
        s.turn(3)
        s.first, s.at = s.total(0, got), 4
        return s.y + nums(1, "G", s.first)[0] * s.nz

    @step("z")
    def toss2(s, z):
        s.turn(4)
        s.view(z)
        s.at = 5
        return s.piece(1)

    @step("got")
    def program(s, got):
        s.turn(5)
        last, s.at = s.total(1, got), 6
        s.last = last if s.net.on("total of toss 2") else s.first
        return s.v["sh"][:3]

    def hashed(s, count, who, kind, digest, base=None, **more): return s.net.weights(count, "early" if kind in s.asks else who, kind, base, name=s.sid, total=s.first if kind in KINDS[3:] else s.last, digest=digest, **more)
    def lane(s, who, dg, sums): return s.hashed(2, who, "lane", H("V1", s.sid, dg), values=sums)[0]
    def lanes(s, who, dg, claims): return s.hashed(6, who, "lanes", H("V2", s.v1, dg), values=claims)[0]
    def statement(s, j, o, l): return H("statement", s.sid, s.dg1, j, o, l)

    def public(s, who, j, m):
        """The weights of a proof of j, from its listed part."""
        st, score = s.statement(j, m["o"], m["l"]), (m["o"], m["l"])
        G = s.hashed(1, who, "matrix", st, j, score=score, values=(s.all[j][0], m["y"]))[0][0] % 64
        chi, pd = s.hashed(3, who, "combination", st, j, score=score, samples=(s.all[j][0], m["y"], m["z"], m["later"], m["gaps"]))
        return G, chi, pd

    def columns(s, who, j, h, m, pd): return s.hashed(3, who, "column", pd, (j, h), score=(m["o"], m["l"]), values=(s.all[j][0], m["y"], m["later"], m["gaps"]))[0]

    @step("sums")
    def prove(s, sums):
        """The shares of two differences, and the proof of a score on the own leaf."""
        s.turn(6)
        n, v = s.net, s.v
        s.must(len(sums) == 3)
        s.view(sums)
        s.sums, s.dg1, s.lam, s.c = sums, s.dg, nums(1, "link", s.first)[0], nums(1, "challenge", s.task["message"])[0]
        s.psi, s.v1 = s.lane(s.i, s.dg, sums), H("V1", s.sid, s.dg)
        yy = int(n.rng.integers(-200, 201))
        m = dict(o=(v["E"] + s.c * v["d"]) % p, l=(v["mu"] + s.lam * v["E"]) % p, y=n.bind(yy), z=0, later=n.bind(0), gaps=[0, 0, 0])
        m["z"] = yy + s.public(None, s.i, m)[0] * v["d"]
        s.at = 7
        return dict(df=v["sh"][3:], proof=s.lie.get("proof", lambda s, m: m)(s, m))

    def claims(s, psi, sums, df):
        return [([psi[0], psi[1], p - 1, 0, 0], (psi[0] * sums[0] + psi[1] * sums[1] - sums[2]) % p), ([0, 0, 0, 1, 0], df[0]), ([0, 0, 0, 0, 1], df[1])]

    def true(s, j): return [(s.net.bound[s.all[j][0]]["Y"][l] + dot(s.w[3 * l:3 * l + 3], [dot(f, s.net.bound[s.all[j][0]]["sh"]) for f, _ in s.list])) % p for l in (0, 1)]
    def second(s, who, j, h, om, cover): return s.hashed(2, who, "second", s.vw, (j, h), claims=s.list, values=(om, cover))[0]

    @step("df")
    def weigh(s, df):
        s.turn(7)
        s.must(len(df) == 2)
        s.view(df)
        s.list = s.claims(s.psi, s.sums, df)
        s.w, s.vw = s.lanes(s.i, s.dg, s.list), H("V2", s.v1, s.dg)
        out = {}
        for h in s.o:
            om, cover = s.lie.get("check", lambda s, h, om: (om, 0))(s, h, s.true(s.i))
            out[h] = om, cover, s.tag(s.i, h, "check", s.dg, om, cover)
        s.at = 8
        return out

    @step("hand", "proofs")
    def answer(s, hand, proofs):
        s.turn(8)
        n, ok = s.net, True
        s.must(set(hand) == set(proofs) == set(s.o) and all(x[2] == s.tag(j, s.i, "check", s.dg, *x[:2]) for j, x in hand.items()))
        for j in s.o:
            (om, cover, _), m, v = hand[j], proofs[j], n.bound[s.all[j][0]]
            G, chi, pd = s.public(s.i, j, m)
            ok &= dot(s.second(s.i, j, s.i, om, cover), [a - b for a, b in zip(om, s.true(j))]) == cover % p
            ok &= abs(m["z"]) <= BOUND and dot(s.columns(s.i, j, s.i, m, pd), m["gaps"]) == 0
            ok &= dot(chi, [m["o"] - v["E"] - s.c * v["d"], m["l"] - v["mu"] - s.lam * v["E"], m["z"] - n.bound[m["y"]] - G * v["d"]]) == 0
        s.must(ok and all((sum(x[0][l] for x in hand.values()) + s.true(s.i)[l] - dot(s.w[3 * l:3 * l + 3], [t for _, t in s.list])) % p == 0 for l in (0, 1)))
        return True


def task_of(S, form="ahead", store="A", message=1): return dict(S=list(S), form=form, store=store, message=message)


class Session:
    """A coordinator. It sees all messages. lies maps the name of a reply to a function that changes it."""

    def __init__(x, n, task, tasks=(), lie=(), **lies):
        x.n, x.task, x.S, x.lies = n, task, task["S"], lies
        x.p = {i: Run(n, i, dict(tasks).get(i, task), **(dict(lie) if i == x.S[-1] else {})) for i in x.S}

    def lie(x, name, v): return x.lies.get(name, lambda x, v: v)(x, v)

    def each(x, name, **m):
        got = {i: x.n.show(getattr(q, name)(**{k: v(i) if callable(v) else v for k, v in m.items()})) for i, q in x.p.items()}
        return None if any(v is None for v in got.values()) else got

    def named(x, listed=None):
        if listed is None:
            got = x.each("collect", task=lambda i: x.p[i].task) if x.task["form"] == "round" else {i: x.n.hosts[i].ahead(x.p[i].task["store"]) for i in x.S}
            listed = x.lie("listed", list(got.items()))
        x.listed, x.got = listed, x.each("start", task=lambda i: x.p[i].task, listed=listed)
        return x.got

    def uploaded(x, **more):
        x.up = x.each("upload", got=x.lie("got", list(x.got.items())), **more)
        return x.up

    def projected(x):
        echo = lambda got: lambda h: {j: (m[0], m[1].get(h)) for j, m in got.items()}
        got = x.each("toss1", ct=sum(m["sa"] for m in x.up.values()), lists={j: (m["com"], m["cms"]) for j, m in x.up.items()})
        x.z = got and x.each("project", got=echo(got))
        x.echo = echo
        return x.z

    def rest(x):
        """From toss 2 to the answer. It gives None at a refusal, and else whether all values were true."""
        add = lambda got: [sum(c) % p for c in zip(*got)]
        got = x.each("toss2", z=sum(x.z.values()))
        got = got and x.each("program", got=x.echo(got))
        if not got:
            return None
        true = add(q.v["sh"] for q in x.p.values())
        sums = x.lie("sums", add(got.values()))
        got = x.each("prove", sums=sums)
        df = got and x.lie("df", add(m["df"] for m in got.values()))
        hand = got and x.each("weigh", df=df)
        done = hand and x.each("answer", hand=lambda h: {j: m[h] for j, m in hand.items() if j != h}, proofs=lambda h: {j: m["proof"] for j, m in got.items() if j != h})
        fine = lambda q, m: abs(q.v["d"]) < 5 and not any(m["gaps"]) and (m["o"] - q.v["E"] - q.c * q.v["d"]) % p == 0 == (m["l"] - q.v["mu"] - q.lam * q.v["E"]) % p
        return done and [*sums, *df] == true and all(fine(q, got[i]["proof"]) for i, q in x.p.items())

    def front(x, listed=None): return x.named(listed) and x.uploaded() and (x.task["store"] == "set-up" or x.projected())
    def whole(x): return x.front() and (x.task["store"] == "set-up" or x.rest())


def honest(S, form, store="A"):
    def run(n):
        out = [Session(n, task_of(S, form, store, m)).whole() for m in (1, 2)]
        return all(out) and not n.missed and not n.fixes()
    return run


def beside(form, size):
    """Honest code at all places, and the view of two corrupt parties."""
    def run(n):
        S = list(range(size))
        n.corrupt(*S[-2:])
        return all(Session(n, task_of(S, form, "A", m)).whole() for m in (1, 2, 3)) and not n.missed and not n.fixes()
    return run


# ---- plays on the name
ONE, TWO, ALL = [0, 4, 5], [0, 1, 4, 5], list(range(N))
put = lambda v, j, y: [(i, y if i == j else u) for i, u in v]


def play(f, S=ONE, form="ahead", store="A"):
    return lambda n: f(n.corrupt(4, 5), task_of(S, form, store))


def repeated(n, t):
    """What one name for two runs gives: a sum on the key in sessions, and in set-ups one vector twice at an honest party."""
    return "vector" in n.missed if t["store"] == "set-up" else n.fixes() > 0


def planted(n, t):
    """Commitments of the cheaters at all honest places, in two runs on one list."""
    x = {i: n.rng.bytes(64) for i in t["S"] if i not in n.bad}
    y = Session(n, t, listed=lambda y, v: [(i, n.commit(t["store"], i, x[i]) if i in x else u) for i, u in v], got=lambda y, v: [(i, x.get(i, u)) for i, u in v])
    y.front()
    z = Session(n, t, listed=lambda z, v: y.listed, got=lambda z, v: [(i, n.opens[cm]) for i, cm in y.listed])
    z.front()
    return repeated(n, t)


def again(between):
    def f(n, t):
        x = Session(n, t)
        x.front()
        between(n)
        Session(n, t).front(x.listed)
        return repeated(n, t)
    return f


def side_by_side(n, t):
    x, y = Session(n, t), Session(n, t)
    x.named()
    y.named(x.listed)
    for z in (x, y):
        z.got and z.uploaded() and (t["store"] == "set-up" or z.projected())
    return repeated(n, t)


def missed(**lies): return lambda n, t: (Session(n, t, **lies).front(), bool(n.missed) or n.fixes() > 0)[1]
late = missed(got=lambda x, v: put(v, 5, x.n.rng.bytes(64)))
one_more = lambda which: dict(listed=lambda x, v: v + [(5, x.n.hosts[5].ahead(x.task["store"]))], got=lambda x, v: put(v, 5, x.n.opens[x.listed[which][1]]))
short = missed(listed=lambda x, v: v[:-1], got=lambda x, v: put(v, 5, x.n.rng.bytes(64)))
left_out = missed(got=lambda x, v: v[:-1])
copied = missed(listed=lambda x, v: put(v, 5, v[0][1]), got=lambda x, v: put(v, 5, v[0][1]))
crossed = missed(listed=lambda x, v: put(v, 0, x.n.hosts[0].ahead("B")))


def swapped(n, t):
    s = n.rng.bytes(64)
    x = Session(n, t, got=lambda x, v: put(v, 5, s))
    x.named() and x.uploaded(listed=put(x.listed, 5, n.commit(t["store"], 5, s)))
    return bool(n.missed)


def asked(x, v):
    """The coordinator forms the name from all that it holds, and asks for the vector."""
    known = x.n.close()
    x.n.vector(x.n.label(x.task, x.n.name(x.task, v, [(j, x.n.opens[cm] if x.n.opens[cm] in known else b"") for j, cm in v])))
    return v


ahead = missed(listed=asked)


def split(n, t):
    x = Session(n, t, tasks={1: dict(t, message=2)})
    x.front()
    return bool(n.missed)


def twice(n, t): return (Session(n, t).front(), Session(n, dict(t, message=2)).front(), n.fixes() > 0)[2]
def twice_vector(n, t): return (Session(n, t).front(), Session(n, dict(t, message=2)).front(), bool(n.missed))[2]
def once(n, t): return (Session(n, t).front(), n.fixes() > 0)[1]


# ---- plays on weights: values fitted to weights, and inputs asked before their toss
def false(lie=(), **lies): return lambda n, t: Session(n, t, lie=lie, **lies).whole() is False
def after(q, *x): return H("view", q.dg, x)


def fit_lane(x, v):
    q = x.p[5]
    psi = q.lane(None, after(q, v), v)
    return [(v[0] + 1) % p, v[1], (v[2] + psi[0]) % p]


def fit_lanes(x, v):
    q = x.p[5]
    w = q.lanes(None, after(q, v), q.claims(q.psi, q.sums, v))
    inv = pow(w[1] * w[5] - w[2] * w[4], -1, p)
    return [(v[0] + w[5] * inv) % p, (v[1] - w[4] * inv) % p]


def fit_second(s, h, om):
    new = [(om[0] + s.w[1]) % p, (om[1] + s.w[4]) % p]
    return new, dot(s.second(None, s.i, h, new, 0), [s.w[1], s.w[4]])


def fit_matrix(s, m): return dict(m, y=s.net.bind(-s.public(None, s.i, m)[0] * s.v["d"] % p), z=0)
def fit_combination(s, m): return (lambda chi: dict(m, o=(m["o"] + chi[1]) % p, l=(m["l"] - chi[0]) % p))(s.public(None, s.i, m)[1])
def fit_mask(s, m): return (lambda m: (lambda chi: dict(m, z=0, y=s.net.bind(chi[0] * pow(chi[2], -1, p) % p)))(s.public(None, s.i, m)[1]))(dict(m, o=(m["o"] + 1) % p))
def fit_column(s, m): return (lambda cw: dict(m, gaps=[cw[1], p - cw[0], 0]))(s.columns(None, s.i, 0, m, s.public(None, s.i, m)[2]))


FIT = dict(lane=false(sums=fit_lane), lanes=false(dict(Y=[1, 0]), df=fit_lanes), second=false(dict(check=fit_second), df=lambda x, v: [(v[0] + 1) % p, v[1]]),
           matrix=false(dict(d=LONG, proof=fit_matrix)), combination=false(dict(d=0, proof=fit_combination)), column=false(dict(proof=fit_column)))


def early(kind):
    """The cheater fixes all its later values. It runs ahead and asks the hashes of a proof after Upload, and the other three after toss 1."""
    def f(n, t):
        sums, df, check, com = [1, 2, 3], [4, 5], ([7, 8], 9), n.bind(dict(sh=[1, 2, 3, 4, 5], Y=[0, 0], E=6, mu=7, d=1))
        m = dict(o=8, l=9, y=n.bind(0), z=0, later=n.bind(0), gaps=[0, 0, 0])
        x = Session(n, t, lie=dict(com=com, proof=lambda s, _: m, check=lambda s, h, om: check), sums=lambda x, v: sums, df=lambda x, v: df)
        guess = lambda e: {j: (x.p[j].rnd[e] if j in n.bad else bytes(32), None) for j in x.S}

        def ask(q, kinds, z):
            q.asks = kinds
            q.toss2(z=z)
            q.program(got=guess(1))
            q.prove(sums=sums)
            q.weigh(df=df)
            q.second(None, 5, 0, *check)
            q.columns(None, 5, 0, m, q.public(None, 5, m)[2])
        x.named() and x.uploaded()
        q = copy.copy(x.p[5])
        q.toss1(ct=sum(u["sa"] for u in x.up.values()), lists={j: (u["com"], u["cms"]) for j, u in x.up.items()})
        q.project(got=guess(0))
        ask(q, KINDS[3:], 0)
        x.projected()
        ask(copy.copy(x.p[5]), KINDS[:3], sum(x.z.values()))
        x.rest()
        return kind in n.missed
    return f


def unnamed(n, t):
    n.weights(2, "early", "lane", None, name=b"?", total=b"?", digest=b"?", values=[1, 2, 3])
    Session(n, t, sums=lambda x, v: [1, 2, 3]).whole()
    return "lane" in n.missed


still, restart = lambda n: None, lambda n: [h.restart() for i, h in n.hosts.items() if i not in n.bad]
both = lambda f, S=ONE: [play(f, S), play(f, S, "round")]
setup = lambda f: [play(f, ALL, "ahead", "set-up"), play(f, ALL, "round", "set-up")]
TABLE = [
    ("own place", "a commitment of the cheaters at an honest place gives one name twice, and a sum on the key", both(planted) + both(planted, TWO)),
    ("unspent", "a spent commitment in a second run gives a sum on the key", both(again(still)) + both(again(still), TWO)),
    ("spent in one act", "two starts side by side on one commitment give a sum on the key", both(side_by_side) + both(side_by_side, TWO)),
    ("no secret on disk", "a secret that outlives a restart gives a sum on the key", both(again(restart)) + both(again(restart), TWO)),
    ("openings", "a secret that is chosen after the honest one has opened", both(late) + both(late, TWO)),
    ("members of the reply", "a reply that leaves the secret of a cheater out", both(left_out)),
    ("kept list", "a list that comes again with the reply", both(swapped)),
    ("the secret waits for the list", "a secret that shows with its commitment", both(ahead)),
    ("secrets in the name", "a name that is known before the honest secret opens", both(ahead)),
    ("task in the name", "two honest parties with two tasks under one name", both(split, TWO)),
    ("name in vectors", "one vector for two runs", both(twice_vector)),
    ("name in leaves", "one stream of a leaf for two runs gives a sum on the key", both(twice)),
    ("draws apart from the secret", "draws from the opened secret give a sum on the key", both(once)),
    ("own place", "a set-up: a planted commitment gives one name twice", setup(planted)),
    ("unspent", "a set-up: a spent commitment gives one name twice", setup(again(still))),
    ("spent in one act", "a set-up: two starts side by side give one name twice", setup(side_by_side)),
    ("no secret on disk", "a set-up: a secret that outlives a restart gives one name twice", setup(again(restart))),
    ("openings", "a set-up: a late secret", setup(late)),
    ("secrets in the name", "a set-up: a name that is known early", setup(ahead)),
    ("task in the name", "a set-up: two tasks under one name", setup(split)),
    ("values in lane, digest in lane", "a spare sum that is fitted to the weights of a lane", both(FIT["lane"])),
    ("values in lanes, digest in lanes", "differences that are fitted to the lanes of Check", both(FIT["lanes"])),
    ("values in second", "a cover that is fitted to the second hash", both(FIT["second"])),
    ("values in matrix", "a mask that is fitted to the matrix", both(FIT["matrix"])),
    ("score in combination, digest in combination", "score and share that are fitted to the combination", both(FIT["combination"])),
    ("samples in combination", "a moved score, and a mask that is fitted to the combination", both(false(dict(d=0, proof=fit_mask)))),
    ("values in column, digest in column", "samples that are fitted to the column test", both(FIT["column"])),
    ("total in lane, digest in lane", "weights of a lane that are asked before toss 2", both(early("lane"))),
    ("total in lanes, digest in lanes, total in lane, digest in lane", "lanes of Check that are asked before it", both(early("lanes"))),
    ("total in second, digest in second, total in lane, digest in lane", "the second hash, asked before it", both(early("second"))),
    *[("total in %s, digest in %s" % (k, k), "the %s hash, asked before toss 1" % k, both(early(k))) for k in KINDS[3:]],
    ("total of toss 2, digest in lane", "weights of a lane on the total of toss 1, asked before toss 2", both(early("lane"))),
    ("name in lane, total in lane, digest in lane", "weights of a lane that are asked before the run is named", both(unnamed)),
]
EVERY = [play(f) for k in KINDS for f in (FIT[k], early(k))]
COUNT = both(missed(**one_more(-1))) + both(short)
IDLE = [
    ("members of the list", "the count of the list, which the openings back", COUNT),
    ("party in a commitment", "the party in a commitment", both(copied) + both(late)),
    ("key and store in a commitment", "key and store in a commitment", [play(crossed)] + both(late)),
    ("list in the name", "the list in the name", both(late) + both(swapped) + both(ahead) + both(split, TWO)),
    (", ".join("name in " + k for k in KINDS), "the name in all six hashes, which totals and digests back", EVERY + [play(unnamed)]),
    (", ".join("total in " + k for k in KINDS), "the total in all six hashes, which the digests back", EVERY),
    (", ".join("digest in " + k for k in KINDS), "the digest in all six hashes, which total and values back", EVERY),
    ("values in lane, values in lanes, claims in second, score in matrix, score in combination, score in column, values in column",
     "the values that a digest also holds, in all six hashes", EVERY),
]
HONEST = [honest(list(S), form) for S in ((0, 2, 4), (1, 2, 3, 5), (0, 1, 2, 3, 4), range(6)) for form in ("ahead", "round")]
HONEST += [honest(ALL, form, "set-up") for form in ("ahead", "round")] + [beside(form, size) for form in ("ahead", "round") for size in (3, 4, 6)]

if __name__ == "__main__":
    failed = []

    def check(text, ok):
        print("ok   " if ok else "FAIL ", text)
        failed.extend([] if ok else [text])
    controls(check, [(rules, "%s (dropped: %s)" % (text, rules), plays) for rules, text, plays in TABLE], IDLE, HONEST, World)
    joined = [(rules.split(", "), plays) for rules, _, plays in TABLE if ", " in rules]
    check("in the %d rows with several rules, each rule that is kept stops all plays of its row" % len(joined),
          not any(f(World(i, set(rules) - {r})) for rules, plays in joined for r in rules for i, f in enumerate(plays)))
    keyed = [(rules.split(", "), plays) for rules, text, plays in TABLE if text.endswith("a sum on the key")]
    fixed = lambda f, i, drop: (lambda n: (f(n), f(n), n.fixes())[2])(World(i, drop))
    check("in the %d rows on the key, the move made twice fixes both values of the key, and no sum on it under all rules" % len(keyed),
          all(fixed(f, i, rules) == 2 and fixed(f, i, ()) == 0 for rules, plays in keyed for i, f in enumerate(plays)))
    goes = lambda rule, **lies: bool(Session(World(0, [rule]).corrupt(4, 5), task_of(ONE), **lies).front())
    check("with these two names left out, the copied and the crossed commitment are taken and the run goes on",
          goes("party in a commitment", listed=lambda x, v: put(v, 5, v[0][1]), got=lambda x, v: put(v, 5, v[0][1])) and goes("key and store in a commitment", listed=lambda x, v: put(v, 0, x.n.hosts[0].ahead("B"))))
    check("with one more commitment at the end of the list a run goes on, under the name that the game has written",
          goes("members of the list", **one_more(-2)) and not play(missed(**one_more(-2)))(World(0, ["members of the list"])))
    check("the plays on a longer and a shorter list work once the test of openings is left out too", all(f(World(i, ["members of the list", "openings"])) for i, f in enumerate(COUNT)))
    print("%d rows with a play, %d rows with none" % (len(TABLE), len(IDLE)))
    sys.exit(1 if failed else 0)
