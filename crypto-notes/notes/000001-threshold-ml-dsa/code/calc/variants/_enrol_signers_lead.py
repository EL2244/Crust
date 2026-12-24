"""The coordinator and the board for enrol_signers_inputs.py. They show the adversary each message of an honest place."""
from itertools import combinations

from _enrol_signers_sign import *

SETS = {"moulin": ("standard", CAP), "graupel": None}


class Stage(World):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop)
        n.tell(ZERO)
        n.target, n.signer, n.ids = None, None, iter(range(10 ** 6))

    def made(n, sid):
        """The key of a run and its public data. The first run that stores makes the key under attack."""
        n.target = n.target or sid
        table = flow(32, "table", sid) if n.signer == "graupel" else None
        public = (flow(32, "pk", sid), H64("table", table) if table else flow(64, "img", sid))
        if sid == n.target:
            n.public = (public[0], table) if table else (public, SETS["moulin"])
        return (n.key if sid == n.target else n.stream(n.engine, ELL, "other key", sid)), public, table

    def post(n, x, board=None):
        if x:
            (n.board if board is None else board).append(n.show(x))
        return x


class Com:
    """A committee as the adversary sees it."""

    def __init__(s, net, K, p): s.net, s.K, s.p, s.c, s.name = net, K, p, seen(net, K), None
    good = property(lambda s: [i for i, x in s.p.items() if not x.corrupt])
    bad = property(lambda s: [i for i, x in s.p.items() if x.corrupt])
    T = property(lambda s: s.c["T"])
    def h(s, i): return s.p[i].held.get(s.name)
    def some(s): return next(h for x in s.p.values() for h in [x.held.get(s.name)] if h)


def first(net, signer, N, T, C, places={}, swap={}, kset=None, code=CODE):
    net.signer = net.signer or signer
    p = {i: places.get(i) or Place(net, "A%d.%d" % (i, next(net.ids)), "first", i in C) for i in range(1, N + 1)}
    return Com(net, dict(signer=signer, T=T, keys=[(x.ek, swap.get(i, x.vk)) for i, x in p.items()], kset=kset or SETS[signer], code=code, label=net.rng.bytes(32)), p)


def keygen(A, hook=lambda at, x: x):
    """One key generation. hook may change what the coordinator hands on."""
    n, run, ps = A.net, next(A.net.ids), A.p
    def each(f):
        out = [n.show(f(i, x)) for i, x in ps.items()]
        return None if any(o is None for i, o in zip(ps, out) if not ps[i].corrupt) else out
    for x in ps.values():
        x.consents.append(("keygen", A.c["hash"]))
    if not (nonces := each(lambda i, x: x.kg_start(run=run, K=A.K, i=i))) or not (commits := each(lambda i, x: x.kg_nonces(run=run, nonces=nonces))):
        return None
    sid = H64("sid", A.c["hash"], nonces)
    got = {i: hook(("points", i), n.dealt(sid, A.T, i)) for i in ps}
    n.show([n.dealt(sid, A.T, i) for i in A.bad])
    A.run = dict(run=run, nonces=nonces, commits=commits, got=got)
    roots = each(lambda i, x: x.kg_points(run=run, commits=commits, f=got[i][0], fb=got[i][1]))
    hook("rooted", roots)
    if not (opens := roots and each(lambda i, x: x.kg_roots(run=run, roots=hook("roots", roots) if not x.corrupt else roots))):
        return None
    for i in A.bad:      # cheaters tag the digest of the others
        r = ps[i].runs[run]
        r["dg"] = ps[A.good[0]].runs[run]["dg"] if A.good else r["dg"]
        opens[i - 1]["tags"] = ps[i].tags(r["keys"], "toss", i, r["dg"], r["piece"])
    lists = each(lambda i, x: x.kg_lists(run=run, pieces=[o["piece"] for o in opens], tags={j: o["tags"].get(i) for j, o in zip(ps, opens)}))
    if not (lists := lists and hook("lists", lists)):
        return None
    late = [ps[i].runs[run]["mine"] for i in ps]
    for i in A.bad:
        ps[i].runs[run]["roots"] = late
    proofs = each(lambda i, x: x.kg_prove(run=run, lists=lists, roots=late))
    names = proofs and each(lambda i, x: x.kg_store(run=run, proofs=proofs))
    A.name = names and names[(A.good or [1])[0] - 1]
    return A.name


def born(net, signer, N, T, C):
    A = first(net, signer, N, T, C)
    assert keygen(A)
    return A


def candidates(A, N, C, orders=(1, 2), told=lambda x: {}, board=None):
    out = [Place(A.net, "B%d.%d" % (k, next(A.net.ids)), "candidate", k in C) for k in range(1, N + 1)]
    for x in out:
        A.net.post(x.enrol(**dict(told=A.c["hash"], K=A.K, code=CODE, orders=orders) | told(x)), board)
    return out


def describe(A, cands, T, o=1, **more):
    return dict(source=A.name, o=o, T=T, entries=[H64("post", x.posted) if hasattr(x, "posted") else None for x in cands], kset=A.c["kset"], key=keyhash(A.some()["public"])) | more


def fit(n, d):
    """We assume that applications consent to a description with fewer than T' entries that are corrupt or empty."""
    who = (lambda x: x) if rule(n, "honest by its maker") else lambda x: n.places.get(x.ek, x)
    return sum(not e or who(n.makers[e]).corrupt for e in d["entries"]) < d["T"]


def approve(A, d, who=None, board=None, **more):
    b = A.net.board if board is None else board
    for i in A.p if who is None else who:
        if fit(A.net, d):
            A.p[i].consents.append(("move", H64("description", d)))
        A.net.post(A.p[i].approve(name=A.name, view=b, desc=d, **more), b)


def deals(A, who=None, board=None, **more):
    b = A.net.board if board is None else board
    return [A.net.post(A.p[i].deal(name=A.name, view=b, **more), b) for i in (A.bad + A.good if who is None else who)]


def claims(A, d, cands, data, board=None, only=None, **more):
    """data is the holder state of some old place, from which the public parts come."""
    b = A.net.board if board is None else board
    B = Com(A.net, dict(desc=d, posts=[next((p for p in b if H64("post", p) == e), None) for e in d["entries"]], code=A.K["code"], signer=A.K["signer"]), {k: x for k, x in enumerate(cands, 1) if x and (not only or k in only)})
    for k, x in B.p.items():
        m = dict(view=b, K=A.K, body=data["body"], public=data["public"], table=data["table"]) | {a: v(k) if callable(v) else v for a, v in more.items()}
        name = x.claim(**m)
        B.name = B.name or name
        if name and x.corrupt:
            x.read()
    return B


def move(A, N, T, C, o=1, told=lambda x: {}, desc={}, cands=None, dealers=None, **more):
    cands = cands or candidates(A, N, C, (o, o + 1), told)
    data, d = A.some(), describe(A, cands, T, o, **desc)
    approve(A, d), deals(A, dealers)
    B = claims(A, d, cands, data, **more)
    B.again = lambda: claims(A, d, cands, data)      # a candidate that refused may still claim on true data
    return B


def erase(A, board=None): return [A.p[i].erase(name=A.name, view=A.net.board if board is None else board) for i in A.good]


def greet(B, skip=(), **more):
    """skip lists pairs (reader, sender) whose greeting is held back."""
    posts = {j: B.net.show(x.greet(name=B.name, **more.get("keys", {}).get(j, {}))) for j, x in B.p.items()}
    for i, x in B.p.items():
        for j, g in posts.items():
            if g and i != j and (i, j) not in skip:
                x.take_greeting(name=B.name, post=g)
        if x.corrupt:
            x.read()
    return posts


def toss(B, S, who=None, ask=True, desc=None, hook=lambda at, i, x: x):
    """A seed session. It gives the statements of the places in who."""
    n, run, who, desc = B.net, next(B.net.ids), sorted(set(S if who is None else who)), desc or B.c["hash"]
    def each(f):
        out = {i: n.show(f(i, B.p[i])) for i in who}
        return None if None in out.values() else out
    for i in who if ask else ():
        B.p[i].consents.append(("seed", desc))
    a = each(lambda i, x: x.seed_start(run=run, name=B.name, desc=desc, S=S))
    fill = lambda got, size: [got.get(j) or flow(size, run, j) for j in S]
    b = a and each(lambda i, x: x.seed_nonces(run=run, nonces=fill(a, 64)))
    c = b and each(lambda i, x: x.seed_commits(run=run, commits=hook("commits", i, fill(b, 32))))
    return c and {i: n.show(B.p[i].seed_pieces(run=run, **hook("pieces", i, dict(pieces=[c[j]["piece"] if j in c else bytes(64) for j in S], tags={j: c[j]["tags"].get(i) for j in c})))) for i in who}


def statement(B, posts, seed=None, desc=None):
    """A statement from honest posts, with the signatures of the cheaters of B."""
    posts = [p for p in (posts or {}).values() if p]
    seed, desc = seed or posts[0]["seed"], desc or B.c["hash"]
    return dict(desc=desc, seed=seed, sigs=[(p["j"], p["sig"]) for p in posts if not B.p[p["j"]].corrupt] + [(j, B.p[j].sign("seed", desc, seed)) for j in B.bad])


def seeded(B, S): return statement(B, toss(B, S)) if B.K["signer"] == "moulin" and "desc" in B.K else None


def batch(B, S, stmt, absent=(), num=lambda i: i, **more):
    """A batch on the places S. It gives the run if all honest ones are ready. stmt may be a function of the place."""
    n, run, T = B.net, next(B.net.ids), [num(i) for i in S]
    order = sorted(S, key=num)
    a = {i: n.show(B.p[i].batch(run=run, name=B.name, kid=H64("kid", B.h(i)["group"]), S=sorted(T), stmt=stmt(i) if callable(stmt) else stmt, **more)) if B.h(i) and i not in absent else None for i in S}
    if any(a[i] is None for i in S if not B.p[i].corrupt and i not in absent):
        return None
    t = {i: n.show(B.p[i].batch_nonces(run=run, nonces=[a[j] or bytes(64) for j in order])) for i in S if a[i]}
    done = []
    for i in (i for i in S if not B.p[i].corrupt and i not in absent):
        r = B.p[i].runs[run]
        made = {num(j): n.F(k, "echo", "final", num(j), num(i), r["sid"], b"") for j in S for k in [r["keys"].get(num(j))] if k in n.close()}      # tags under keys that the adversary knows
        done.append(n.show(B.p[i].batch_ready(run=run, tags={num(j): t[j].get(num(i)) for j in t if t[j]} | made)) is not None)
    return run if all(done) else None


def sign(B, S, run, m=b"\0m", times=ELL, ask=True):
    out = []
    for a in range(times):
        for i in (i for i in S if not B.p[i].corrupt):
            if ask:
                B.p[i].consents.append(("sign", B.name, m))
            out.append(B.net.show(B.p[i].request(run=run, attempt=a, m=m)))
    return all(x is not None for x in out)


def serves(B, S): return greet(B) and (run := batch(B, S, seeded(B, S))) is not None and sign(B, S, run)
def true(B, S): return all(B.h(i) for i in S) and same(sum(B.h(i)["share"] * w for i, w in zip(S, lag(tuple(S), 0))), B.net.key)
def alive(B): return any(true(B, S) for S in combinations(B.good, B.T))
def lost(A, *later): return all(A.p[i].gone for i in A.good) and not any(alive(B) for B in later)
