"""Plays on records, approvals, releases and the honest coordinator, for stateless_gyre_inputs.py."""
from _stateless_gyre_proofs import *

MANY = [b"%d" % k for k in range(400)]


def ran(n, msg, a, **kw): r = Run(n, msg, a, **kw); return r, r.end()
def open_(x): return x is None or isinstance(x, tuple)      # the attempt passed, whether or not the mask came


def pair(n, also=lambda m: True, ctx=b""):
    """A message whose attempts 0 and 1 both pass, with the first signature."""
    for m in MANY:
        (r, x), (s, y) = ran(n, m, 0, ctx=ctx), ran(n, m, 1, ctx=ctx)
        if isinstance(x, tuple) and y != "rejected" and n.p.test(*[s.state()[k] for k in ("w1", "psi", "psi2", "c", "t")]) and also(m):
            return m, r, x, s


def again(n, how):
    """A second valid signature on one message."""
    n.born(yes=MANY)
    rej = lambda r: {j: {0: r.last[j]["rejected"]} for j in n.good}
    fails = lambda m, a, **kw: (lambda r, x: r if x == "rejected" else None)(*ran(n, m, a, **kw))
    other = {}
    if how == "record":      # a stranger whom the callers take as a dealer hands out a record under the same public key, with a secret of its own
        other["key"] = n.deal(b"stranger", like=n.key, keep=("rho", "t"))
        [x.approve(other["key"]["kd"], b"", m) for x in n.P.values() for m in MANY]

    def under(code, f):
        for x in n.P.values():
            x.code = code
        out = f()
        for x in n.P.values():
            x.code = ONE
        return out
    m, r, sig, s = pair(n, dict(record=lambda m: fails(m, 0, **other), version=lambda m: under(NEXT, lambda: fails(m, 0))).get(how, lambda m: True))
    later = next(x for a in range(2, 30) for x in [fails(m, a)] if x)
    if how in ("low", "high", "say"):
        tries = [ran(n, m, a)[1] for a in (range(-1, -9, -1) if how == "low" else range(CAP, CAP + 4))] if how != "say" else [ran(n, m, 0, say=dict(code=("version %d" % k, b"", None)))[1] for k in range(8)]
        return any(x != sig and n.signed(m, x) for x in tries if isinstance(x, tuple))
    if how == "word":      # the last answer, asked for at the check on a false void
        f = r.fork(0)
        f.to(1, {1: dict(values=lambda o: 0 * o)})
        f.last = {j: f.ask(j, "end") for j in n.good}
        if not all(x and "rejected" in x for x in f.last.values()):
            return False
    if how in ("void", "A", "B", "psi"):      # attempt 0 once more, on a false path that fails
        k, lie = dict(B=(4, lambda o: np.append(o[:n.p.sw], 1 + 0 * o[n.p.sw:])), psi=(14, None)).get(how, (1, lambda o: 0 * o))
        f = r.fork(k - 1)
        bad = lambda j, got: ({f.c: at({0: 0 * got[j]["vec"], j: got[j]["vec"]}, f.c)}, {i: b"x" * 32 for i in n.all if i != j})
        if f.end({k: dict(values=lie) if lie else dict(give=bad), k + 1: dict(skip=True)}) != "rejected":
            return False
    s.rej = dict(word=lambda: rej(f), void=lambda: rej(f), A=lambda: rej(f), B=lambda: rej(f), psi=lambda: rej(f), none=dict, memory=dict, mac=lambda: {j: {0: (14, b"v" * 32, b"x" * 32)} for j in n.good},
                 transcript=lambda: {j: {0: dict(start=r.known[j], rounds=[], cookie=None)} for j in n.good}, state=lambda: {j: {0: dict(start=later.known[j], rounds=later.back[j][13:], cookie=None)} for j in n.good},
                 fact=lambda: {j: {0: r.cook[13][j]} for j in n.good}, attempt=lambda: rej(later), record=lambda: rej(fails(m, 0, **other)), version=lambda: rej(under(NEXT, lambda: fails(m, 0))),
                 mu=lambda: rej(next(x for q in MANY[::-1] for x in [fails(q, 0)] if x)))[how]()
    if how == "transcript":
        s.rej = {j: {0: dict(start=r.known[j], rounds=r.back[j][13:], cookie=None)} for j in n.good}
    if how == "memory":
        s.force = {j: dict(a=0) for j in n.good}
    two = s.end()
    own = under(NEXT, lambda: sign(n, m)[0]) if how == "version" else None      # the other version has a signature of its own, which does not count
    return isinstance(two, tuple) and two not in (sig, own) and n.signed(m, sig) and n.signed(m, two)


def failed_mask(n, how):
    """A point of the mask of an attempt that fails on true values."""
    n.born(yes=MANY)
    r = next(r for m in MANY for r, x in [ran(n, m, 0)] if x == "rejected" and r.at == 14)
    s = r.fork(13, say=dict(verdict=True) if how == "say" else {})
    mid = lambda j, got: ({s.c: at({0: np.array([Q // 2] * n.p.nl + [16 * V0] * n.p.nk), j: got[j]["vec"]}, s.c)}, {i: b"x" * 32 for i in n.all if i != j})
    s.end({14: dict(give=mid)} if how == "tags" else {})
    m = {j: x["m"] for j, x in s.last.items() if x and "m" in x and j in n.good}
    return len(m) > n.d and np.array_equal(digits(at(m, 0), 1024, 2)[:n.p.nl], (judge(r, 13, lambda q: q["m"]) + n.p.off) % Q)


def forged(n, how):
    """A valid signature on a pair of context and message that no honest party approved for this key."""
    long = b"c" * 256
    n.born(yes=[M] if how == "mu" else [])
    ctx, msg, say, aim = b"", M, {}, M
    if how == "kd":
        other = n.deal(b"another dealer")
        [x.approve(other["kd"], b"", M) for x in n.P.values()]
    if how == "context":
        [x.approve(n.key["kd"], long, M) for x in n.P.values()]
        ctx, aim = long, long + M
    if how == "mu":
        say, aim = dict(mu=n.p.mu(n.p.pk(n.key["rho"], n.key["t"]), b"", M2)), M2
    rej = {j: {} for j in n.all}
    for a in range(12):
        r = Run(n, msg, a, ctx, say)
        r.rej = rej
        x = r.end()
        if x != "rejected":
            return n.signed(aim, x)
        [rej[j].update({a: r.last[j]["rejected"]}) for j in n.all]


def early(n, how):
    """The value of a round of the beacon before the word for its last step. The cheater coordinates."""
    n.code = GATED
    n.born(yes=())
    for x in n.P.values():
        x.approve(n.key["kd"], b"beacon", b"round 7")
        how == "other" and x.release(n.key["kd"], b"round 6")
    return n.signed(b"round 7", Lead(n, me=n.C[0]).run(b"round 7", ctx=b"beacon", ticks=200).get(b"round 7", [None])[0], b"beacon")


def none(n, msg=M, ticks=200, **kw): return not n.signed(msg, Lead(n, **kw).run(msg, ticks=ticks).get(msg, [None])[0])


def stalls(n, how):
    """A record is taken, and no signature comes, or an honest party is named."""
    if how in ("label", "offset"):
        n.born(yes=MANY)
        low = lambda m: any((x + 288) % Q > 1023 for x in at({j: n.P[j].start(n.P[j].setting(n.key["kd"], b"", m, {}), 0)["m"] for j in (1, 2)}, 0))
        m = next(m for m in MANY if (how == "label" or low(m)) and (ran(n, m, 0)[1] == "rejected") == (how == "label"))
        return none(n, m)
    if how in ("enough", "size"):
        n.born(*(3, 1) if how == "enough" else (6, 1), **({} if how == "enough" else dict(d=2, blocks=((1, 2, 3), (3, 4), (5, 6)))))
        n.evil = lambda *a: False
        return n.key["kd"] in n.P[1].disk and none(n)
    if how == "anew":      # a dealer deals one key twice, and the deals reach other parties
        n.born()
        n.P[3].disk = {}
        n.P[3].approve(n.deal(b"dealer", to={3: n.P[3]}, like=n.key, keep=("s1", "s2", "rho", "t", "pairs"))["kd"], b"", M)
        x = Lead(n)
        x.run(M, ticks=200)
        return 3 in x.named
    if how == "link":      # cheater 6 holds all seeds of party 5, and deals it a record of its own on the true public part
        n.born(6, 1, d=2, blocks=PAIRS)
        mine, n.P[5].disk = n.P[6].disk[n.key["kd"]][0], {}
        n.P[5].expect(b"dealer", n.set)
        n.deal(b"stranger", to={5: n.P[5]}, like=mine, keep=("rho", "t", "seeds"), expect=False, hashes=mine["hashes"])
        n.deal(b"dealer", to={5: n.P[5]}, like=n.key, keep=("s1", "s2", "rho", "t", "poly", "seeds", "pairs"))
        n.evil = lambda *a: False
        return none(n, ticks=400)
    n.born()
    true_, x = n.key, n.P[3]
    if how != "late":
        x.disk = {}
    x.expect(b"dealer", n.set)
    n.deal(b"stranger", to={3: x}, like=true_, keep=("rho", "t"), expect=how in ("first", "late", "hashes"), hashes=true_["pub"]["hashes"] if how == "hashes" else None, kd=true_["kd"])
    if how != "late":
        n.deal(b"dealer", to={3: x}, like=true_, keep=("s1", "s2", "rho", "t", "poly", "seeds", "pairs"), expect=how != "once", kd=true_["kd"])      # once: the caller gives no second word
    n.evil = lambda *a: False
    return none(n)


def copy_of(n, r, j, seeds):
    """The share of party j, from its point of psi and the seeds from which this point came."""
    x = copy.copy(n.P[r.c])
    rec = dict(x.disk[n.key["kd"]][0], seeds=seeds, s1=zeros(n.p.nl))
    x.j, x.mem, x.passed, x.disk = j, {}, set(), {n.key["kd"]: (rec, 0)}
    st = x.replay(x.setting(n.key["kd"], b"", M, {}), r.a, None, r.back[j][:13], None)
    return eighth(n, st["c"], r.vecs[14][j]["vec"] - response(n.p, st))


def seeds(n, how):
    """The cheater knows all seeds of an honest party."""
    hole = ((1, 2), (3, 4), (1, 3))
    if how in ("keys", "copy"):      # or it stands at two numbers, with one identity key in all lists, or (copy) with a second one in the dealer's list alone, and honest parties take the record
        n.born(C=(1,))
        (n.P[3].sk, n.P[3].vk), n.P[3].corrupt = (n.P[1].sk, n.P[1].vk) if how == "keys" else n.pair("sig"), True
        told = dict(n.set, parties=tuple(x.vk for x in n.P.values()))
        n.set = told if how == "keys" else n.set
        n.key = n.deal(b"dealer", told=told)
        return all(n.key["kd"] in n.P[j].disk for j in (2, 4)) and n.falls(at({j: n.P[j].disk[n.key["kd"]][0]["s1"] for j in (1, 3)}, 0))
    n.born(6, 1, d=2, blocks=hole if how == "cover" else PAIRS)
    if how in ("list", "d"):      # the dealer's copy names other blocks or another degree
        n.key = n.deal(b"dealer", told=dict(n.set, **(dict(blocks=hole) if how == "list" else dict(d=1))))
        [x.approve(n.key["kd"], b"", M) for x in n.P.values()]
    if n.key["kd"] not in n.P[1].disk:
        return False
    r, mine = live(n, 14), n.P[6].disk[n.key["kd"]][0]["seeds"]
    got = lambda j: copy_of(n, r, j, {B: k for B, k in mine.items() if j not in B})
    return n.falls(at(shares(n) | {j: got(j) for j in ((5,) if how in ("degree", "d") else (4, 5))}, 0))


def flipped(n):
    """One bit flips in the store of party j, in a seed that the cheater holds too. The cheater finds the bit, and two answers in round 1 give the points of j on the inputs."""
    r, (j, i), m = live(n.born(), 14), n.good[:2], 23 * n.p.sy
    flip = lambda k, b: (int.from_bytes(k) ^ 1 << b).to_bytes(32)
    rec = n.P[j].disk[n.key["kd"]][0]
    rec["seeds"] = rec["seeds"] | {(i,): flip(rec["seeds"][i,], int(n.rng.integers(256)))}
    n.P[j].restart()
    o = r.ask(j, "points", np.arange(m), start=None, rounds=[])
    if not o:
        return False
    C, st = r.ctx_(), r.fork(0).state()
    for B, b in ((B, b) for B in C["seeds"] if j not in B for b in range(256)):
        moved = lambda size, *label: (vals(flip(C["seeds"][B], b), size, label) - vals(C["seeds"][B], size, label))[:m] * lag((0,) + B, j)[0] % Q
        d, z = moved(n.p.inputs, "input", n.P[r.c].names(C, "label", r.a)), moved(n.p.bits, "zero", st["V"], 1)
        a = at({r.c: st["a"][:m], j: (o["points"] - r.pts[1][j][:m] - j * z - d * d) % Q * inv(2 * d % Q) % Q}, 0)
        if np.array_equal(a * a % Q, r.o(1)[:m]):
            return key_from(r, a)


def retag(s, j, req, body):
    x = s.n.P[j]
    mark = x.form("answer request", G(*[req[k] for k in ("kd", "ctx", "msg", "a", "start", "rounds", "cookie", "rejections", "do")]))
    body = {k: v for k, v in body.items() if k != "tag"}
    return dict(body, tag=x.tag(x.setting(req["kd"], req["ctx"], req["msg"], {}), "answer", j, req["lead"], None, mark, body))


def step_of(req): return (req["start"] or (0,))[0] + len(req["rounds"])
def inner(s, j, req): x = s.n.P[j]; c = x.setting(req["kd"], req["ctx"], req["msg"], {}); return x, c, x.replay(c, req["a"], req["start"], req["rounds"], req["cookie"])


def cheat(how, at_=None):
    """A cheater beside the honest coordinator. at_ limits it to requests with this number of steps behind them, and a silent one to those with this number or more."""
    def evil(s, j, req, ask):
        kind, k = req["do"][0], step_of(req)
        if how == "silent" and (at_ is None or k >= at_):
            return False
        o = ask()
        if not o or "lacks" in o or at_ is not None and k != at_:
            return o
        key, some = dict(points="points", ends="ends", open="vec", end="m").get(kind), lambda: {i: t for i, t in o["tags"].items() if i in s.n.good[:s.n.d + 1] or i in s.n.C}
        if how in ("false", kind) and key in o:
            return retag(s, j, req, dict(o, **{key: (o[key] + 1) % Q}))
        if how == "sum" and kind == "prove":
            return retag(s, j, req, dict(o, proof=((o["proof"][0] + 1) % Q, o["proof"][1])))
        if how == "proof" and kind == "prove" or how == "second" and kind == "prove" and not req["do"][2]:      # second: the true proof follows, with its signature
            return retag(s, j, req, dict(o, proof=(o["proof"][0], (o["proof"][1] + 1) % Q), tags={}))
        if how in ("tags", "junk") and kind == "prove":
            return retag(s, j, req, dict(o, tags={}, sig=b"x" * 32)) if how == "junk" or not req["do"][2] else False
        if how == "long" and kind == "prove":      # two values too many, under true tags
            (x, c, st), pf = inner(s, j, req), (o["proof"][0], np.concatenate([o["proof"][1], o["proof"][1][:2]]))
            return retag(s, j, req, dict(o, proof=pf, tags=x.tags(c, "proof", st["V"], req["do"][1], pf), sig=s.n.sign(x.sk, x.item(c, j, st["V"], req["do"][1], pf))))
        if how == "bare":      # fields that are missing or of another kind
            return retag(s, j, req, [{q: v for q, v in o.items() if q not in ("tags", "sig")}, dict(o, cookie=()), dict(o, proof=7), dict(cookie=o.get("cookie"), complain=7)][s.t % 4])
        if how == "bad" and kind == "prove":      # false tags, and no signature
            return not req["do"][2] and retag(s, j, req, dict(o, tags={i: b"x" * 32 for i in o["tags"]}))
        if how in ("tags", "junk", "bad") and kind == "ends":
            return False
        if how == "split" and kind == "prove" and j == s.n.C[0]:      # tags for some parties only, and no signature
            return not req["do"][2] and retag(s, j, req, dict(o, tags=some()))
        if how == "split" and ("ends" in o or "vec" in o):
            return retag(s, j, req, dict(o, tags=some()))
        if how == "lacks" and kind == "prove":
            return retag(s, j, req, dict(lacks=True))
        if how == "complain" and kind == "ends":
            return retag(s, j, req, dict(cookie=o["cookie"], complain=[h for h, *_ in req["do"][2] if h != j]))
        return o
    return evil


def mute(k, chk, wait=None):
    """False points at step k. The proof in the check at step chk never comes, or it comes with a sum that fits the false points, after some ticks or (wait 0) once the coordinator has left the view."""
    def evil(s, j, req, ask):
        if req["do"][0] != "prove" or step_of(req) != chk:
            return cheat("points", k)(s, j, req, ask)
        W = req["do"][1]
        q = next(q for q in s.open if q["j"] == j and q["do"]()[0] == "prove" and q["do"]()[1] is W)
        if wait is None or (s.t < wait + q["t"] if wait else q["views"][:chk + 1] == q["A"]["views"][:chk + 1]):
            return False
        o, (x, c, st) = ask(), inner(s, j, req)
        if not o or "proof" not in o:
            return o
        g, edge = x.lists(c, st, W), np.cumsum([0] + [len(p["o"]) for p in st["phase"]])[k - chk + len(st["phase"]):]
        w = zeros(len(g))
        for win, i in W:
            w[i] = lag(win, 0)[win.index(j)] * ((i >= edge[0]) & (i < edge[1])) if j in win else 0
        pf = x.prove(c, st, W, g, dict(nu=(g * w[:, None] % Q).sum(0) % Q))
        return retag(s, j, req, dict(o, proof=pf, tags=x.tags(c, "proof", st["V"], W, pf), sig=s.n.sign(x.sk, x.item(c, j, st["V"], W, pf))))
    return evil


def swing(s, j, req, ask):
    """False points in round 8, the first points of round 13 only once the coordinator has left their view, and no proof in check C."""
    q = next(q for q in s.open if q["j"] == j and q["do"]()[1:2] and q["do"]()[1] is req["do"][1]) if req["do"][0] == "points" and step_of(req) == 10 else None
    if q and q["A"].setdefault("held", q) is q and q["views"][:11] == q["A"]["views"][:11]:
        return False
    return mute(5, 11)(s, j, req, ask)


def order(n, k, first):
    """One cheater among four. Two lists pass in the check at step k, that of calm with a proof that has tags for two parties, and that of the honest parties. first: the honest one passes first."""
    seen = {}
    handed = lambda s, a: any(q["A"]["a"] == a and len(q["T"]) > k for q in s.open)
    lists = lambda s, a: {id(r["do"][1]) for j, r, o in s.old if r["a"] == a and r["do"][0] == "prove" and step_of(r) == k}

    def evil(s, j, req, ask):
        if step_of(req) != k:
            return step_of(req) < k and ask()
        if req["do"][0] == "prove" and (req["do"][2] or len(lists(s, req["a"])) < 2 or first and not handed(s, req["a"])):
            return False
        o = ask()
        return retag(s, j, req, dict(o, tags={i: o["tags"][i] for i in (2, 3) if "proof" in o})) if o and "tags" in o else o

    def hold(s, q, req):
        kind, a = req["do"][0], req["a"]
        if step_of(req) != k or q["j"] != 4 or 1 in provers(req["do"][1]):
            return False
        if not first or kind == "prove":
            return not first and kind == "prove" and not handed(s, a)
        seen[a] = seen.get(a) or next((s.t for i, r, o in s.old if i == 4 and "complain" in o and r["a"] == a and step_of(r) == k), None)
        return seen[a] is None or s.t < seen[a] + 3
    n.evil, n.hold = evil, hold


def swap(at_, aid=None):
    """The true proof with no tag for party 4, then another proof with a signature, and last the ends on the first one. A second cheater aid gives true proofs, and it alone gives the ends."""
    first = {}

    def evil(s, j, req, ask):
        o, kind = ask(), req["do"][0]
        if not o or "lacks" in o or step_of(req) != at_ or kind not in ("prove", "ends"):
            return o
        (x, c, st), W = inner(s, j, req), req["do"][1]
        if kind == "prove" and j == aid:
            return o
        if kind == "prove" and not req["do"][2]:
            first[G(W)] = o["proof"]
            return retag(s, j, req, dict(o, tags={i: t for i, t in o["tags"].items() if i != 4} if aid else {i: o["tags"][i] for i in (2, 3)}))
        if kind == "prove":
            pf = (o["proof"][0], (o["proof"][1] + 1) % Q)
            return retag(s, j, req, dict(o, proof=pf, sig=s.n.sign(x.sk, x.item(c, j, st["V"], W, pf))))
        if aid and j != aid or (not aid or G(W) in first) and not any(i == 4 and "ends" in p and r["do"][1] is W for i, r, p in s.old):
            return False
        old = [(h, *(first.get(G(W), (nu, P)) if h == (s.n.C[0] if aid else j) else (nu, P))) for h, nu, P in req["do"][2]]
        v = x.ends(c, st, W, x.lists(c, st, W), old)
        return retag(s, j, req, dict(cookie=o["cookie"], ends=v, tags=x.tags(c, "ends", st["V"], W, old, v)))
    return evil


def outside(s, j, req, ask):
    """Late once, a proof with no tags, no signature, and a complaint on the parties that lie in no window."""
    kind = req["do"][0]
    if s.t < 4 or kind == "prove" and req["do"][2]:
        return False
    o = ask()
    if o and kind == "prove" and "tags" in o:
        return retag(s, j, req, dict(o, tags={}))
    if o and kind == "ends" and "cookie" in o:
        return retag(s, j, req, dict(cookie=o["cookie"], complain=[h for h in s.n.all if h not in provers(req["do"][1])]))
    return o


def nagging(s, j, req, ask):
    """A proof with no tags, no signature, and a complaint on all other provers at each request for ends."""
    kind = req["do"][0]
    o = not (kind == "prove" and req["do"][2]) and ask()
    if o and kind == "prove" and "tags" in o:
        return retag(s, j, req, dict(o, tags={}))
    if o and kind == "ends" and "cookie" in o:
        return retag(s, j, req, dict(cookie=o["cookie"], complain=[h for h in provers(req["do"][1]) if h != j]))
    return o


def parted():
    """Late once, a tag for party 2 alone, one complaint on prover 3, another proof with the signature, and no ends."""
    said = set()

    def evil(s, j, req, ask):
        kind = req["do"][0]
        o = s.t >= 4 and ask()
        if not o or "lacks" in o or step_of(req) != 2 or kind not in ("prove", "ends"):
            return o
        (x, c, st), W = inner(s, j, req), req["do"][1]
        if kind == "prove" and not req["do"][2]:
            return retag(s, j, req, dict(o, tags={2: o["tags"][2]}))
        if kind == "prove":
            pf = (o["proof"][0], (o["proof"][1] + 1) % Q)
            return retag(s, j, req, dict(o, proof=pf, sig=s.n.sign(x.sk, x.item(c, j, st["V"], W, pf))))
        if G(W) in said or 3 not in provers(W) or 3 in req["do"][4]:
            return False
        said.add(G(W))
        return retag(s, j, req, dict(cookie=o["cookie"], complain=[3]))
    return evil


def led(n, how, anew=True):
    """The honest coordinator names an honest party, gives no signature, or gives a false one."""
    n.born(7, 2, C=(1, 5), yes=(M,)) if how in ("split", "aided") else n.born(C=(1,), yes=MANY if how == "lower" else (M,))
    msg = next(m for m in MANY if sign(n, m)[1] == 1) if how == "lower" else M
    x, msgs, moved = Lead(n, me=2), (msg,), lambda j: lambda s, i, req, o: dict(o, points=(o["points"] + 1) % Q) if i == j and o and "points" in o and s.t == 1 else o
    if how in ("wire", "own"):
        n.wire = moved(3 if how == "wire" else 2)
    if how == "replay":      # an older answer of party 3, of the same kind and length
        n.wire = lambda s, j, req, o: next((p for i, _, p in s.old if i == j == 3 and o and "points" in o and "points" in p and len(p["points"]) == len(o["points"]) and s.t < 20), o)
    if how == "ends":
        n.late = {4: lambda t, kind, A: kind == "ends" and t < 12}
    if how == "lacks":
        n.late = {j: lambda t, kind, A: kind == "prove" and t % 5 for j in (3, 4)}
    if how == "approval":
        yes, n.P[3].yes = n.P[3].yes, set()
        n.clock = lambda t: t == 5 and n.P[3].yes.update(yes)
    if how in ("cookie", "lower"):      # party 3 restarts once, and (anew) has a new cookie key, as after a repair under a new draw
        def redraw(t, done=[]):
            if not done and (t == 8 and how == "cookie" or how == "lower" and any(q["A"]["a"] == 1 and q["do"]()[0] == "open" for q in x.open) and n.P[3].mem):
                rec = dict(n.P[3].disk[x.kd][0], **(dict(ck=b"n" * 32) if anew else {}))
                n.P[3].disk[x.kd] = (rec, G(rec))
                n.P[3].restart()
                done.append(t)
        n.clock = redraw
    if how in ("scope", "serial"):
        [n.P[j].approve(n.key["kd"], b"", M2) for j in (2, 4)]
        msgs = (M2, M)
    n.evil = dict(view=cheat("points", 6), false=cheat("end"), mute=mute(5, 11), void=mute(0, 1), swing=swing, outside=outside, nagging=nagging, parted=parted(), quiet=lambda s, j, req, ask: req["do"][0] != "prove" and ask(), late=mute(5, 11, 0), swap=swap(2), aided=swap(2, 5), split=lambda s, j, req, ask: step_of(req) <= 4 and cheat("split", 4)(s, j, req, ask), wire=None, own=None, replay=None).get(
        how, cheat(how if how in ("ends", "junk", "bad", "long", "lacks", "complain", "end", "second") else "silent"))
    if how == "order":
        order(n, 4, True)
    x.calm = how != "swing"
    sig = x.run(*msgs, ticks=dict(split=150, aided=25).get(how, 250)).get(msg, [None])[0]
    if how == "false":
        return sig is not None and not n.signed(msg, sig)
    return bool(x.named & set(n.good)) if how in ("wire", "own", "replay", "view", "ends", "swap", "aided") else not n.signed(msg, sig)
