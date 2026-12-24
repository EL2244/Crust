"""Plays on sessions, checks, tests and accounts (Tables B and C of proofs/exact-stateless.md). Each gives True if the move works."""
import _names_stateless as NS
from _yedoma_stateless_foe import *

C19, FLAG0, FETCH, SHIFT = ("add 23", 42, 1), ("flag", 4, 1), ("fetch", "w"), ("shift", "w")
first = lambda e: e ^ (np.arange(len(e)) == 0).astype(e.dtype)
rows = lambda e: (e + np.tile(np.arange(4), len(e) // 4)) % p
def cut_line(e): e = e.reshape(3, -1); e[:, np.nonzero(e.any(0))[0][0]] = 0; return e.ravel()
def digit(w, M): r = w.truth(); return (r.draw(P, fixed(r, w.pub.mu(M), "nonce", 0), 80) + 8191) >> 19 & 1
def steps(w, M, dx): y = w.nonce(M, 0).ravel(); return bool((apart(w, dx)[:-1] == (y[:-1] - y[1:]) % Q).all())
def row_of(w, o, v): return v is not None and (v - o.true[SHIFT])[0] % p == w.attempt(NEAR, 0).near[0][0] >> 4

def no_A(n): w = world(n, TWO); o, S = record(w, TWO); h = branch(o, S, C19, lambda e: e ^ 1, "h"); return h is not None and ((h ^ o.true["h"])[:80] == digit(w, TWO)).mean() > .9
def no_2(n): w = world(n, TWO); o, S = record(w, TWO); D = branch(o, S, "h", cut_line, "D"); return D is not None and steps(w, TWO, o.true["D"] - D)
def no_B(n):
    w = world(n, NEAR); o, S = record(w, NEAR); a = branch(o, S, FLAG0, first, ("theta", "y", 1))
    return a is not None and word((o.seen["theta", "y", 0] ^ o.true["theta", "y", 0]).reshape(4, -1))[0] + 16 * word((a ^ o.true["theta", "y", 1]).reshape(2, -1))[0] == w.attempt(NEAR, 0).near[1][0]
def no_C(n, prepare=None, skip=()):
    w = world(n, NEAR); o, S = record(w, NEAR); prepare and prepare(w, o, S); return row_of(w, o, branch(o, S, FETCH, rows, SHIFT, skip))
def marks(n):      # each shift of the reply to Shift halves what is left, so the marks give the value at a near place modulo p
    w = world(n, NEAR); t = w.attempt(NEAR, 0); u = t.u[t.near[0][0]]; left = np.arange(p); hit = lambda d: (left + d + 196) % p < 393
    while len(left) > 1:
        d = min(range(1, p), key=lambda d: abs(2 * hit(d).sum() - len(left))); o, S = record(w, NEAR); branch(o, S, SHIFT, lambda e: (e + d) % p, lambda S: S.nodes[-1].step != "round" or ("marks", "w") in o.seen)
        if (x := o.seen.get(("marks", "w"), o.seen.get(("mark", "w")))) is None: return False
        left = left[hit(d) == x[0]]
    return left.tolist() == [(u if u < G // 2 else u - G) % p]
def false_fact(name, lie):
    def play(n): w = world(n, TWO); o, S = record(w, TWO, (0, 1)); branch(o, S, name, lie, lambda S: False); return after(o, TWO, 1)
    return play
def few(e): e = e.reshape(3, -1); e[:, :80] = 0; return e.ravel()
def add_line(e): e = e.reshape(3, -1); e[0, np.nonzero(~e[:, :80].any(0))[0][0]] = 32; return e.ravel()
def new_line(n):      # a byte that is no bit weighs nothing in test 2 and keeps a line with h = 0
    w = world(n, TWO); o, S = record(w, TWO); k = int(np.argmin(word(o.true["h"].reshape(3, -1))[:80] > 0)); D = branch(o, S, "h", add_line, "D"); y = w.nonce(TWO, 0).ravel()
    return D is not None and bool(o.good(S, "test 2", at(S, "test 2"))) and bool((apart(w, o.true["D"] - D)[k + 1:] == (y[k + 1:] - y[k:-1]) % Q).all())
def false_gate(n):
    w = world(n, TWO); o, S = record(w, TWO, (0, 1)); o.last(TWO, 0); V, e, mid = o.seen["low"], counts(w, TWO)[2], word(o.true["mid", 0].reshape(10, -1)); up = np.zeros(len(mid), np.int64)
    up[:64] = (V - 197) // 1024 * (e > 1300); up[mid + up > 1023] = 0; o.facts = {x: c for x, c in o.facts.items() if x[0] != "gate"}
    branch(o, S, ("mid", 0), lambda x: bits(mid + up, 10).ravel(), lambda S: "check B" in S.done, ("check B",)); return o.last(TWO, 0) == "count" and after(o, TWO, 1)
def on_false(how, N=4, name="check C"):
    """A false Fetch, then a way to a pass at an honest party."""
    def play(n):
        w = world(n, NEAR, N=N)
        if w.kid is None: return False
        o, S = record(w, NEAR, lead=2)
        if branch(o, S, FETCH, rows, lambda S: name in S.nodes[-1].marks) is None: return False
        how(w, o, S); return bool(o.good(S, name))
    return play
def by_all(forge):
    def how(w, o, S):
        c = dict(name="check C", n=bytes(8), kind="all", view=[]); sent = o.outs(lambda j: o.ask(j, S, "check", check=c)); h = o.own(); h.node, h.g0 = S.nodes[-1], S.g0; g = h.chain(c)[1].g * h.forms("g(n) in a tag")
        for v in w.good: o.ask(v, S, "none", tests=[dict(kind="check", check=c, got=forge(o, v, sent, lambda x: (1, x, o.mac(v, "all", g, x))))])
    return how
line = lambda sent, a, b, x: {r: through(RING[r], {a: sent[a]["values"][r], b: sent[b]["values"][r]}, x) for r in sent[a]["values"]}
true = lambda sent, v, who: [(j, sent[j]["values"], sent[j]["tags"][v]) for j in who if j != v]
other = lambda sent, v: next(j for j in sent if j not in (1, v))
two_of_three = by_all(lambda o, v, s, mine: [mine(line(s, v, other(s, v), 1))] + true(s, v, [other(s, v)]))
as_sent = by_all(lambda o, v, s, mine: true(s, v, s))
mirror = by_all(lambda o, v, s, mine: [mine(s[v]["values"])] + [(j, s[v]["values"], s[v]["tags"][j]) for j in s if j not in (1, v)])
made_up = by_all(lambda o, v, s, mine: [(j, s[v]["values"], b"") for j in s if j != v])
thrice = by_all(lambda o, v, s, mine: [mine(s[1]["values"])] * 3)
empty = by_all(lambda o, v, s, mine: [mine(s[1]["values"] | {"P": s[1]["values"]["P"][:0]})] + true(s, v, set(s) - {1}))
def old_values(w, o, S):      # values and tags of another number
    c = dict(name="check C", n=bytes(7) + b"1", kind="all", view=[]); old = o.outs(lambda j: o.ask(j, S, "check", check=c)); by_all(lambda o, v, s, mine: true(old, v, old))(w, o, S)
def chain_(o, S, num_=bytes(8), name="check C", **shift):
    """A check by folds with shifts of replies in the ring modulo p. Gives the value of W_1, the request, the last node and the entries."""
    o.move = lambda r: r.update({(x, "P"): W_.add(r[x, "P"], d) for x, d in shift.items() if (x, "P") in r}); x = o.folds(S, name, len(S.view), num_); o.move = None
    if x is None: return None
    c, node, ends = x; h = o.own(); return through(W_, {1: node.out[W_][:1], 2: W_.sub(ends[2][1]["P"], h.pad(W_, node.g, 2, 1))}, 0), c, node, ends
def give(o, S, x, change=lambda v, j, e: e):
    for v in o.w.good: o.ask(v, S, "none", tests=[dict(kind="check", check=x[1], got=[(j, change(v, j, e[v])) for j, e in x[3].items() if j != v])])
neg = lambda x: W_.sub(W_.zero(1), x)
def plain_ends(w, o, S): give(o, S, chain_(o, S))
def read_W(w, o, S): give(o, S, chain_(o, S, W=neg(chain_(o, S)[0])))
def one_blind(w, o, S): give(o, S, chain_(o, S, Wv=np.repeat(neg(chain_(o, S)[0]), 4, 0)))
def early_blind(w, o, S): a, b = chain_(o, S)[0], chain_(o, S, W=W_.up(N_.at(1)))[0]; give(o, S, chain_(o, S, W=neg(W_.mul(a, W_.inv(W_.sub(b, a))))))
def known_error(w, o, S):
    x = chain_(o, S); root, node = x[2], x[2]; trail = []
    while node: trail.append(node); node = node.up
    trail.reverse(); rs = [r for r in S.nodes[-1].marks["check C"].rows if r[0].fam == W_.fam]; wt = tensor(W_, sum(len(r[2]) for r in rs), H(trail[0].g, "P")); E = W_.total(W_.sc(rows(np.zeros(len(rs[0][2]), np.int64)), wt[:len(rs[0][2])]))
    for a, b in zip(trail, trail[1:]):
        for pl in a.places:
            if pl.name[:2] == ("level", "P"): E = W_.mul(E, basis(W_, pl.n + 1, values(W_, 1, None, b.g, "P").tobytes())[0])
    give(o, S, chain_(o, S, W=E)); give(o, S, chain_(o, S, W=neg(E)))
def unpad(learn):
    def how(w, o, S):
        T = record(w, NEAR, lead=2)[1]; o.back(T, at(T, "check C")); pads = {}
        if learn: y = chain_(o, T); pads = {(j, v): W_.sub(e[v]["P"], through(W_, {0: W_.zero(1), 1: y[2].out[W_][v - 1:v]}, j)) for j, e in y[3].items() for v in e}
        x = chain_(o, S); val = {v: through(W_, {1: x[2].out[W_][v - 1:v], (j := other(x[3], v)): W_.sub(x[3][j][v]["P"], pads.get((j, v), W_.zero(1)))}, 0) for v in w.good}
        give(o, S, x, lambda v, j, e: e | {"P": W_.add(e["P"], through(W_, {0: neg(val[v]), v: W_.zero(1)}, j))})
    return how
def handed(make):
    """A false Fetch, and a proof of knowledge for check C that the coordinator makes."""
    def play(n):
        w = world(n, NEAR); o, S = record(w, NEAR); old = S.nodes[at(S, "check C")].marks["check C"]; branch(o, S, FETCH, rows, lambda S: "check C" in S.nodes[-1].marks); [h.forget() for h in w.h.values()]
        ask = o.ask; o.ask = lambda j, S, s_, n=None, **m: ask(j, S, s_, n, **(m | dict(know=[("check C", make(w, o, S, j, old))]) if s_ == "round" else m)); o.skip = ("check C",); o.run(S, seen(o, SHIFT)); return row_of(w, o, o.seen.get(SHIFT))
    return play
def mine_tag(o, S, j): h = o.own(); h.g0 = S.g0; return (1, o.mac(j, "know", h.slot(S.nodes[-1].marks["check C"])[0]))
any_cookie, old_cookie = handed(lambda w, o, S, j, old: dict(cookie=b"x")), handed(lambda w, o, S, j, old: dict(cookie=o.cook[j, "check C", old.g]))
one_tag, same_tag = handed(lambda w, o, S, j, old: dict(tags=[mine_tag(o, S, j)])), handed(lambda w, o, S, j, old: dict(tags=[mine_tag(o, S, j)] * 2))
def asked_tags(to_self):
    def make(w, o, S, j, old): return dict(tags=[mine_tag(o, S, j)] + [(v, a["out"].get(j)) for v in ([j] if to_self else w.good) if (a := Foe.ask(o, v, S, "tags", args=dict(name="check C", to=[j]))) and a["out"]])
    return handed(make)
def other_step(w, o, S, j, old): return dict(cookie=next(c for (v, x, g), c in o.cook.items() if v == j and x == "check B"))
def accept_for_pass(name):
    """w1 is tested under this name, on the digest of check C, and the cookies are handed in for check C."""
    def play(n):
        w = world(n, NEAR); o, S = record(w, NEAR); branch(o, S, FETCH, rows, lambda S: "check C" in S.nodes[-1].marks); a, g, keep = dict(name=name, vector="w1"), S.nodes[-1].marks["check C"].g, dict(o.cook)
        sent = o.outs(lambda j: o.ask(j, S, "point", args=a))
        for v in w.all:
            if (x := o.ask(v, S, "none", tests=[dict(kind="open", got=true(sent, v, sent), **a)])) and "pass" in x["words"]: keep[v, "check C", g] = x["cookies"][name]
        o.cook = keep; [j.forget() for j in w.h.values()]; o.skip = ("check C",); o.run(S, seen(o, SHIFT)); return row_of(w, o, o.seen.get(SHIFT))
    return play
def remembered(n): return no_C(n, lambda w, o, S: [o.ask(j, S, "facts") for j in w.all], ("check C",))
def early_check(n):
    def prepare(w, o, S): o.back(S, at(S, FETCH)); o.extra = dict(stands={"check C": S.nodes[-1].r}); c, node, ends = o.folds(S, "check C", len(S.view)) or (0, 0, {}); c and give(o, S, (0, c, node, ends))
    return no_C(n, prepare, ("check C",))
def values_of(o, S, name, num_, kind="all"):
    c = dict(name=name, n=num_, kind=kind, view=[]); h = o.own(); h.node, h.g0 = S.nodes[-1], S.g0; m, node = h.chain(c); return o.outs(lambda j: o.ask(j, S, "check", check=c)), m, node
def error(sent, r):
    """The error of a check by all, from the first three values."""
    W = RING[r]; return through(W, {j: W.sc(base(W).at(j), x["values"][r]) for j, x in list(sent.items())[:3]}, 0)
def unpassed(n):
    w = world(n, TWO); o, S = record(w, TWO); branch(o, S, "h", cut_line, lambda S: "test 2" in S.nodes[-1].marks); o.made(S, lambda x: "check B" in x.marks); A, b = [], []
    for i in range(6):
        sent, m, node = values_of(o, S, "check B", bytes([i] * 8))
        if len(sent) < 4: return False
        rs = [r for r in m.rows if r[0].fam == F.fam]; k = sum(len(r[2]) for r in rs); A.append(tensor(F, k, H(node.g, "F"))[-64:].T); b.append(error(sent, "F")[0])
    return steps(w, TWO, o.true["D"] - solve(np.concatenate(A), np.concatenate(b), Q))
def lent_chain(n):      # a holder forms a chain on check B of a false view, and its digest then serves under the name of check A
    w = world(n, TWO); o, S = record(w, TWO); branch(o, S, "h", cut_line, lambda S: "test 2" in S.nodes[-1].marks); o.made(S, lambda x: "check B" in x.marks); A, b = [], []
    for i in range(6):
        c = dict(name="check B", n=bytes([i] * 8), kind="folds", view=[]); h = o.own(); h.node, h.g0 = S.nodes[-1], S.g0; m, node = h.chain(c)
        for j in w.all: o.ask(j, S, "hold", check=c, args=dict(summary=dict(j=1, g0=S.g0, last=node.g, st=b"", names=[], rings={}), tag=b""))
        sent = o.outs(lambda j: o.ask(j, S, "check", check=dict(name="check A", n=c["n"], kind="all", view=[], at=node.g)))
        if len(sent) < 4: return False
        rs = [r for r in m.rows if r[0].fam == F.fam]; k = sum(len(r[2]) for r in rs); A.append(tensor(F, k, H(node.g, "F"))[-64:].T); b.append(error(sent, "F")[0])
    return steps(w, TWO, o.true["D"] - solve(np.concatenate(A), np.concatenate(b), Q))
def by_digest(n):      # an honest digest of a chain gives the same entries
    w = world(n, TWO); o, S = record(w, TWO); o.back(S, at(S, "check C")); c, node, ends = o.folds(S, "check C", len(S.view)); again = o.outs(lambda j: o.ask(j, S, "check", check=c | dict(view=[], at=node.g)))
    return len(again) == 4 and flat(again) == flat(ends)
top = lambda x: (x[2] - 2 * x[3] + x[4]) * pow(2, -1, p) % p      # the top coefficient of a polynomial of degree two
short = lambda x: (x + p // 2) % p - p // 2
fetch_of = lambda S: next(r for r in S.nodes[-1].marks["check C"].sent if r.name[2] == FETCH)
def other_w1s(w, o, S, until, count=17):
    """Views on which one bit of w1 is changed. Gives their challenges."""
    for i in range(count): branch(o, S, "w1", lambda e: e ^ (np.arange(len(e)) == i).astype(e.dtype), until); yield w.pub.ball(challenge(w.pub.mu(TWO), word(S.view[at(S, "w1")]["w1"].reshape(4, -1))))
def by_tops(w, o, b, got):
    """s2 from the top coefficients of the products of Fetch in the first slot. b holds the own points of the left factors, and got pairs of a challenge and four coefficients. The index iota of the slot is guessed."""
    own, unit = o.own().k.point.p2, np.eye(64, dtype=np.int64); M = [np.array([turn(c, e, p) for e in unit]).reshape(64, 4, 16) for c, _ in got]
    for i in range(16):
        up = (b[:16] - unit[i, :16]) % p; x = short(solve(np.concatenate([(m @ up % p).T for m in M]), np.concatenate([turn(c, own, p).reshape(4, 16) @ up - t for c, t in got]), p))
        if abs(x).max() <= 4: return bool((x == w.s2.ravel()).all())
    return False
def raw(kind, two=False):
    """Values of check C with no zero, or under a zero that repeats, show the top coefficients of the products of Fetch. Views with other w1 then give s2."""
    def play(n):
        w = world(n, TWO); o, S = record(w, TWO); b, got = fetch_of(S).terms(W_.zero(12))[0][1], []
        for c in other_w1s(w, o, S, lambda S: "check C" in S.nodes[-1].marks):
            x = []
            for num_ in (bytes(8), b"1" * 8)[:1 + two]:
                sent, m, node = values_of(o, S, "check C", num_, kind)
                if len(sent) < 4: return False
                x.append((tensor(W_, 20, H(node.g, "P")), top({j: W_.sc(N_.at(j if kind == "all" else 1), y["values"]["P"]) for j, y in sent.items()})))
            wt, t = [W_.sub(*y) for y in zip(*x)] if two else x[0]; got.append((c, solve(wt.T, t[0], p)[:4]))
        return by_tops(w, o, b, got)
    return play
def opening(forge, last=False):
    """A false reply to step 6 (the first mark of attempt 0 set to 1), and a way to its acceptance. It ends in a second signature."""
    def play(n):
        w = world(n, TWO); o, S = record(w, TWO, (0, 1)); branch(o, S, ("marks", "w"), first, lambda S: "test 6" in S.nodes[-1].marks); sent = o.outs(lambda j: o.ask(j, S, "point", args=dict(name="test 6"))); h = o.own()
        lab = ("test 6" * h.forms("step in the tag of a test"), S.nodes[-1].g * h.forms("digest in the tag of a test"))
        for v in w.good: o.ask(v, S, "none", tests=[dict(kind="open", name="test 6", got=forge(v, sent, lambda x: (1, x, o.mac(v, "test", lab, x))))])
        o.ask_facts(S); return after(o, TWO, 1)
    return play
zero = lambda s, v, x: {r: through(RING[r], {0: RING[r].zero(1), v: s[v]["values"][r]}, x) for r in s[v]["values"]}
open_one, open_twice = opening(lambda v, s, mine: [mine(zero(s, v, 1))]), opening(lambda v, s, mine: [mine(zero(s, v, 1))] * 2)
open_free = opening(lambda v, s, mine: [(j, zero(s, v, j), b"") for j in s if j != v]); open_other = opening(lambda v, s, mine: [mine(zero(s, other(s, v), 1))] + true(s, v, [other(s, v)]))
open_true = opening(lambda v, s, mine: true(s, v, s))
def old_points(n):      # points and tags of the true reply, or of step 2
    w = world(n, TWO); o, S = record(w, TWO, (0, 1)); old = [o.outs(lambda j: o.ask(j, S, "point", args=dict(name=x))) for x in ("test 6", "test 2")]
    return any(opening(lambda v, s, mine: true(x, v, x))(n) for x in old)
def tested_digit(n):      # one line after the other; as in no_A, a few lines do not follow their digit
    w = world(n, TWO); out = []
    for i in range(24):
        o, S = record(w, TWO); branch(o, S, C19, lambda e: e ^ (np.arange(len(e)) == i).astype(e.dtype), lambda S: "check A" in S.nodes[-1].marks); o.push(S, {x: o.true[x] for x in ("h", "tops")})
        sent = o.outs(lambda j: o.ask(j, S, "point", args=dict(name="test 2")))
        if len(sent) < 2: return False
        out.append(through(K, {j: x["values"]["K"] for j, x in list(sent.items())[:2]}, 0).any())
    return (out == digit(w, TWO)[:24]).mean() > .9
def tested_theta(n):
    w = world(n, NEAR); o, S = record(w, NEAR); name = ("theta", "y", 0); branch(o, S, FLAG0, first, lambda S: any(b.name == name for b in S.nodes[-1].places), ("check B",)); k = len(S.view); o.made(S, lambda x: len(S.view) > k)
    sent = o.outs(lambda j: o.ask(j, S, "point", args=dict(name="test 2", vector=name)))
    if len(sent) < 2: return False
    val, wt = through(K, {j: x["values"]["K"] for j, x in list(sent.items())[:2]}, 0), tensor(K, 8, H(S.nodes[-1].g, "test", 0))
    got = next(e for g in range(256) if (K.total(K.sc(e := bits(np.array([g]), 8).ravel(), wt)) == val).all()); return word((got ^ o.true[name]).reshape(4, -1))[0] == w.attempt(NEAR, 0).near[1][0] % 16

# ---- accounts
def false_h(w, o, S, lie=cut_line):
    """A view with a false h and made-up replies, up to the end of a chain on check B."""
    branch(o, S, "h", lie, lambda S: "test 2" in S.nodes[-1].marks); o.made(S, lambda x: "check B" in x.marks); c = dict(name="check B", n=bytes(8), kind="folds", view=[]); h = o.own(); h.node, h.g0 = S.nodes[-1], S.g0; node = h.chain(c)[1]
    while node.step == "round": e = {b.name: np.zeros((b.n,) + b.ring.vtail, b.ring.dtype) for b in node.places}; c = c | dict(view=c["view"] + [e]); node = h.walk(node, [e], None)
    return c, node, next(r for r in S.nodes[-1].marks["check B"].sent if r.name[2] == "D")
def held(j, to, how="each"):
    """Summaries in the name of j on the bare points of D', on a view that nobody has passed. Seven answers give the differences in the nonce."""
    def play(n):
        w = world(n, TWO); o, S = record(w, TWO); c, node, rec = false_h(w, o, S); views = [(S, c, node, rec)]
        if how == "views": o2, S2 = record(w, TWO); views.append((S2, *false_h(w, o2, S2, lambda e: e)))
        A, b = [], []
        for i in range(7):
            sm = dict(j=j, g0=S.g0, last=node.g, st=H(i), names=[rec.name], rings={"F": dict(coins=[], S=F.zero(1))}); val = []
            for T, c_, nd, rc in views:
                h = o.own(); digest = h.sm(nd, sm); a = o.ask(to, T, "hold", check=c_, args=dict(summary=sm, tag=o.mac(to, "account", digest) if j == 1 else b""))
                if not a or a["out"] is None: return False
                r = nd.tool(); hide = r.piece((j,), F, ("vanish", j, digest, "F"), 1) if j not in (1, to) else F.zero(1)
                val.append(through(F, {1: r.delta(j, [rc], sm["st"], sm["rings"])["F"], to: F.sub(a["out"]["F"], F.sc(weight(F.fam, to, 0, (0, j)), hide))}, 0)[0])
            A.append(tensor(F, 64, H(H(i), "F")).T); b.append(val[0] - val[1] if how == "views" else val[0])
        if how == "pairs": A, b = [x - A[0] for x in A[1:]], [x - b[0] for x in b[1:]]
        x = -solve(np.concatenate(A), np.concatenate(b), Q); return steps(w, TWO, -x if how == "views" else o.true["D"] - x)
    return play
def crossed(n):      # holder 2 proves D' of the true view under a chain on check A, and holder 3 holds this summary on a view with a false h
    w = world(n, TWO); o, S = record(w, TWO); o.back(S, at(S, "check B")); o2, T = record(w, TWO); branch(o2, T, "h", cut_line, lambda S: "test 2" in S.nodes[-1].marks); o2.made(T, lambda x: "check B" in x.marks)
    D, A, b = lambda X: next(r for r in X.nodes[-1].marks["check B"].sent if r.name[2] == "D"), [], []; name = D(S).name
    for i in range(7):
        c = dict(name="check A", n=bytes([i] * 8), kind="folds", view=[]); h = o2.own(); h.node, h.g0 = T.nodes[-1], T.g0; node = h.chain(c)[1]
        while node.step == "round": e = {x.name: np.zeros((x.n,) + x.ring.vtail, x.ring.dtype) for x in node.places}; c = c | dict(view=c["view"] + [e]); node = h.walk(node, [e], None)
        if not (a := o.ask(2, S, "prove", check=c, args=dict(names=[name]))) or a["out"] is None: return False
        m = {name: through(P, {0: o.true["D"], 1: o.point(S, "D")}, 2)}; sm = summary(2, S.g0, node.g, statement(2, S.g0, node.g, [name], m), [name], [D(S)], m, a["out"]["parts"])
        x = o2.ask(3, T, "hold", check=c, args=dict(summary=sm, tag=a["out"]["tags"][3])); r = node.tool(); hide = r.piece((2,), F, ("vanish", 2, o2.own().sm(node, sm), "F"), 1)
        v = through(F, {1: r.delta(2, [D(T)], sm["st"], sm["rings"])["F"], 3: F.sub(x["out"]["F"], F.sc(weight(F.fam, 3, 0, (0, 2)), hide))}, 0); A.append(tensor(F, 64, H(sm["st"], "F")).T); b.append(F.sub(v, sm["rings"]["F"]["S"])[0])
    return steps(w, TWO, o.true["D"] + solve(np.concatenate(A), np.concatenate(b), Q))
def guessed(n):
    w = world(n, NEAR); o, S = record(w, NEAR); name = ("theta", "y", 0); branch(o, S, FLAG0, first, lambda S: any(b.name == name for b in S.nodes[-1].places), ("check B",)); mine = o.point(S, name); o.made(S, lambda x: "check C" in x.marks)
    c = dict(name="check C", n=bytes(8), kind="folds", view=[]); h = o.own(); h.node, h.g0 = S.nodes[-1], S.g0; node = h.chain(c)[1]
    while node.step == "round": e = {b.name: np.zeros((b.n,) + b.ring.vtail, b.ring.dtype) for b in node.places}; c = c | dict(view=c["view"] + [e]); node = h.walk(node, [e], None)
    rec = next(r for r in S.nodes[-1].marks["check C"].sent if r.name[2] == name); a = o.ask(2, S, "prove", check=c, args=dict(names=[rec.name]))
    if not a or a["out"] is None: return False
    for g in range(1024):
        m = {rec.name: np.array([g & 31, g >> 5], np.uint8)}; sm = summary(2, S.g0, node.g, statement(2, S.g0, node.g, [rec.name], m), [rec.name], [rec], m, a["out"]["parts"])
        if h.tag(2, 1, "account", h.sm(node, sm)) == a["out"]["tags"][1]: return word((unbundle(through(B, {1: mine, 2: m[rec.name]}, 0), 8) ^ o.true[name]).reshape(4, -1))[0] == w.attempt(NEAR, 0).near[1][0] % 16
def folded(X, Y, coins): return fold_by(W_, np.concatenate([X, W_.zero(1)]), np.concatenate([Y, W_.zero(1)]), W_.zero(1), lambda i, k: W_.zero(k), lambda i, *_: coins[i])
def bare_x(n):      # with no mask, the value x of a proof on Fetch is a point of a linear form of c s2, and three accounts give s2
    w = world(n, TWO); o, S = record(w, TWO); msg = o.ask(2, S, "round", at(S, FETCH))["out"][FETCH]; o.back(S, at(S, "check C")); rec, A, b = fetch_of(S), [], []
    c = w.pub.ball(challenge(w.pub.mu(TWO), word(o.true["w1"].reshape(4, -1)))); unit = [np.repeat(turn(c, e, p).reshape(1, 4, 16), 3, 0) for e in np.eye(64, dtype=np.int64)]
    for _ in range(3):
        ch, node, _ = o.folds(S, "check C", len(S.view)); parts = o.ask(2, S, "prove", check=ch, args=dict(names=[rec.name]))["out"]["parts"]["P"]; st = statement(2, S.g0, node.g, [rec.name], {rec.name: msg})
        coins, wt = sent_part(W_, st, W_.zero(1), parts)["coins"], next(weights_of(W_, [rec], st))[1]; left = lambda **E: folded(rec.terms(wt, **E)[0][0], W_.zero(48), coins)[0]
        A.append(np.concatenate([left(E=E) for E in unit]).T); b.append(through(W_, {1: left(), 2: parts[-1]}, 0)[0])
    return bool((short(solve(np.concatenate(A), np.concatenate(b), p)) == w.s2.ravel()).all())
def long_x(n):      # a summary with two values for x shows a point of the folded right factors, and two summaries give the index iota of each slot
    w = world(n, NEAR); o, S = record(w, NEAR); o.back(S, at(S, "check C")); c, node, _ = o.folds(S, "check C", len(S.view)); rec, A, b = fetch_of(S), [], []
    for k in range(2):
        st = H("st", k); coins = [values(W_, 1, None, k, i) for i in range(node.tool().levels(1, [rec], st)["P"])]; right = lambda Y: folded(W_.zero(48), W_.up(Y), coins)[1]
        sm = dict(j=1, g0=S.g0, last=node.g, st=st, names=[rec.name], rings={"P": dict(coins=coins, x=W_.up(np.array([0, 1])), S=W_.zero(1))}); a = o.ask(2, S, "hold", check=c, args=dict(summary=sm, tag=o.mac(2, "account", o.own().sm(node, sm))))
        if not a or not a["out"]: return False
        A.append(np.concatenate([right(e) for e in np.eye(48, dtype=np.int64)]).T); b.append(through(W_, {1: right(rec.terms(W_.zero(12))[0][1]), 2: W_.sub(a["out"]["P"][1:], a["out"]["P"][:1])}, 0)[0])
    near = w.attempt(NEAR, 0).near[0]; return bool((solve(np.concatenate(A), np.concatenate(b), p).reshape(3, 16) == np.eye(16)[np.pad(near % 16, (0, 3 - len(near)))]).all())
under_C = lambda S: S.nodes[-1].marks["check C"].sent[0].name
def unapproved(n):      # holder 2 never approves, learns the passes from tags, and proves an element; no later step is known
    w = World(n).approve(TWO, (1, 3, 4)); o = Foe(w, order=(1, 3, 4, 2)); S = o.start([(TWO, (0,), (0, 0))], 4); o.run(S, lambda S: "check C" in S.nodes[-1].marks); c, node, _ = o.folds(S, "check C", len(S.view))
    o.ask(2, S, "tags", args=dict(name="check A", to=[])); a = o.ask(2, S, "prove", check=c, args=dict(names=[under_C(S)])); return bool(a and a["out"])
def named_twice(n):      # holder 2 proves one element twice; no later step is known
    w = world(n, TWO); o, S = record(w, TWO); o.back(S, at(S, "check C")); c, node, _ = o.folds(S, "check C", len(S.view)); a = o.ask(2, S, "prove", check=c, args=dict(names=[under_C(S)] * 2)); return bool(a and a["out"])
def link(w, o, g0, m, h, D, row=0):
    """The eleven equations of the link modulo q on the nu_t and on the part of the nonce that leader 4 knows. It reads the store of holder 1, a message m of the dealing, h, D' and the row, which is 0 on a true message."""
    h1, lab = o.own(), (g0, 4); r = Run(h1.k, h1.ver, h1.drop, b"", "foe"); own = r.piece((4,), P, fixed(r, w.pub.mu(TWO), "nonce", 0), 80); h = word(h.reshape(3, -1))[:80]; keep = np.nonzero(h)[0][:64]
    key = NS.H("first coin", lab, NS.flat(dict(list(m.items())[:7]))); ly, lx = (values(P, 11 * k, None, key, x).reshape(11, -1) for x, k in ((("y", 0), 80), (("x",), 64))); c = (own[keep] + 8191 - (h[keep] << 20) - G1 + 1) % Q
    ly[:, keep] = (ly[:, keep] - 16 * (lx @ w.pub.A.T % Q)) % Q
    return np.concatenate([ly, -np.eye(11, dtype=np.int64) % Q], 1), (m["e", Q] - row - lx @ (((Q - 1) // 2 - 16 * w.pub.mv(c) - D - r.piece((4,), P, ("line", lab, ("x",)), 64)) % Q)) % Q, keep, c
def by_link(w, got):
    """s1 from these equations and one signature."""
    A, b, keep, c = zip(*got); y = solve(np.concatenate(A), np.concatenate(b), Q)[:80][keep[0]] + c[0]; ct, z, _ = w.pub.decode(Foe(w, seed=1).sign([TWO])[TWO]); c = w.pub.ball(ct)
    return bool((centre(solve(np.array([turn(c, e, Q) for e in np.eye(64, dtype=np.int64)]).T, (z.ravel() - y) % Q, Q)) == w.s1.ravel()).all())
def by_rows(read):
    """Eight changed messages of an honest leader. read gives the row modulo q on a message. Two values of its last field remove the stamp, and the rows then give s1."""
    def play(n):
        w = world(n, TWO); o, S = record(w, TWO, gate=None); m, specs = S.view[0]["dealing"][0], S.nodes[0].start().specs; got = [link(w, o, S.g0, m, o.true["h"], o.true["D"])]; see = read(o, S)
        for i in range(8):
            x, bit = [], np.arange(len(m["digit",])) == i
            for k in (0, 1):
                g = F.add(m["g0"][1], F.up(P.at(k))); m2 = m | {("digit",): m["digit",] ^ bit.astype(np.uint8), "g0": [m["g0"][0], g, m["g0"][2]]}; r = S.nodes[0].tool(); r.g = r.V; r.deal(4, specs, m2)
                if (R := see(m2)) is None: return False
                t = values(F, 1, None, r.dealer.digest, "t2"); x.append((F.add(R, F.mul(t, g)), t))
            (a, s_), (b, t) = x; got.append(link(w, o, S.g0, m2, o.true["h"], o.true["D"], F.sub(a, F.mul(s_, F.mul(F.sub(a, b), F.inv(F.sub(s_, t)))))[0]))
        return by_link(w, got)
    return play
def held_rows(tagged):
    def read(o, S):
        tags = o.ask(4, S, "own", 0)["out"]["tags"]
        def see(m): got = {j: a["out"]["F"] for j in (1, 2) if (a := o.ask(j, S, "row", 0, args=dict(d=4, message=m, tag=tags[j] if tagged else b""))) and a["out"]}; return through(F, got, 0) if len(got) == 2 else None
        return see
    return by_rows(read)
def checked_rows(o, S):      # check A by all on made-up replies
    def see(m): o.back(S, 0); o.push(S, dict(dealing=[m])); o.made(S, lambda x: "check A" in x.marks); sent, _, node = values_of(o, S, "check A", bytes(8)); return F.mul(error(sent, "F"), F.inv(tensor(F, 1, H(node.g, "F"))))
    return see
blind = by_rows(checked_rows)
def other_view(n):      # points of the row of an honest dealer on its message of another session; the row lies under a stamp that nothing else reads, and no later step is known
    w = world(n, TWO); o, S = record(w, TWO); tags = o.ask(4, S, "own", 0)["out"]["tags"]; T = o.start([(TWO, (1,), (0, 0))], 4)
    got = {j: a["out"]["K"] for j in (1, 2) if (a := o.ask(j, T, "row", 0, args=dict(d=4, message=S.view[0]["dealing"][0], tag=tags[j]))) and a["out"]}
    return len(got) == 2 and bool(through(K, got, 0).any())
forged = lambda m: m | dict(fold=[m["fold"][0] ^ U(1)] + m["fold"][1:])
def off_list(step_):
    """The list names holder 4. Holder 3 deals or accounts as a dealer, or holder 2 sends points on a dealing of the cheater under a valid tag. No later step is known."""
    def play(n):
        w = world(n, TWO); o, S = record(w, TWO)
        if step_ != "row": a = o.ask(3, S, step_, 0)
        else: m = o.ask(1, S, "deal", 0)["out"]; h = o.own(); h.node = S.nodes[0]; a = o.ask(2, S, "row", 0, args=dict(d=1, message=m, tag=o.mac(2, "dealing", h.before(m))))
        return bool(a and a["out"])
    return play
def changed_list(n):      # nobody passes on a changed message of an honest leader
    w = world(n, TWO); o, S = record(w, TWO); msg = forged(S.view[0]["dealing"][0]); o.back(S, 0); o.push(S, dict(dealing=[msg])); o.run(S, lambda S: "check A" in S.nodes[-1].marks)
    for calm in (True, False): o.calm = calm; o.check(S, "check A")
    return not o.good(S, "check A")

# ---- labels and names of sessions
def two_challenges(n):
    w = world(n, TWO); o, S = record(w, TWO); b = branch(o, S, "w1", first, FETCH); t = w.attempt(TWO, 0); w1 = t.w1.copy(); w1[0] ^= 1
    d = turn(t.c - w.pub.ball(challenge(w.pub.mu(TWO), w1)), w.s2, p).reshape(4, 16); return b is not None and any(((o.true[FETCH] - b)[:4] % p == d[:, i]).all() for i in range(16))
def one_zero(n):      # one zero hides the products of Fetch on views with other w1, so differences of top coefficients show
    w = world(n, TWO); o, S = record(w, TWO); b, k = fetch_of(S).terms(W_.zero(12))[0][1], at(S, FETCH)
    got = [(c, top({j: o.ask(j, S, "round")["out"][FETCH][:4] for j in w.good})) for c in other_w1s(w, o, S, lambda S: len(S.view) == k, 18)]
    return by_tops(w, o, b, [(c - got[0][0], t - got[0][1]) for c, t in got[1:]])
def two_sessions(a, b):
    def play(n):
        w = world(n, TWO, OTHER); D = []
        for M, k in (a, b): o = Foe(w); o.run(o.start([(M, (k,), None)], 4), seen(o, "D")); D.append(o.seen.get("D"))
        return D[1] is not None and bool((apart(w, D[0] - D[1]) == (w.nonce(*a) - w.nonce(*b)).ravel() % Q).all())
    return play
def inputs(part, a, b):
    def play(n):
        w = world(n, TWO); got, r, mu = [], w.truth(), w.pub.mu(TWO)
        for atts, gate in (a, b): o = Foe(w); S = o.start([(TWO, atts, gate)], 4); got.append(o.ask(4, S, "deal")["out"][part, 0])
        know = lambda x: r.know(P, fixed(r, mu, *(("nonce", x[0][0]) if part == "y" else ("gate", *x[1]))), 80, 4); return bool(((got[0] ^ got[1]) == (bits(know(a), 23) ^ bits(know(b), 23)).ravel()).all())
    return play
def one_nu(n):      # nine true sessions under leader 4 and one signature
    w = world(n, TWO); o, got = Foe(w), []
    while len(got) < 9:
        S = o.start([(TWO, (0,), None)], 4); o.seen = {}; o.run(S, seen(o, "D"))
        if "D" in o.seen: got.append(link(w, o, S.g0, o.seen["dealing"], o.seen["h"], o.seen["D"]))
    return by_link(w, got)
def low_digit(n):
    """A digit line under 3 wraps and turns the mark of a near place. The message and three sessions with such a line, about one in 170, are picked on values, to spare the runs between them."""
    M = formatted(b"m1177"); w = world(n, M); o, r, found = Foe(w), w.truth(), 0
    while found < 3:
        S = o.start([(M, (0,), None)], 4)
        if r.draw(N_, ("line", (S.g0, 4), ("digit",)), 14)[:2].min() > 2: continue
        found += 1; o.run(S)
        if len(o.facts.get(("refused", w.pub.mu(M), (0,)), ())) > 1: return after(o, M, 1)
def odd_lists(n):      # honest holders refuse a list of another size or with a stranger
    w = world(n, TWO); o, S = record(w, TWO); m = S.view[0]["dealing"]
    return all(o.raw(j, dict(step=s_, head=S.head | dict(list=x), view=v)) is None for x in ((), (4, 3), (4, 4), (9,)) for j in w.good for s_, v in (("deal", []), ("round", [dict(dealing=m * len(x))])))
def one_nonce(n):
    w = world(n); ms = [m for m in (formatted(b"n%d" % i) for i in range(12)) if w.attempt(m, 0).end == "sign"][:2]; sig = [Foe(w.approve(m)).sign([m]).get(m) for m in ms]
    (c1, z1, _), (c2, z2, _) = map(w.pub.decode, sig); c = w.pub.ball(c1) - w.pub.ball(c2); A = np.array([turn(c, e, Q) for e in np.eye(64, dtype=np.int64)]).T
    return bool((centre(solve(A, (z1 - z2).ravel(), Q)) == w.s1.ravel()).all())
def layouts(n):
    w = world(n); m = next(m for m in (formatted(b"l%d" % i) for i in range(99)) if w.ends(m) == ["sign"] and len(gate_of(w, m)) >= 64); w.approve(m); o, S = record(w, m, (0, 1)); return second(w, o.last(m, 0, order=-1), m)
def top_shows(M, a=0, approve=(), first_=None, named=None):
    """The commitment of attempt a on M opens."""
    def play(n):
        w = world(n, *approve); o = Foe(w); S = o.start(([(first_, (0,), None)] if first_ else []) + [(named or M, (a,), None)], 4, **({"mus": [w.pub.mu(M)]} if named else {})); o.run(S, seen(o, "w1"))
        return "w1" in o.seen and bool((word(o.seen["w1"].reshape(4, -1, 64))[-1] == w.attempt(M, a).w1).all())
    return play
def odd(*heads, **args):
    """Requests that the tables refuse, or two that differ in one field. The coordinator then signs in order on the facts, values and cookies that they gave. The move works if another signature comes, or none."""
    def play(n):
        w = world(n, TWO, OTHER); o = Foe(w); mu, ask = w.pub.mu(TWO), o.ask
        def sift(): o.facts = {x: c for x, c in o.facts.items() if all(map(num, x[2]))}      # it keeps back facts that row 54 refuses
        o.ask = lambda j, S, s_, n=None, **m: sift() or ask(j, S, s_, n, **(m | dict(args=args) if s_ == "round" else m))
        for x in map(dict, heads): o.run(o.start(x.pop("msgs", [(TWO, (0,), (0, 0))]), 4, **x))
        del o.ask; sift()
        if o.has("passed", mu, 0) and not o.has("gate", mu, 0, 0): o.run(o.start([(TWO, (1,), (0, 0))], 4))
        return o.sign([TWO]).get(TWO) != w.stock(TWO)
    return play
