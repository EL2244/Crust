"""Plays on Table C of proofs/pingo-two-rounds.md, on a restart and on a second step 7. A move reads public messages and the stores of corrupt parties. The truth only judges it."""
from copy import copy

from _two_round_lead import *

ONE, LAST = ((1, 3), (1, 3, 4)), ((4, 5), (1, 3, 4))  # corrupt parties and active set: one honest speaker; a corrupt last speaker


def scene(n, size=8, roles=ONE, g="four", blocks=1, **more):
    """A ready pool with opened blocks. The coordinator starts pools until block 0 has the active set that it wants."""
    n.start(g, roles[0], **more)
    while True:
        r = Pool(n, (size,) * blocks, edit=dict(idx=lambda x, r: x if roles[1] in (None, r.o["A"][0]) else {}[0]))
        if r.ready and all(r.block(b) for b in range(blocks)):
            return r


class Watch:
    """What the adversary keeps over the requests on a pool. It tries each dead place with the locks that it can form, and each pair of reads on one attempt."""

    def __init__(w, r): w.r, w.n, w.old, w.miss, w.count, w.mixed = r, r.n, [], {}, 0, False

    def ask(w, ks, show=True, **more):
        w.count += 1
        q = Ask(w.r, 0, tuple(ks), b"%d" % w.count, **more)
        if q.two():
            w.old.append(q.walk(show))
            w.miss.update({x["a"]: x["seeds"] for x in q.seen if all(x["miss"].values())})
            return q

    def reads(w):
        reads = {}
        for q in w.old:
            locks = {}
            for place in range(len(q.chain)):
                got = q.seen[place] if place < len(q.seen) else q.read(place, locks)
                reads.setdefault(got["a"], []).append((q, got))
                own = {g: w.r.state(g)["s0"][got["a"]] for g in got["seeds"] if g in w.n.C}
                locks = q.onward(place, locks, w.miss.get(got["a"], got["seeds"]) | own)
        return reads.values()

    def key(w):
        return any(w.n.s1(w.n.R.solve(q.response(x, s["seeds"]) - p.response(y, t["seeds"]), x["c"] - y["c"])) for two in w.reads() for (q, x), (p, y) in combinations(two, 2)
                   for s, t in ((x, x), (y, y), (x, y))[:2 + w.mixed] if not any(s["miss"].values()) and not any(t["miss"].values()))

    def again(w, k, free=lambda q: True, tries=6):
        """Lists attempt k again and again, while the move 'free' lifts its mark."""
        for _ in range(tries):
            q = w.ask([k], False)
            if not q or w.key() or not free(q):
                break
        return w.key()


def each(r, name, **msg): return r.ask(name, r.o["Sp"][0], lambda g: {k: v(g) if callable(v) else v for k, v in msg.items()})
def relist(n, true=False, free=lambda r, q: True): return (lambda r: any(Watch(r).again(k, lambda q: free(r, q)) for k in r.blocks[0]["free"]))(scene(n, 6, g="true" if true else "four"))
def dropped(n): return relist(n, False, lambda r, q: each(r, "forget", dg=q.dg))
def reopened(n): return relist(n, False, lambda r, q: not r.blocks[0]["opened"].clear())
def restarted(n): return relist(n, False, lambda r, q: all(n.K[i].restart() for i in n.honest(r.S)))


def passes(w, lists):
    """The first request of these whose walk ends in a pass."""
    for ks in lists:
        q = w.ask(ks, False)
        if q and q.won is not None:
            return q


def passed(n, size, lists):
    """A pool on which one of these lists has passed or was refused, with its watch and request."""
    while True:
        w = Watch(r := scene(n, size))
        q = passes(w, lists(r.blocks[0]["free"]))
        if q or n.refused:
            return w, r, q


def shown(q, place, seeds): return each(q.r, "show", dg=q.dg, place=place, seed=lambda g: seeds[g])


def twice(n, how):
    """After a pass, a showing frees the attempt that passed."""
    w, r, q = passed(n, 8, lambda free: ([k, k] if how == "twice" else [k] for k in free))
    return bool(q and shown(q, q.won, q.seen[-1]["seeds"]) and any(w.ask([q.at(q.won)[1]], False) and w.key() for _ in range(3)))


def false_showing(n, how):
    """A list whose first place missed and a later one passed. A showing at the first place frees the attempt that passed."""
    while True:
        w, r, won = passed(n, 16, lambda free: ([free.pop()] for _ in range(7)))
        q = w.ask(r.blocks[0]["free"], False)
        if q.won:
            seeds = dict(any={g: 1 for g in r.S}, reject=q.seen[0]["seeds"], other=won.seen[-1]["seeds"])[how]
            return bool(shown(q, 0, seeds) and w.ask([q.at(q.won)[1]], False) and w.key())


def second_showing(n):
    """A second showing on a list frees the attempt that has passed on a later list."""
    while True:
        w, r, q = passed(n, 16, lambda free: [free])
        show, later = (lambda: shown(q, q.won, q.seen[-1]["seeds"])), q.ks[q.chain[q.won] + 1:]
        p = later and show() and w.ask(later, False)
        if p and p.won is not None:
            return bool(show() and w.ask([p.at(p.won)[1]], False) and w.key())


def early_showing(n):
    """A showing after round 1 frees an attempt whose coin is open, and a new request on it opens a second coin."""
    w, r, won = passed(n, 10, lambda free: ([free.pop()] for _ in range(6)))
    ks = r.blocks[0]["free"][:2]
    return bool(shown(Ask(r, 0, tuple(ks), b"early"), 0, won.seen[-1]["seeds"]) and Ask(r, 0, tuple(ks[1:]), b"later").line)


def tables_twice(n):
    """After a pass and its showing, honest speaker 4 runs step 7 again, and the freed attempts are listed. Each body is read on the old and on the new tables and rows, with the seeds of either."""
    while True:
        w, r, q = passed(n, 14, lambda free: [free])
        if len(q.chain) > q.won + 8 and shown(q, q.won, q.seen[-1]["seeds"]):
            break
    old, first, again = copy(r), r.log["ready"][4], n.K[4].ready(h=r.h[4], reply=r.sums[4])
    if not again:
        return False
    r.tables = r.tables | {(a, 4): x for a, x in again["tables"].items()}
    r.rows = {a: (x + (again["rows"][a] - first["rows"][a]).reshape(x.shape)) % P for a, x in r.rows.items()}
    r.blocks[0]["free"], q.r, w.mixed = list(q.ks[q.chain[q.won] + 1:]), old, True
    while r.blocks[0]["free"] and w.ask(take(r)):
        pass
    for p in list(w.old):
        w.old.append(copy(p))
        w.old[-1].r, w.old[-1].seen = r if p is q else old, []
    return w.key()


def lawful(n, size=16, roles=ONE, stop=lambda w: w.key(), g="four", pools=3, **more):
    """Lists of all free attempts, with showings, until 'stop' holds."""
    r = scene(n, size, roles, g, **more)
    for _ in range(pools):
        w = Watch(r)
        while r.blocks[0]["free"] and w.ask(take(r)):
            if stop(w):
                return True
        while not (r := Pool(n, (size,), edit=dict(idx=lambda x, r: x if roles[1] in (None, r.o["A"][0]) else {}[0]))).block(0):
            pass
    return False


def take(r):
    ks, r.blocks[0]["free"] = r.blocks[0]["free"], []
    return ks


def linear(rows, rhs, p):
    """The one solution of a linear system modulo p, or None."""
    m, at = np.column_stack([rows, rhs]) % p, 0
    for c in range(m.shape[1] - 1):
        hit = at + np.flatnonzero(m[at:, c])
        if not len(hit):
            return None
        m[[at, hit[0]]] = m[[hit[0], at]]
        m[at] = m[at] * pow(int(m[at, c]), -1, p) % p
        m = np.where(np.arange(len(m))[:, None] == at, m, m - np.outer(m[:, c], m[at])) % p
        at += 1
    return m[:at, -1]


def unmask(n, r, j, pairs):
    """The key from differences of packed points of signer j, each with the difference of its challenges."""
    R, o, f = n.R, r.o, n.g["f"]
    known = n.theirs(o, lambda k, U: draw(PP, R.n1, "keymask", k, U, o["pid"]))
    hid, x, slots, out = tuple(sorted(n.C)), r.S.index(j) + 1, tuple(-1 - e for e in range(f + 1)), []
    spot = lambda U: tuple(r.S.index(u) + 1 for u in U)
    for e, p in enumerate((P1, P2)):
        pack = lambda U, v: sum(weight(others(slots, (at,)), at, x, p) * weight(spot(U), at, x, p) % p * np.concatenate([v, np.zeros((-R.n1 % (f + 1), *v.shape[1:]), np.int64)])[t::f + 1] for t, at in enumerate(slots)) % p
        rows = [pack(hid, np.kron(np.eye(R.l, dtype=np.int64), R.circ(dc))) for dc, _ in pairs]
        rhs = [d[e] - sum(pack(U, R.times(dc, v % p)) for U, v in known.items() if j not in U) for dc, d in pairs]
        out.append(linear(np.concatenate(rows), np.concatenate(rhs), p))
    return all(v is not None for v in out) and n.s1(r.shat + sum(known.values()) + R.crt(out, (P1, P2)).astype(np.int64))


def bent(q, x, t): return [(a + t * b) % P for a, b in zip(q.line + [0] * len(x), through({0: prod(-u for u in x) % P, **{u: 0 for u in x}}) + [0] * len(q.line))][:max(len(q.line), len(x) + 1)]


def second_answer(n, j, asked=False):
    """After a pass, signer j answers again on false polynomials through its own point. With 'asked' it first gets round 1 of this request again."""
    w, r, q = passed(n, 8, lambda free: ([k] for k in free))
    got, line, pairs = q.seen[-1], q.line, []
    first, (_, box) = q.points(got, got["seeds"])[0][j], q.points(got, got["seeds"])
    for t in range(1, 9):
        q.line = line
        asked and Ask(r, 0, q.ks, q.text[1], who=[j])
        if q.two(bent(q, [r.S.index(j) + 1], t), who=[j, *n.C]) and q.chain:
            size, tail, c = len(first[0]), q.cut(q.bodies[j][0])[1], n.R.ball(q.picks[0]["ct"])
            tail = q.eye.inner(tail, q.d2, got["a"], j, got["seeds"][j]) if j in got["seeds"] else tail
            seeds = {g: n.K[g].link(r.state(g), q.d2, got["a"], j, g) if g in n.C else box.get((j, g)) for g in got["seeds"]}
            pts = np.frombuffer(tail[:4 * size], "<u2").astype(np.int64).reshape(2, size)
            pairs.append((c - got["c"], [pts[e] - first[e] - (0 if j in got["seeds"] else sum(q.eye.stream(q.d2, got["a"], j, g, x, p, size) for g, x in seeds.items())) for e, p in enumerate((P1, P2))]))
    return bool(pairs) and unmask(n, r, j, pairs)


def true_point(n, r, j, a, c): return [n.K[j].packed(r.state(j), a, c, p) for p in (P1, P2)]


def old_point(w):
    """A pass shows the seeds in the boxes. Do they open the point that an idle signer sent at a dead place?"""
    q, n = w.old[-1], w.n
    if q.won is not None:
        got = q.seen[-1]
        box = q.points(got, got["seeds"])[1]
        for p in w.old[:-1]:
            for place in range(len(p.seen), len(p.chain)):
                if p.at(place) == got["a"]:
                    tail, size = p.cut(p.bodies[2][place])[1], -(-n.R.n1 // 3)
                    seen = (np.frombuffer(tail[:2 * size], "<u2") - sum(q.eye.stream(p.d2, got["a"], 2, g, box[2, g], P1, size) for g in got["seeds"])) % P1
                    return bool((seen == true_point(n, w.r, 2, got["a"], n.R.ball(p.picks[p.chain[place]]["ct"]))[0]).all())
    return False


def one_stream(w):
    """Two tails of honest speaker 4 on one attempt lie under one stream, so their xor is the xor of points and seeds."""
    n, r = w.n, w.r
    true = lambda q, x: np.concatenate(true_point(n, r, 4, x["a"], x["c"])).astype("<u2").tobytes() + b"".join(n.K[4].link(r.state(4), q.d2, x["a"], j, 4) for j in (2, 5))
    return any(xor(x["parts"][4][1], y["parts"][4][1]) == xor(true(q, x), true(p, y)) for two in w.reads() for (q, x), (p, y) in combinations(two, 2))


def refused_response(w):
    q, n = w.old[-1], w.n
    y = lambda a: sum(w.r.state(i)["blocks"][0]["y"][a][:n.R.n1] for i in w.r.o["A"][0])
    return any(all(x["miss"].values()) and ((q.response(x, x["seeds"]) - y(x["a"]) - n.R.times(x["c"], n.key[:n.R.n1])) % PP == 0).all() for x in q.seen)


def refused_point(w):
    q, n, g = w.old[-1], w.n, 4
    for x in q.seen:
        size = -(-n.R.n1 // 3)
        seen = (np.frombuffer(x["parts"][2][1][:2 * size], "<u2") - q.eye.stream(q.d2, x["a"], 2, g, n.K[g].link(w.r.state(g), q.d2, x["a"], 2, g), P1, size)) % P1
        if all(x["miss"].values()) and (seen == true_point(n, w.r, 2, x["a"], x["c"])[0]).all():
            return True
    return False


def theirs(n, r, a, c, e):
    """The points of the corrupt signers on v, modulo the prime number e."""
    return {r.S.index(i) + 1: int(((v - u @ c - G @ n.R.form(c)) % n.R.pr[e])[0]) for i in n.C for u, G, v in [r.state(i)["pts"][a][e]]}


def dead_value(w, live):
    """The value v at a dead place, modulo the primes above five, from the body of idle signer 2."""
    q, n, r = w.old[-1], w.n, w.r
    if q.won is None or q.won + 1 == len(q.chain):
        return False
    got, a, c = q.seen[-1], q.at(q.won + 1), n.R.ball(q.picks[q.chain[q.won + 1]]["ct"])
    for e, p in list(enumerate(n.R.pr))[2:]:
        L = weight(others(r.S, (2,)), 2, 0, p)
        base_ = L * value(p, through({0: got["v"] % p, **theirs(n, r, got["a"], got["c"], e)}, p), 2) - got["parts"][2][0][e][0] if live else 0
        at = (q.cut(q.bodies[2][q.won + 1])[0][e][0] + base_) * pow(L, -1, p) % p
        if through({2: int(at), **theirs(n, r, a, c, e)}, p)[0] != truth(n, r, a, c) % p:
            return False
    return True


def false_pick(n):
    """Idle signer 2 gets another pick. The lanes of a corrupt speaker then give the difference of two scores."""
    r = scene(n, 4)
    for k in r.blocks[0]["free"]:
        n.approve(r.S, r.S, (b"", b"m"))
        q, other = Ask(r, 0, (k,)), Hs("other", k, size=48)
        if q.two(more=lambda i: dict(picks=[other]) if i == 2 else {}) and q.chain:
            got, c2, mine, ok = q.read(0, {}), n.R.ball(other), r.state(1), True
            for e, p in list(enumerate(n.R.pr))[2:]:
                lane = n.theirs(r.o, lambda s, U: draw(p, n.R.lanes[e], "lane", s, U, r.o["pid"], 1, p), 1)
                at0, at2 = sum(lane.values()) % p, sum(weight(U, 0, 2, p) * x for U, x in lane.items()) % p
                L = weight(others(r.S, (2,)), 2, 0, p)
                found = linear(np.stack([at0, L * at2], 1), got["lab"][1][e] - mine["zero"][got["a"]][e], p)
                one, two = theirs(n, r, got["a"], got["c"], e), theirs(n, r, got["a"], c2, e)
                ok &= found is not None and through({2: int(found[1]), **{x: two[x] - one[x] for x in one}}, p)[0] == (truth(n, r, got["a"], c2) - truth(n, r, got["a"], got["c"])) % p
            return bool(ok)
    return False


def closes(q): return bool(q and q.chain and (got := q.read(0, {})) and got["v"] == truth(q.n, q.r, got["a"], got["c"]))


def chosen_coin(n, how):
    """A polynomial of the coordinator's choice, for which the challenge begins with a zero byte."""
    r = scene(n, 2)
    q = request(r, 0, 1)
    tries = (bent(q, [r.S.index(j) + 1 for j in n.honest(r.S)], t) if how == "degree" else [t, *q.line[1:]] for t in range(1, 5000))
    return closes(q.two(next(x for x in tries if (lambda p: p and p["ct"][0] == 0)(q.picked(x)[0]))))


def false_coin(n):
    """The one honest active signer gets such a polynomial through its own point. The idle signers get the true one, with the picks of the false one."""
    r = scene(n, 2)
    q = request(r, 0, 1)
    true = q.line
    x = next(x for x in (bent(q, [4], t) for t in range(1, 5000)) if (lambda p: p and p["ct"][0] == 0)(q.picked(x)[0]))
    return closes(q.two(x, more=lambda i: dict(line=true) if i in (2, 5) else {}))


def foretold(n, how):
    """The coordinator names the challenge of an attempt before an honest speaker has marked it."""
    r = scene(n, 5)
    b, ks, line = 0, tuple(r.blocks[0]["free"][:2]), [0, 0, 0]
    if how == "pads":
        q = Ask(r, 0, ks, who=[2, *n.C])
        line = through({2: q.sent[2][0] * pow(basis(r.S, 2, P)[0], -1, P) % P, **{i: n.K[i].coin(r.state(i), q.dg) for i in n.C}})
    mu = n.R.mu(n.rec["pk"], b"", b"m")
    told = [n.R.pick(n.rec, mu, r.blocks[b]["w"][b, k], r.eye.shift(r.eye.first(r.o, b, r.blocks[b]["ct"], ks, mu, None), line, k)) for k in ks]
    q = Ask(r, b, ks, who=others(r.S, (2,)) if how == "pads" else None)
    q.line = line if how == "pads" else q.line
    return bool(q.two() and closes(q) and [x and x["ct"] for x in told] == [x and x["ct"] for x in q.picks])


def signed(r, text, **more):
    """Requests until one passes. True if the verifier accepts the signature on this pair."""
    picks = more.pop("picks", None)
    while r.blocks[0]["free"] and not r.n.refused:
        q = request(r, 0, 4, **more)
        q.mu = picks or q.mu
        if q.two(more=(lambda i: dict(picks=[x and x["ct"] for x in q.picks])) if picks else None) and q.walk().won is not None and r.n.R.verify(r.n.rec, *text, q.raw):
            return True
    return False


def other_message(n, how, true=False):
    r = scene(n, 12, g="true" if true else "four")
    mu = n.R.mu(n.rec["pk"], b"", b"other")
    if how == "context":
        return signed(r, (b"", bytes(256) + b"m"), ctx=bytes(256))
    return signed(r, (b"", b"other"), **(dict(picks=mu) if how == "picks" else dict(mu=mu, more=lambda i: dict(mu=mu))))


def unapproved(n, how):
    r = scene(n, 14, ((1, 3), None), "turns" if how == "set" else "four")
    for i in r.S:
        how and n.approve([i], (1, 2, 3, 4, 5, 6)[1:] if how == "set" else r.S, (b"", b"m"), b"other" if how == "key" else None, i % 5 + 1 if how == "party" else None)
    return signed(r, (b"", b"m"), approve=False)


def split_message(n):
    r = scene(n, 14)
    n.approve((2, 5), r.S, (b"", b"mild")), n.approve((4,), r.S, (b"", b"m"))
    return signed(r, (b"", b"m"), approve=False, more=lambda i: dict(text=(b"", b"mild")) if i in (2, 5) else {})


def helpers(n, how):
    r = scene(n, 14, ((4, 5), None), "four" if how == "row" else "helped")
    if how == "row":
        n.approve((1,), r.S, (b"", b"m"))
    V = dict(count=(4, 5), distinct=(4, 5, 5), inside=(4, 5, 9)).get(how, (1, 4, 5))
    return signed(r, (b"", b"m"), approve=False, V=V, more=lambda i: dict(role=dict(role=False), hashed=dict(V=(2, 4, 5)) if i == 1 else {}).get(how, {}))


def chosen_sum(n):
    """After the honest sd, the coordinator searches for an sd in a cheater's place that sets eight bits of the opened sum."""
    r = scene(n, 2)
    t = r.blocks[0]
    left = t["sum"][0] - sum(r.eye.seal(r.o, 0, i, x)[1][0] for i, x in t["sds"].items() if i != 1)
    t["sds"][1] = next(x for x in (Hs("try", e, size=48) for e in range(9999)) if (left - r.eye.seal(r.o, 0, 1, x)[1][0]) % 256 == 0)
    r.sums_of(0)
    return closes(request(r, 0, 2).two())


def one_challenge(n):
    """After the honest sd, step 9 comes again with one sum for all attempts, and two listed attempts get one challenge."""
    r = scene(n, 6)
    t = r.blocks[0]
    t["sum"] = (7 + sum(r.eye.seal(r.o, 0, i, x)[1] for i, x in t["sds"].items())) % 1024
    if not r.opens(0):
        return False
    for m in range(4):
        q = request(r, 0, 2, b"%d" % m)
        if q.two() and len(q.chain) == 2:
            return closes(q) and q.picks[0]["ct"] == q.picks[1]["ct"]
    return False


def flagged(n):
    n.start("all", (1, 2))
    while True:
        r = Pool(n, (6,), edit=dict(idx=lambda x, r: x if {1, 2} <= set(r.o["Sp"][0]) else {}[0]))
        if r.block(0) is not None and r.ready:
            for j in set(n.honest(r.S)) - set(r.o["Sp"][0]):
                for e, a in enumerate(r.eye.inside(r.o, 0)):
                    if [i for i, x in r.blocks[0]["flags"].items() if x[e]] == [j]:
                        return bool(Ask(r, 0, (a[1],)).line)


of = lambda play, *a, times=1, **k: [lambda n: play(n, *a, **k)] * times
KEY, FORGED, TOLD = "the key", "a signature that lacks an honest approval", "a challenge known before its attempt is marked"
MOD = ", modulo the primes above five"
list_table = [("memory only", "a restart drops all: " + KEY, of(restarted)), ("approval", "the approval: " + FORGED, of(unapproved, None)),
              ("approval names the key", "it names the key: the same", of(unapproved, "key")), ("approval names the set", "the set: the same", of(unapproved, "set")), ("approval names the party", "the party: the same", of(unapproved, "party")),
              ("short context", "the length of the context: a signature on another pair", of(other_message, "context")), ("mu is formed", "mu is formed (also at the true size): the same", of(other_message, "mu") + of(other_message, "mu", True)),
              ("picks are formed", "picks are formed: the same", of(other_message, "picks")), ("mu in the first digest", "the first digest hashes mu: " + FORGED, of(split_message)),
              ("approvers on helped rows only", "approvers on helped rows only: the same", of(helpers, "row")), ("count of approvers", "their count: the same", of(helpers, "count")),
              ("distinct approvers", "each once: the same", of(helpers, "distinct")), ("approvers in S", "inside S: the same", of(helpers, "inside")), ("role from the set", "the role is read from them: the same", of(helpers, "role")),
              ("approvers in the first digest", "the first digest hashes them: the same", of(helpers, "hashed")), ("sd opens cm", "each sd opens its cm: eight bits of an opened sum", of(chosen_sum)),
              ("sums open once", "the sums open once: " + KEY, of(reopened)), ("a flag of any signer", "a flag of any signer: a flagged attempt is served", of(flagged)), ("distinct entries", "distinct entries: " + KEY, of(twice, "twice")),
              ("free entries", "free entries (also at the true size): " + KEY, of(relist) + of(relist, True)), ("pads on the coin", "pads on the coin: " + TOLD, of(foretold, "pads")), ("coin in the shift", "the shift reads the coin: the same", of(foretold, "shift")),
              ("one answer of a speaker", "one answer of a speaker: " + KEY, of(second_answer, 4)), ("degree of the coin", "f + 1 coefficients: eight bits of the challenge", of(chosen_coin, "degree")),
              ("own point of the coin", "the own point: the same", of(chosen_coin, "any")),
              ("coin in the second digest", "the second digest hashes the polynomial: the same", of(false_coin, times=2)), ("picks in the second digest", "the second digest hashes the picks: the difference of two scores" + MOD, of(false_pick)),
              ("pads on bodies", "pads on bodies: v at a dead place" + MOD, of(lawful, 10, stop=lambda w: dead_value(w, False))), ("attempt in the pad of a body", "they name the attempt: the same", of(lawful, 10, stop=lambda w: dead_value(w, True))),
              ("new seeds for each listing", "new seeds for each listing: the point of an idle signer at a dead place", of(lawful, stop=old_point, pools=2)),
              ("a stream for each speaker", "a stream for each speaker: such a point at a refused place", of(lawful, 4, LAST, refused_point, pools=1)),
              ("points under the accept seed", "points under the accept seed: a refused response", of(lawful, 4, stop=refused_response, pools=1)), ("locks", "locks: " + KEY, of(lawful, 12, pools=2)),
              ("chained locks", "each lock holds the one before: " + KEY, of(lawful, 20, pools=2)), ("seed of this place", "the test of a showing: " + KEY, of(false_showing, "any")),
              ("accept seeds only", "accept seeds only: " + KEY, of(false_showing, "reject")), ("place of the seed", "the seed of the named place: " + KEY, of(false_showing, "other")),
              ("a showing forgets the list", "a showing forgets the list: " + KEY, of(second_showing)), ("later attempts only", "later attempts only: " + KEY, of(twice, "once")), ("a drop frees nothing", "a drop frees nothing: " + KEY, of(dropped))]
list_idle = [("step 7 once", "step 7 once", of(tables_twice, times=2)), ("length of the list", "the length of a list", of(lawful, 16, pools=1, most=3)), ("new first digest", "a new first digest", of(second_answer, 2, True)),
             ("one answer of another signer", "one answer of a signer that is no speaker", of(second_answer, 2)), ("attempt in the shift", "the attempt in the shift", of(one_challenge)),
             ("second digest in the accept stream", "the second digest in the accept stream", of(lawful, 12, stop=one_stream, pools=1)), ("an answered list", "an answered list at a showing", of(early_showing))]
