#!/usr/bin/env python3
"""Plays against the table of inputs of proofs/glaze-samples-eager.md, on the small form of _corner_eager_parties.py.
Run: python3 corner_eager_proofs_toy.py   (from code/calc/variants; needs numpy; a few minutes)

The coordinator and parties 3 and 4 are corrupt. A play works if a false release leaves, an honest party is marked, or a relation on honest values shows.
"""
import copy
import itertools
import sys

from _corner_eager_parties import *

IN, OUT, M, CELL = 52, 160, b"message", tiny.Q2 // 257
diff = lambda a, b: ((tiny.centre(a, 257) - tiny.centre(b, 257)) % tiny.Q2 + CELL // 2) // CELL % 257
ones = lambda n: setattr(n.form, "key", lambda s: (O([1]), None))
run = lambda n, S=(0, 3, 4), **k: Run(n, S, bad=(3, 4), **k)
refused = lambda n, rule: any(x == (0, *rule) for x in n.refused)
marked = lambda n: any(n.ps[i].marks & {0, 1} for i in (0, 1))
BIG = next(c for t in itertools.count() for c in [H("try", t)] if num("rare", c) % 1024 == 0)


def again(r, out, k, o=None, j=4, **lie):
    """Party j sends another score, or another late part."""
    p, old = r.p[j], out[j][1][k]["early"]
    out[j][0][k] = p.x[k // 2]["o"][k] = p.x[k // 2]["o"][k] if o is None else o % 257
    out[j][1][k] = dict(p.late(k, **lie), early=old and (p.led[k]["pub"], p.led[k]["hand"]))


def lifted(fit=None, **hook):
    """Party 4 moves an attempt into the window by a false score. fit may change what it sends."""
    def play(n):
        def score(r, out):
            o = out[4][0][0] + IN - OUT
            (fit or (lambda r, out, o: again(r, out, 0, o)))(r, out, o)
        r = run(n, coin=OUT, score=score, **hook)
        r.bind(0, M, [0]) and r.call(0, 0)
        return n.seen.false
    return play


def z_after(r, out, o):
    p, state = r.p[4], copy.deepcopy(r.net.rng)
    again(r, out, 0, o)
    chi, pub, t = r.f.chi(p.led[0]["kept"][0][1]), p.led[0]["pub"], np.arange(-57, 58)
    for a, b in itertools.combinations(range(24), 2):
        hit = np.argwhere(sum((((IN - OUT) * int(chi[10][c]) + int(chi[12 + a][c]) * (t[:, None] - int(pub[4][a])) + int(chi[12 + b][c]) * (t - int(pub[4][b]))) % 257 == 0) * 1 for c in (0, 1)) == 2)
        if len(hit):
            z = pub[4].copy()
            z[a], z[b] = int(t[hit[0][0]]), int(t[hit[0][1]])
            p.led[0]["pub"], r.net.rng = (*pub[:4], z, pub[5]), state
            return again(r, out, 0, o)


def late_after(r, out, o):
    p = r.p[4]
    again(r, out, 0, o)
    chi, (n, u0, *rest), kap, t = r.f.chi(p.led[0]["kept"][0][1]).astype(np.int64), p.led[0]["late"], int(p.kap[0]), np.arange(257)
    top = lambda c: chi[3][c] * (t * t - t) + chi[8][c] * t[:, None] + chi[9][c] * (t[:, None] + int(u0) - t) + chi[10][c] * (IN - OUT - kap * t[:, None])
    hit = np.argwhere((top(0) % 257 == 0) & (top(1) % 257 == 0))
    if len(hit):
        again(r, out, 0, o, fresh=dict(n=O([(n + int(hit[0][0])) % 257]), u=O([hit[0][1], *rest])))


def score_after(r, out, o):
    """False late values, with the score that the weights ask for, if they are known before the score."""
    p, true = r.p[4], out[4][0][0]
    n, *bits = p.led[0]["late"]
    for t in range(12000):
        r.net.rng, d, u0 = np.random.default_rng(t), t % 257, t // 257
        w = dict(n=O([(n + d) % 257]), u=O([u0, *bits[1:]]))
        top = r.f.sample(p, cat([w["n"], w["u"]]), p.label(4, 0), p.at(4, 0, "late"))["top"]
        chi = r.f.chi(p.digest(0, p.led[0]["pub"], top))
        u, v = chi[3] * (u0 * u0 - u0) + chi[8] * d + chi[9] * (d + bits[0] - u0) - int(p.kap[0]) * d * chi[10], chi[10]
        x = -u[0] * pow(int(v[0]) or 1, -1, 257) % 257
        if v[0] and (u[1] + x * v[1]) % 257 == 0 and r.f.inside(OUT + x + sum(r.f.score(q, 0, q.x[0]["ct"][0]) for q in r.p.values())):
            r.net.rng = np.random.default_rng(t)
            return again(r, out, 0, true + x, fresh=w)


def until(play, times):
    def many(n):
        for _ in range(times):
            n.ps = None
            if play(n):
                return True
    return many


def toss_again(r, nodes=None, key=None):
    """Party 0 gets the message of Toss once more, with new nodes or a new Key of party 4."""
    a = r.log["listing"]
    a = a | {4: dict(a[4], nodes=nodes or a[4]["nodes"], key=key or a[4]["key"])}
    r.p[0].toss(nodes={j: x["nodes"] for j, x in a.items()}, keys={j: x["key"][0] for j, x in a.items()}, cms={j: x["cm"] for j, x in a.items()}, hand={j: x["key"][1][0] for j, x in a.items() if 0 in x["key"][1]})


def late_key(where):
    """Party 4 lists kappa = 0, and shows kappa = 1 after the challenge. Its new Key comes beside the proof, or in a second toss."""
    def listing(r, out):
        r.p[4].kap = O([0])
        out[4]["key"] = r.p[4].key_step()

    def score(r, out):
        p = r.p[4]
        p.kap = p.led[0]["w"]["kap"] = O([1])
        r.new = p.key_step()
        again(r, out, 0, p.e[0] + r.f.score(p, 0, p.x[0]["ct"][0]))
        where == "toss" and toss_again(r, key=r.new)
    beside = {"to answer": lambda r, i, m: dict(m, proofs=m["proofs"] | {4: (*m["proofs"][4], (r.new[0], r.new[1][0][0]))}) if i == 0 else m}
    return called(IN, listing=listing, score=score, **(beside if where == "proof" else {}))


def two_lists_on_one_sid(what):
    """The coordinator sends List twice under one sid, so shares, labels and places repeat and all blocks are new."""
    def play(n):
        r = run(n, coin=IN)
        if what == "answer":
            r.bind(0, M, [0]) and r.call(0, 0) and r.start(1) and r.bind(0, M, [0]) and r.call(0, 0)
            return max(n.seen.count.values()) > 1
        r.all("commit", b=0)
        p = r.p[0]
        x, w = p.lead(b=0, ks=[0]), p.leaf[0][0]["w"]
        if not (r.start(1) and r.all("commit", b=0)):
            return False
        d = diff(x[0][0][0], p.lead(b=0, ks=[0])[0][0][0])
        return any(d) and all(d == (w - p.leaf[0][0]["w"]) % 257)
    return play


class Unseeded(Run):
    """A coordinator that never sends the secrets of Toss."""
    def all(r, name, **m): return name == "seeded" or super().all(name, **m)


def old_seed(close):
    """A second pool gets no seed. The leaf of party 4 holds its share plus a shift, with masks that fit the link weights of the first pool. The act ready comes before the block or after its scores."""
    def play(n):
        lam = run(n).p[4].lam

        def listing(r, out):
            p = r.p[4]
            p.e, p.mu = (p.e + IN - OUT) % 257, np.array([(p.mu[k] - lam[k] * (IN - OUT)) % 257 for k in lam], object)
            out[4]["nodes"] = p.bind()
        r = Unseeded(n, (0, 3, 4), close=close, coin=OUT, listing=listing)
        r.ok and r.bind(0, M, [0]) and (close or r.all("ready")) and r.call(0, 0)
        return n.seen.false
    return play


def shown(what):
    def play(n):
        r = run(n)
        y, p = r.bind(0, M, [0, 1]), r.p[0]
        if what == "leaf":
            return all(diff(y["early"][0, 0][0][0], y["early"][0, 1][0][0]) == (p.leaf[0][0]["w"] - p.leaf[1][0]["w"]) % 257)
        (k, h), top = ((0, 4) if what == "verifier" else (1, 3)), lambda k, h: y["late"][0, k]["hand"][h][0][0]
        return all(diff(top(0, 3), top(k, h)) == (p.led[0]["kept"][3][0] - p.led[k]["kept"][h][0]) % 257)
    return play


def two_leads(n):
    r = run(n)
    r.all("commit", b=0)
    p, x = r.p[0], [r.p[0].lead(b=0, ks=[0]) for _ in range(2)]
    if x[1] is None:
        return False
    (a, b), G = (y[0][0] for y in x), [r.f.rows_of(p.matrix(0, 0, y[0][0][0], y[0][0][3])) for y in x]
    return (G[0] != G[1]).any() and not any((a[4] - b[4] - diff(a[3], b[3]) - (G[0] - G[1]).dot(p.dirs[0])) % 257)


def one_stream(n):
    """One Lead on two attempts."""
    r = run(n)
    r.all("commit", b=0)
    p, x = r.p[0], r.p[0].lead(b=0, ks=[0, 1])
    G = [r.f.rows_of(p.matrix(0, k, x[k][0][0], x[k][0][3])) for k in (0, 1)]
    return not any((x[0][0][4] - x[1][0][4] - G[0].dot(p.dirs[0]) + G[1].dot(p.dirs[1])) % 257)


def two_proofs(n):
    r = run(n)
    y, p, got = r.bind(0, M), r.p[0], []
    for _ in range(2):
        x = p.prove(b=0, k=0, total=y["sums"][0], path=y["path"], seeds=y["seeds"])
        got += [(x["hand"][3][0][0], p.led[0]["kept"][3][0])] if x else []
    return len(got) == 2 and all(diff(got[0][0], got[1][0]) == (got[0][1] - got[1][1]) % 257) and any(got[0][1] != got[1][1])


def marks_honest(step_=None, *path, by=32):
    def bend(r, i, m):
        if i == 0:
            x = m = copy.deepcopy(m)
            for k in path:
                x = x[k]
            x[0] = (x[0] + by) % 64
        return m

    def play(n):
        r = run(n, (0, 1, 4), coin=IN, **({"to " + step_: bend} if step_ else {}))
        r.ok and r.bind(0, M, [0]) and r.call(0, 0)
        return marked(n)
    return play


def rare(how):
    """The coordinator brings party 0 to a challenge on which its witness fails just if kappa is 1."""
    def play(n):
        ones(n)
        mu, fake = n.form.digest(M), b"seed of the coordinator"
        x = next(v for t in itertools.count() for v in [res(4, 2048, t)] if num("rare", n.form.steer(mu, v)) % 1024 == 0)
        pads = lambda r, seeds: sum(r.f.pad(r.sid, j, 0, v, 0) for j, v in seeds.items())

        def reveal(r, i, m):
            r.seeds = {j: r.p[j].x[0]["seed"] for j in (3, 4)} | {0: fake}
            r.total = (x + pads(r, r.seeds)) % 2048
            r.path = [H("sum", r.sid, 0, 0, r.total), r.y[0]["path"][1]]
            return dict(m, e=H("e", [H("pad", r.sid, j, 0, r.seeds[j]) for j in r.S], r.path))
        hooks = dict(sent={"to score": lambda r, i, m: dict(m, cts=m["cts"] | {0: BIG})}, total={"to score": lambda r, i, m: dict(m, eager={0: (x + pads(r, m["seeds"])) % 2048})},
                     seed={"to reveal": reveal, "to score": lambda r, i, m: dict(m, eager={0: r.total}, path=r.path, seeds=r.seeds)}, lazy={"to score": lambda r, i, m: dict(m, cts=m["cts"] | {0: BIG})})[how]
        r = run(n, **hooks)
        r.bind(0, M, [] if how == "lazy" else [0]) and r.call(0, 0)
        return refused(n, ("prove" if how == "lazy" else "score", "witness"))
    return play


def off_pick(n):
    r = run(n, coin=IN, **{"to score": lambda r, i, m: dict(m, cts={0: H("chosen"), 1: m["cts"][1]})})
    y = r.bind(0, M)
    for j in (3, 4):
        r.keep(0, j, 0, r.p[j].late(0))
    links = {j: y["late"][j, 0]["link"] for j in (3, 4)}
    r.p[0].answer(b=0, k=0, scores=y["o"][0], links={0: (r.p[3].ell[0] - sum(links.values())) % 257} | links, proofs={j: r.message(0, 0, j, 0) for j in (3, 4)})
    return n.seen.false


def called(coin, **hook):
    def play(n):
        r = run(n, coin=coin, **hook)
        r.ok and r.bind(0, M, [0]) and r.call(0, 0)
        return n.seen.false
    return play


def shifted(how=None):
    """The leaf of party 4 holds its share plus a shift."""
    def listing(r, out):
        r.p[4].e = (r.p[4].e + IN - OUT) % 257
        out[4]["nodes"] = r.p[4].bind()
    less = lambda j: {"to answer": lambda r, i, m: dict(m, links=m["links"] | {j: (m["links"][j] - r.p[4].lam[0] * (IN - OUT)) % 257})}

    def chosen(who):
        def f(r, i, m):
            q = r.p[i]
            if not hasattr(r, "pick"):
                r.pick = next(x for t in itertools.count() for x in [H(t)] if res(1, 257, "lambda", H("seed", q.sid, q.nodes, q.keys, q.cms, m["secrets"] | {who: x}), 0)[0] == 0)
            return dict(secrets=m["secrets"] | {who: r.pick})
        return f

    def foreign(r, i, m):
        if not hasattr(r, "pick"):
            tries = ((x, m["cms"] | {0: H("cm", r.sid, 0, x)}) for t in itertools.count() for x in [H(t)])
            r.pick, r.cms = next(z for z in tries if res(1, 257, "lambda", H("seed", r.sid, m["nodes"], m["keys"], z[1], {0: z[0], 3: r.p[3].secret, 4: r.p[4].secret}), 0)[0] == 0)
        return dict(m, cms=r.cms)

    def without(r, i, m):
        """Party 4 commits last, to a secret that fits a seed with no secret of party 0."""
        if not hasattr(r, "pick"):
            tries = ((x, m["cms"] | {4: H("cm", r.sid, 4, x)}) for t in itertools.count() for x in [H(t)])
            r.pick, r.cms = next(z for z in tries if res(1, 257, "lambda", H("seed", r.sid, m["nodes"], m["keys"], z[1], {3: r.p[3].secret, 4: z[0]}), 0)[0] == 0)
        return dict(m, cms=r.cms)

    def fewer(r, i, m):
        """The cheaters leave out secrets of their own, and take the best of three seeds."""
        q, lists = r.p[i], [{j: x for j, x in m["secrets"].items() if j not in out} for out in ((3,), (4,), (3, 4))]
        return dict(secrets=min(lists, key=lambda x: res(1, 257, "lambda", H("seed", q.sid, q.nodes, q.keys, q.cms, x), 0)[0]))

    def more(r, i, m):
        """The list of Toss held twelve commitments with no member. The cheaters open the subset of them that fits."""
        q = r.p[i]
        if not hasattr(r, "pick"):
            lists = (m["secrets"] | {j: H(j) for j in GUESTS if t >> j - GUESTS[0] & 1} for t in range(1, 2 ** len(GUESTS)))
            r.pick = next(x for x in lists if res(1, 257, "lambda", H("seed", q.sid, q.nodes, q.keys, q.cms, x), 0)[0] == 0)
        return dict(secrets=r.pick)
    GUESTS = range(5, 17)
    guests = {"to toss": lambda r, i, m: dict(m, cms=m["cms"] | {j: H("cm", r.sid, j, H(j)) for j in GUESTS}), "to seeded": more}
    extra = {"to answer": lambda r, i, m: dict(m, links=m["links"] | {1: -r.p[4].lam[0] * (IN - OUT) % 257})}
    hooks = {None: {}, "extra": extra, "short": {"to toss": without, "to seeded": lambda r, i, m: dict(secrets={3: m["secrets"][3], 4: r.pick})}, "own": less(0), "list": less(4), "secret": {"to seeded": chosen(4)}, "entry": {"to toss": foreign, "to seeded": lambda r, i, m: dict(secrets=m["secrets"] | {0: r.pick})},
             "foreign secret": {"to seeded": chosen(0)}, "foreign commitment": {"to toss": foreign}, "fewer": {"to seeded": fewer}, "more": guests}[how]
    return called(OUT, listing=listing, **hooks)


def other_set(n):
    """The cheaters name their shares. Their leaves of attempt 0 hold 0 and the masks of attempt 1. Attempt 1 is proved last, and attempt 0 is called."""
    make = n.pool

    def pool(sid, S, B):
        p = make(sid, S, B)
        p.u[3][0], p.u[4][0], p.u[3][1], p.u[4][1] = 0, OUT - IN, 0, 0
        return p

    def listing(r, out):
        for j in (3, 4):
            r.p[j].e[0], r.p[j].mu[0] = 0, r.p[j].mu[1].copy()
            out[j]["nodes"] = r.p[j].bind()
    n.pool = pool
    r = run(n, coin=OUT, listing=listing)
    y = r.bind(0, M, [0])
    last = r.all("prove", b=0, k=1, total=y["sums"][1], path=y["path"], seeds=y["seeds"])
    r.p[0].answer(b=0, k=0, scores=y["o"][0], links={0: last[0]["link"], 3: y["late"][3, 0]["link"], 4: y["late"][4, 0]["link"]}, proofs={j: r.message(0, 0, j, 0) for j in (3, 4)})
    return n.seen.false


def two_answers(n):
    r = run(n, coin=IN)
    r.bind(0, M, [0, 1])
    r.call(0, 0), r.call(0, 1)
    return max(n.seen.count.values()) > 1


def other_block(n):
    """Answer names block 0 and an attempt of block 1, which has answered."""
    r = run(n, B=2, coin=IN)
    r.bind(0, M)
    y = r.bind(1, M, [2, 3])
    for b, k in ((1, 2), (0, 3)):
        r.p[0].answer(b=b, k=k, scores=y["o"][k], links={j: y["late"][j, k]["link"] for j in r.S}, proofs={j: r.message(1, k, j, 0) for j in (3, 4)})
    return max(n.seen.count.values()) > 1


def not_ready(n):
    r = run(n, coin=OUT, close=False)
    n.pools[r.sid].move = IN - OUT
    r.all("ready"), r.bind(0, M, [0]), r.call(0, 0)
    return n.seen.false


def two_lists(n):
    move = lambda r, i, m: dict(m, scores=m["scores"] | {(j := {0: 1, 1: 3}.get(i, i)): (m["scores"][j] + IN - OUT) % 257})
    r = run(n, (0, 1, 3, 4), coin=OUT, **{"to answer": move})
    r.bind(0, M, [0]) and r.call(0, 0)
    return n.seen.false


def other_leaf(toss=False):
    """Party 4 takes new leaves after the toss. Their nodes may come in a second toss."""
    def commit(r, out):
        p = r.p[4]
        p.dirs = {k: (d + 2) % 3 - 1 for k, d in p.dirs.items()}
        nodes = p.bind()
        toss and toss_again(r, nodes=nodes)
    return lambda n: ones(n) or called(IN, commit=commit)(n)


def long_entry(after):
    def play(n):
        def listing(r, out):
            for d in r.p[4].dirs.values():
                d[0] = 128
            out[4]["nodes"] = r.p[4].bind()

        def lead(r, out): out[4] = {0: r.p[4].early(0, after=after)}
        r = run(n, coin=IN, listing=listing, lead=lead)
        y = r.bind(0, M, [0], [0])
        return r.f.ball(y["pick"][0])[0][0] == 0 and r.call(0, 0) and n.seen.false
    return until(play, 14)


def unapproved(n):
    r = run(n, coin=IN)
    return r.bind(0, M, [0], approve=False) and r.call(0, 0)


def at_edge(f, parts, top, w, at, thetas):
    """Counters and tags of party 4 toward party 0, where the tag of one place lies at an edge in the named columns. It also gives the columns where the key is one more just if the digit is theta or more."""
    step_, chunk = CELL // 64, at // 8
    tau = (tiny.centre(top, 257) - f.dots(f.s(4), parts) - CELL * w + tiny.Q2 // 2) % tiny.Q2 - tiny.Q2 // 2
    N, done = f.numbers(("tags", 4, 0), parts), []
    ctr = f.counters(N, 8 * abs(tau) + 8)
    for c, theta in thetas.items():
        edge = lambda t: abs((N[c][at] + t * step_ + (2 * theta - 1) * tau[at] // 2 + CELL // 2) % CELL - CELL // 2)
        t = min(range(64), key=edge)
        cells = lambda i: [(N[c][i] + t * step_ + d * tau[i]) // CELL for d in range(-8, 8)]
        if all(len(set(cells(i))) == 1 for i in range(len(w))[8 * chunk:8 * chunk + 8] if i != at) and [x - cells(at)[0] for x in cells(at)] == [int(d >= theta) for d in range(-8, 8)]:
            ctr[c][chunk], done = t, done + [c]
    tags = f.quotient(N, ctr)
    for c in range(8):
        tags[c][at] = (N[c][at] + ctr[c][chunk] * step_ + 7 * tau[at]) % tiny.Q2 // CELL
    return ctr, tags, done


def probe(r, thetas):
    """The first mask of a proof of party 4 toward party 0 gets a long noise, and its tag lies at an edge in the named columns."""
    p, f = r.p[4], r.f
    e, lab = p.led[0], p.label(4, 0)
    m = f.sample(p, e["tags"][0][1], lab, p.at(4, 0, "mask", 0), O([CELL // 32, 0]))
    parts = [(lab, p.at(4, 0, "leaf"), 30), (lab, m["at"], 2)]
    ctr, tags, done = at_edge(f, parts, cat([e["pub"][0], e["pub"][3], e["pub"][5], m["top"]]), cat([e["values"], m["w"]]), 30, thetas)
    e["tags"][0], e["hand"][0] = (cat([tags, e["tags"][0][0][:, 32:]], 1), m["w"]), (m["top"], [ctr, e["hand"][0][1][1]])
    return done


def probe_key(r, out, thetas):
    """The same on the first mask of Key."""
    p, f = r.p[4], r.f
    lab = p.label(4, "key")
    m = f.sample(p, res(2, 257, p.fresh()), lab, 1 + 2 * p.after(4).index(0), O([CELL // 32, 0]))
    w = cat([p.kap, m["w"]])
    ctr, tags, r.done = at_edge(f, [(lab, 0, 1), (lab, m["at"], 2)], cat([p.kx["top"], m["top"]]), w, 1, thetas)
    cw = p.columns(3, 1, p.sid, 4, 0, p.kx["top"], m["top"], [ctr])
    x = m["top"], [ctr], cw.dot(w) % 257, H("key sums", p.sid, tags.dot(cw.T) % 257)
    out[4]["key"][1][0] = x, p.tag(4, 0, "key", p.kx["top"], x)


def beside(n, count, make):
    """Pools side by side. Each has processes of its own, and the processes of a party share its lists of marks and of sids."""
    runs = [make()]
    for _ in range(count - 1):
        old, n.ps = n.ps, [Member(n, p.i, p.corrupt) for p in n.ps]
        for p, q in zip(n.ps, old):
            p.marks, p.sids = q.marks, q.sids
        runs.append(make())
    return runs


class Held(Run):
    """A coordinator that stops after List, and sends the message of Toss later."""
    def start(r, B, close=True): r.lists = r.all("listing", sid=r.sid, S=r.S, B=B)

    def toss(r):
        a = r.lists
        return r.all("toss", nodes={j: x["nodes"] for j, x in a.items()}, keys={j: x["key"][0] for j, x in a.items()}, cms={j: x["cm"] for j, x in a.items()},
                     hand=lambda h: {j: x["key"][1][h] for j, x in a.items() if h in x["key"][1]})


def key_digits(ahead):
    """A search on the digits of party 0 toward party 4, by one verdict on Key in each pool. All pools are listed before the first verdict, or each one in its turn.
    It works if the search ends on the true digits."""
    def play(n):
        lo, hi, used, make = [-8] * 8, [7] * 8, 0, lambda: Held(n, (0, 3, 4), bad=(3, 4))
        pools = beside(n, 64, make) if ahead else None
        while lo != hi and used < 64:
            r, c = pools[used] if ahead else make(), next(c for c in range(8) if lo[c] < hi[c])
            used, theta = used + 1, (lo[c] + hi[c] + 1) // 2
            if not r.lists:
                return False
            probe_key(r, r.lists, {c: theta})
            passed = r.toss()
            if refused(n, ("toss", "unmarked at Key")):
                return False
            if r.done:
                lo[c], hi[c] = (theta, hi[c]) if passed else (lo[c], theta - 1)
        SEEN.append(("by verdicts on Key" + ", in turn" * (not ahead), used, "pools", len(n.ps[0].marks)))
        return lo == hi == list(n.form.digits(4, 0))
    return play


def digits(locked, ahead=True):
    """The same by proofs, in pools that are ready before the first call: one verdict for each call, or all columns at once against a lock.
    All blocks are bound and scored before the first call, or each one in its turn. Party 4 forms its handed fields and its late part again for each call."""
    def play(n):
        lo, hi, n.calls, pools = [-8] * 8, [7] * 8, 0, beside(n, 12 if locked else 64, lambda: run(n, coin=IN))
        bound = lambda r: r.ok and r.bind(0, M, [0], [0])
        if ahead:
            pools = [r for r in pools if bound(r)]
        while lo != hi and n.calls < len(pools):
            n.calls, live = n.calls + 1, [c for c in range(8) if lo[c] < hi[c]]
            ask = {c: (lo[c] + hi[c] + 1) // 2 for c in (live if locked else live[:1])}
            r = n.seen.run = pools[n.calls - 1]
            if not ahead and not bound(r):
                return False
            done, e = probe(r, ask), r.p[4].led[0]
            r.keep(0, 4, 0, dict(r.p[4].late(0), early=(e["pub"], e["hand"])))
            got = r.call(0, 0)
            if refused(n, ("answer", "unmarked")):
                return False
            if not locked:
                bits = [bool(got)] * len(done)
            elif not got or got[0][0] != "locked":
                return False
            else:
                _, pd, cw, last = e["kept"][0]
                sums = lambda b: H("sums", pd, (e["tags"][0][0].dot(cw.T) - np.outer([c in done and not b[done.index(c)] for c in range(8)], cw[:, 30])) % 257, last)
                bits = next((b for b in itertools.product((1, 0), repeat=len(done)) if got[0][1] == H("lock", [r.message(0, 0, 3, 0)[3][0][2], sums(b)])), None)
                if bits is None:
                    continue
            for c, b in zip(done, bits):
                lo[c], hi[c] = (ask[c], hi[c]) if b else (lo[c], ask[c] - 1)
        SEEN.append((("against a lock" if locked else "by verdicts on proofs") + ", in turn" * (not ahead), n.calls, "calls", len(n.ps[0].marks)))
        return lo == hi == list(n.form.digits(4, 0))
    return play


def sent(play):
    """The same play in the form with sent challenges."""
    def go(n):
        n.sent = True
        return play(n)
    return go


def other_sum(n):
    """In the form with sent challenges, the coordinator opens another sum at Answer, whose pick it sent."""
    x = res(4, 2048, "other")
    at = lambda r, m: (x + sum(r.f.pad(r.sid, j, 0, v, 0) for j, v in m["seeds"].items())) % 2048
    return called(IN, **{"to score": lambda r, i, m: dict(m, cts=m["cts"] | {0: r.f.steer(r.f.digest(M), x)}), "to answer": lambda r, i, m: dict(m, total=at(r, m))})(n)


def honest(S):
    def play(n):
        r, done = Run(n, S, B=14), 0
        for b in range(14):
            r.bind(b, M, [2 * b] * (b % 3 > 0), [2 * b, 2 * b + 1] * (b % 2))
            done += sum(bool(r.call(b, k)) for k in r.passing(b)[:1])
        return done and not n.refused and not n.seen.false and not any(p.marks for p in n.ps)
    return play


def proofs_first(n):
    """All proofs leave before the pool is ready."""
    r = Run(n, [0, 2, 3], B=2, close=False, coin=IN)
    r.bind(0, M, [0, 1], [0]), r.bind(1, M, [3])
    return r.all("ready") and r.call(0, 1) and r.call(1, 3) and not n.refused and not n.seen.false


SEEN = []
TABLE = [
    ("one List", "a second List under one sid shows a difference of leaves, or frees a block that has answered", [two_lists_on_one_sid("leaf"), two_lists_on_one_sid("answer")]),
    ("tag on the key", "a changed counter on kappa marks an honest prover", [marks_honest("toss", "hand", 1, 0, 1, 0, 2)]),
    ("own entry, own secret", "a toss that cheaters choose passes a shifted share", [shifted("entry")]),
    ("commitments", "the same, by a secret that follows the others", [shifted("secret")]),
    ("count of secrets, own secret", "the same, by a seed with no secret of the honest member", [shifted("short")]),
    ("count of entries, count of secrets", "the same, by a subset of secrets that have no member", [shifted("more")]),
    ("the seed of this pool", "the same, on the seed of the last pool", [old_seed(True), old_seed(False)]),
    ("the key from the list", "a kappa that follows the challenge passes", [until(late_key("proof"), 8)]),
    ("one toss", "a second toss passes a late kappa or a late leaf", [until(late_key("toss"), 8), until(other_leaf(True), 8)]),
    ("a slice for each attempt", "two open leaves show a difference of witnesses", [shown("leaf")]),
    ("masks for each verifier", "two verifiers see a difference of coefficients", [shown("verifier")]),
    ("masks for each attempt", "two attempts show a difference of coefficients", [shown("attempt")]),
    ("one lead", "a second Lead shows the direction", [two_leads]),
    ("the stream names the attempt", "two attempts share their masks and show both directions", [until(one_stream, 20)]),
    ("masks in the matrix", "masks that follow the matrix pass a long entry", [long_entry(True)]),
    ("length of z", "a long entry passes", [long_entry(False)]),
    ("the full margin", "counters with no room for later values mark honest provers", [until(marks_honest(), 16)]),
    ("approval", "a response leaves with no approval", [unapproved]),
    ("the pick at Score", "a sent challenge reads kappa from a refusal", [rare("sent")]),
    ("bound digest", "the same, by a chosen sum, or a release on it", [rare("total"), sent(other_sum)]),
    ("own seed", "the same, by a foreign seed at the own place", [rare("seed")]),
    ("the pick at Prove", "the same, on an attempt that was scored only", [rare("lazy")]),
    ("the wide slack", "with sent challenges, a narrow range reads kappa from a refusal", [sent(rare("sent"))]),
    ("the pick at Answer", "with sent challenges, a response leaves off the pick", [sent(called(IN, **{"to score": lambda r, i, m: dict(m, cts=m["cts"] | {0: H("chosen")})}))]),
    ("statement in the weights", "a score that follows the weights passes", [lifted(score_after)]),
    ("early part in the weights", "projections that follow the weights pass a false score", [lifted(z_after)]),
    ("late samples in the weights", "values that follow the weights pass a false score", [until(lifted(late_after), 6)]),
    ("one answer", "a block releases twice", [two_answers]),
    ("the attempt lies in the block", "the same, on the state of another block", [other_block]),
    ("ready", "a false coin releases", [not_ready]),
    ("unmarked at Key", "verdicts on Key read all digits, in pools that were listed side by side", [key_digits(True)]),
    ("unmarked", "verdicts on proofs read all digits, on blocks that were scored side by side", [digits(False)]),
    ("proved first", "a response leaves off the pick", [off_pick]),
    ("own score", "a foreign score at the own place releases", [called(OUT, **{"to answer": lambda r, i, m: dict(m, scores=m["scores"] | {0: (m["scores"][0] + IN - OUT) % 257})})]),
    ("count of scores", "a score with no member releases", [called(OUT, **{"to answer": lambda r, i, m: dict(m, scores=m["scores"] | {1: (IN - OUT) % 257})})]),
    ("window", "a release off the window", [called(OUT)]),
    ("sum of links", "a leaf holds a shifted share", [shifted()]),
    ("own link", "the same, with a foreign share at the own place", [shifted("own")]),
    ("link of the list", "the same, with a proof on another share than the list holds", [shifted("list")]),
    ("count of links", "the same, with a share that has no member", [shifted("extra")]),
    ("the link set follows k", "a link set from the last Prove passes shares that cheaters name", [other_set]),
    ("proofs", "a call with no proofs passes a false score", [lifted(**{"to answer": lambda r, i, m: dict(m, proofs={})})]),
    ("tag on the proof", "a changed sum marks an honest prover", [marks_honest("answer", "proofs", 1, 3, 0, 1, by=1)]),
    ("early fields in the tag", "a changed early counter marks an honest prover", [marks_honest("answer", "proofs", 1, 0, 1, 1, 0, 2)]),
    ("counts", "one more coefficient passes a false score", [lifted(lambda r, out, o: again(r, out, 0, o, extra=True))]),
    ("path", "a leaf that follows the toss passes", [until(other_leaf(), 8)]),
    ("digit test", "a false score passes", [lifted()]),
    ("scores in the label", "two lists, each false where its holder does not look, release", [two_lists]),
    ("the test before the answer", "a lock on the sums gives all digits with no mark", [digits(True)]),
]
GENERAL = [lifted(), lifted(lambda r, out, o: again(r, out, 0, o, noise=O([CELL // 4, 0, 0, 0, 0]))), until(late_key("proof"), 3), shifted()]
IDLE = [(x, "the rule " + x, GENERAL) for x in ("column test", "column test of the key", "chosen samples in the column weights", "witness")]
IDLE += [("one proof", "the rule one proof, since a second late part repeats the values of the first", [two_proofs]),
         ("own entry", "the own entry alone, which the own secret and the commitments back", [shifted("entry"), shifted("foreign commitment")]),
         ("own secret", "the own secret alone, which the own entry, the commitments and the count back", [shifted("entry"), shifted("foreign secret"), shifted("short")]),
         ("count of secrets", "the count of secrets alone, since a short list lacks the own secret or gives three more seeds, and a long one needs more entries", [shifted("short"), shifted("fewer"), shifted("more")]),
         ("count of entries", "the count of entries alone, which the count of secrets backs", [shifted("more")]),
         ("unmarked at other steps", "the marks at List and at the other steps with no digit test, which the marks at Key and at Answer back", [key_digits(False), digits(False, False)])]


def main():
    bad, only = [], sys.argv[1:]

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    pick = lambda rows: [x for x in rows if not only or x[0] in only]
    controls(check, pick(TABLE), pick(IDLE), [g(honest(S)) for S in ([0, 1, 2], [1, 3, 4], [0, 1, 2, 4], range(5)) for g in (lambda x: x, sent)] + [proofs_first, sent(proofs_first)], World)
    if not only:
        both = [[play(World(0, drop)) for drop in ([rule], [rule, "unmarked at other steps"])] for play, rule in ((key_digits(False), "unmarked at Key"), (digits(False, False), "unmarked"))]
        check("the searches in turn fail without the marks at Key or at Answer alone, and work if the marks at the other steps are dropped too", both == [[False, True]] * 2)
    print("searches on 32 bits of digits that ran to their end: " + "; ".join("%s, %d %s, %d marked" % x for x in SEEN))
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
