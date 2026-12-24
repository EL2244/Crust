#!/usr/bin/env python3
"""Plays against the table of inputs of the folded check, on messages. Run: python3 corner_coins_ahead_toy.py   (from code/calc/variants; about a minute)

The engine is its ideal form: a dealer gives shares of slots and of the listed products, the adversary names errors, and Check tests claims on the true slots.
The prime, the field of degree five and the program of a coin (a chain of four, the comb of 64) are the true ones, on eight slot numbers.
Proofs of scores are ideal: one passes if the leaf under the kept node meets the statement of the verifier, which must be that of the prover if the prover is honest.
Two blocks of three coins, links on two attempts or one, bundles of four samples. Four parties sign, and the coordinator and parties 2 and 3 are corrupt unless a play says otherwise.
"""
import itertools

import _corner_coins_ahead_fold as fold
import lasting_samples_levers as lev
from _corner_coins_ahead_fold import DEG, LINK, P, kmul, obj
from _inputs_kit import H, Net, Party, Refused, controls, flow, step
from _lasting_late import residue, root, words

CHAIN, POINTS, K, B, SET, WIDTH, COLS, S = 4, 64, 3, 2, 2, 4, 8, [0, 1, 2, 3]
SQ, MQ = lev.coin(CHAIN, POINTS, True, True)[:2]
UNITS, COINS, SETS = lev.crossed_coin(CHAIN, POINTS, True, [1] * SQ, {})[1], range(K * B), fold.sets_of(K, B, SET)
draw = lambda net, n: obj(net.rng.integers(0, P, n))


def coin(k, opened, known):
    name = lambda x: None if x is None else ("sq", ("m", k, x[1])) if x[0] == "sq" else (x[0], k, *x[1:])
    return {j: {name(x): c for x, c in f.items()} for j, f in lev.crossed_coin(CHAIN, POINTS, True, opened, known)[0].items()}


class Engine:
    """Slots, products with named errors, and Check. shown collects the sums that a Check shows once all honest parties have sent on one view."""

    def __init__(e, net, honest, errors):
        uses = lambda rule: net.met.add(rule) or rule not in net.drop
        e.place, n, e.prods, _, e.read = fold.layout(K, B, SET, WIDTH, COLS, UNITS, SQ, MQ, not uses("a spare for each bundle"), not uses("a mask for each point"))
        e.set = lambda g: g if uses("a mask for each link set") or g != 3 else 1
        e.place.update({("mu", g, j): e.place["mu", e.set(g), j] for g in range(len(SETS)) for j in range(LINK)})
        e.net, e.honest, e.a, e.calls, e.shown = net, honest, draw(net, n), {}, []
        split = lambda v: (lambda x: x + [(v - sum(x)) % P])([draw(net, len(v)) for _ in S[1:]])
        e.sh = split(e.a)
        cut = lambda j: e.a[COLS * j:COLS * j + COLS]
        e.ps = list(zip(*[split((cut(a) * cut(b) + errors.get((a, b), 0)) % P) for a, b in e.prods]))
        e.keys = {(i, j): net.rng.bytes(32) for i in S for j in S if i < j}

    def value(e, f): return sum(c * (1 if v is None else e.a[e.place[v]]) for v, c in f.items()) % P

    def check(e, i, vw, claims):
        cx = H("cx", vw, [(sorted(f.items(), key=repr), t) for f, t in claims])
        e.calls.setdefault(cx, set()).add(i)
        if e.calls[cx] >= set(e.honest) and i in e.honest:
            chi = obj(words(cx, "lanes", 5 * len(claims))).reshape(5, -1)
            e.shown.append((chi, claims, chi.dot(obj(e.value(f) for f, _ in claims)) % P))
        return cx, all(e.value(f) == t % P for f, t in claims)


class Signer(Party):
    def __init__(s, net, i, e, corrupt):
        super().__init__(net, i, corrupt)
        s.i, s.e, s.at, s.state, s.calls, s.sent, s.ready, s.cx, s.failed, s.over, s.index = i, e, "start", {}, {}, {}, None, None, False, False, {x: n for n, x in enumerate(e.prods)}

    def uses(s, rule): return s.net.met.add(rule) or rule not in s.net.drop
    def pad(s, n, *label): return sum((1 if j > s.i else -1) * obj(words(s.e.keys[min(s.i, j), max(s.i, j)] + H(*label), "pad", n)) for j in S if j != s.i)
    def slot(s, v): return s.e.sh[s.i][s.e.place[v]]
    def view(s, *x): s.dg = H("view", s.dg, x)

    def product(s, v):
        a, b = (s.e.place[v[1]],) * 2 if v[0] == "sq" else (s.e.place["s", v[1], v[2]], s.e.place["s", v[1], v[3]])
        return s.e.ps[s.i][s.index[a // COLS, b // COLS]][a % COLS]

    def shares(s, forms, *label):
        own = lambda v: s.i == 0 if v is None else s.product(v) if v[0] in ("sq", "pr") else s.slot(v)
        return (obj(sum(c * own(v) for v, c in f.items()) for f in forms) + s.pad(len(forms), label, s.dg)) % P

    def turn(s, at):
        ok, s.at = s.at == at, None
        s.need(a_failed_check_ends_the_pool=not s.failed, order=ok)

    @step("sid")
    def lists(s, sid):
        s.turn("start")
        s.sid = s.dg = sid
        s.coin = {k: (s.slot(("u", k)) + s.pad(1, sid, "u", k)[0]) % P for k in COINS}
        s.mu = {(g, j): (s.slot(("mu", g, j)) + s.pad(1, sid, "mu", s.e.set(g), j)[0]) % P for g in range(len(SETS)) for j in range(LINK)}
        s.secret, s.at = s.fresh(), "toss"
        return s.entry()

    def entry(s):
        """The node of the own leaf and the commitment to the own secret. The net holds the leaf under its node, for the proofs."""
        leaf = dict(s.coin), dict(s.mu)
        s.own = H("node", s.sid, s.i, leaf), H("secret", s.sid, s.i, s.secret)
        s.net.leaves[s.own[0]] = leaf
        return s.own

    def listed(s, entries): return entries if s.uses("nodes in the digest") else {j: x[1] for j, x in entries.items()}

    @step("entries")
    def toss(s, entries):
        s.turn("toss")
        s.need(count=sorted(entries) == S, own_entry=entries[s.i] == s.own)
        s.entries, s.at = entries, "squares"
        s.view(s.listed(entries))
        return s.secret, {j: s.tag(s.i, j, s.secret) for j in S if j != s.i}

    def tag(s, i, j, secret): return H("echo", s.e.keys[min(i, j), max(i, j)], i, j, s.dg, secret)

    @step("secrets", "tags")
    def squares(s, secrets, tags):
        s.turn("squares")
        s.need(count=sorted(secrets) == S, own_secret=lambda: secrets[s.i] == s.secret, echo=lambda: all(tags.get(j) == s.tag(j, s.i, secrets[j]) for j in S if j != s.i),
               secrets=lambda: all(s.entries[j][1] == H("secret", s.sid, j, secrets[j]) for j in S))
        s.seed = H("seed", s.dg, secrets)
        s.lw, s.at = {k: words(s.seed, "link %d" % k, LINK) for k in COINS}, "program"
        s.view(secrets)
        s.wait, s.known = None, {k: {} for k in COINS}
        return s.shares([{("sq", ("s", k, i)): 1} for k in COINS for i in range(SQ)], "square")

    def link(s, members, g, leaf): return [(leaf[1][g, j] + sum(s.lw[k][j] * leaf[0][k] for k in members)) % P for j in range(LINK)]

    @step("sums")
    def program(s, sums):
        s.turn("program")
        s.need(count=len(sums) == (len(COINS) * SQ if s.wait is None else len(s.wait)))
        if s.wait is None:
            s.need(C7=all(x and residue(int(x)) for x in sums))
            s.sq = {k: [int(x) for x in sums[k * SQ:k * SQ + SQ]] for k in COINS}
        for (k, j), t in zip(s.wait or (), sums):
            s.known[k][j] = int(t)
        s.view(sums)
        s.wait = {(k, j): f for k in COINS for j, f in coin(k, s.sq[k], s.known[k]).items() if j not in s.known[k]}
        out, s.at = s.shares(list(s.wait.values()), "program"), "program"
        if (0, MQ) not in s.wait:
            return out
        s.at = "points"
        return obj(list(out) + [x for g, y in enumerate(SETS) for x in s.link(y, g, (s.coin, s.mu))])

    @step("sums", "psi?")
    def points(s, sums, psi=None):
        s.turn("points")
        s.need(count=len(sums) == len(s.wait) + LINK * len(SETS))
        before = s.dg
        for (k, j), t in zip(s.wait, sums):
            s.known[k][j] = int(t)
        s.kept = sums[len(s.wait):].reshape(-1, LINK)
        s.view(sums)
        s.forms = [f for k in COINS for f in [{("sq", ("s", k, i)): 1} for i in range(SQ)] + [coin(k, s.sq[k], s.known[k])[j] for j in range(MQ + 1)]]
        s.psi, s.head = fold.weights(s.dg if s.uses("last sums before the weights") else before, len(s.forms))
        s.psi = s.psi if psi is None or s.keeps("weights formed") else psi
        for n in range(len(s.forms)):
            at = n % (SQ + MQ + 1)
            if not s.uses("weights on " + ("squares" if at < SQ else "masked openings" if at < SQ + MQ else "last openings")):
                s.psi[n] = 0
            if not s.uses("a weight for each value"):
                s.psi[n] = s.psi[at]
        values = [t for k in COINS for t in s.sq[k] + [s.known[k][j] for j in range(MQ + 1)]]
        s.fold = fold.Fold(s.e.place, COLS, WIDTH, s.e.read, s.forms, values, s.psi, s.uses("spare in f"), s.uses("masks on points"))
        s.at, s.first = "values", s.dg
        return (s.fold.points(lambda a, b: s.e.ps[s.i][s.index[a, b]], s.slot) + s.pad(2 * WIDTH * DEG, "points", s.dg)) % P

    @step("sums", "r?")
    def values(s, sums, r=None):
        s.turn("values")
        s.need(count=len(sums) == 2 * WIDTH * DEG)
        s.view(sums, s.head if s.uses("weights before the point") else 0)
        s.h, s.r = sums, fold.point(s.dg if s.uses("points before the point") else s.first)
        s.r = s.r if r is None or s.keeps("point formed") else r
        s.f, s.at = s.fold.forms(s.r), "check"
        return s.shares(s.f, "values")

    @step("sums")
    def check(s, sums):
        s.turn("check")
        s.need(one_check=s.cx is None, count=len(sums) == len(s.f))
        s.view(sums)
        total, at = s.fold.claims(s.r, s.h, sums)
        links = [({("mu", g, j): 1, **{("u", k): s.lw[k][j] for k in y}}, int(s.kept[g][j])) for g, y in enumerate(SETS) for j in range(LINK)]
        claims = list(zip(s.f, map(int, sums))) * s.uses("claims on f") + total * s.uses("claim on the sum") + at * s.uses("claim on the point") + links * s.uses("claims on links")
        s.cx, s.at = s.e.check(s.i, H("vw", s.dg, s.seed), claims), "accept"
        return s.cx[0]

    @step("cx")
    def accept(s, cx):
        s.turn("accept")
        if not (s.cx[1] and s.e.calls[s.cx[0]] >= set(s.e.honest)) and not s.corrupt:
            s.failed, s.at = True, "accept"      # the pool ends by this mark alone
            raise Refused("the verdict of Check")
        s.ready, s.state = s.dg, s.state if s.uses("erasure keeps the blocks") else {}
        return True

    @step("block", "message")
    def score(s, block, message):
        s.need(block_state=block not in s.state)
        s.state[block], theta = message, {k: int(s.net.rng.integers(0, 1000)) for k in range(block * K, block * K + K)}
        s.net.theta.update({(s.i, k): t for k, t in theta.items()})
        s.sent.update({k: (s.coin[k] + t) % P for k, t in theta.items()})
        return {k: s.sent[k] for k in theta}

    def statement(s, message, j, k, score, share): return H("statement", message, s.ready if s.uses("digest in the statement") else 0, j, k, score, share)

    @step("k", "scores", "members?")
    def prove(s, k, scores, members=None):
        s.need(ready=s.ready is not None, not_ended=not s.over, block_state=isinstance(s.state.get(k // K), bytes), count=sorted(scores) == S)
        message, s.state[k // K] = s.state[k // K], "proved"
        s.need(own_score=scores[s.i] == s.sent[k])
        g = next(g for g, y in enumerate(SETS) if k in y)
        members = SETS[g] if members is None or s.keeps("link set formed") else members
        own = s.link(members, g, (s.coin, s.mu))
        s.calls[k // K], s.net.said[s.i, k // K] = (k, g, members, scores, message, own), (s.own[0], s.statement(message, s.i, k, s.sent[k], own))
        return own

    @step("block", "links", "scores?")
    def answer(s, block, links, scores=None):
        k, g, members, kept, message, own = s.calls[block]
        scores = kept if scores is None or s.keeps("scores kept") else scores
        s.need(not_ended=not s.over, block_state=s.state[k // K] == "proved")
        s.state[k // K], s.over = "done", True      # each refusal from here on ends the pool
        s.need(count=sorted(links) == S and all(len(x) == LINK for x in links.values()), own_share=links[s.i] == own, link_sum=[sum(x) % P for x in zip(*links.values())] == list(s.kept[g]))
        meets = lambda j, leaf: leaf is not None and s.link(members, g, leaf) == links[j] and (scores[j] - leaf[0][k] - s.net.theta[j, k]) % P == 0
        same = lambda j: j not in s.e.honest or s.net.said.get((j, block)) == (s.entries[j][0], s.statement(message, j, k, scores[j], links[j]))
        s.need(proofs=all(meets(j, s.net.leaves.get(s.entries[j][0])) and same(j) for j in [(s.i - d) % len(S) for d in range(1, s.net.t)]))
        s.over = False
        return H("label", message, s.ready if s.uses("digest in the label") else 0, k, scores, links if s.uses("shares in the label") else 0)


class Run:
    def __init__(r, net, bad=(2, 3), errors=None, until=None, t=4, **hook):
        net.leaves, net.said, net.theta, net.t = {}, {}, {}, t
        r.net, r.hook, r.log, r.good, r.until = net, hook, {}, [i for i in S if i not in bad], until
        r.e = Engine(net, r.good, errors or {})
        r.p = {i: Signer(net, i, r.e, i in bad) for i in S}
        r.lead, r.out = r.p[3], None
        try:
            r.go()
        except StopIteration:
            pass

    def all(r, name, handed=lambda i: {}, **m):
        out = r.log[name] = {i: getattr(r.p[i], name)(**r.hook.get(name, lambda r, i, m: m)(r, i, dict(m, **handed(i)))) for i in S}
        r.hook.get("after " + name, lambda r: None)(r)
        if name == r.until or any(out[i] is None for i in r.good):
            raise StopIteration
        return out

    def go(r):
        total = lambda o: sum(o.values()) % P
        echo = r.all("toss", entries=r.all("lists", sid=r.net.rng.bytes(32)))
        got = r.all("squares", lambda i: dict(tags={j: echo[j][1][i] for j in S if j != i}), secrets={j: echo[j][0] for j in S})
        while r.lead.at == "program":
            got = r.all("program", sums=total(got))
        got = r.all("points", sums=total(got))
        if "skip" not in r.hook:
            r.f = total(r.all("values", sums=total(got)))
            cx = r.all("check", sums=r.f)
            if "again" in r.hook:
                for p in r.p.values() if r.hook["again"] != "before the verdict" else ():
                    p.accept(cx=cx)
                if r.hook["again"] != "the verdict twice":
                    r.hook.pop("check")
                    cx = r.all("check", sums=r.f)
            r.all("accept", cx=cx)
        k = r.hook.get("k", 1)
        o = r.all("score", block=k // K, message=b"message")
        links = r.all("prove", k=k, scores={i: o[i][k] for i in S})
        if "second" in r.hook:
            other = r.all("score", block=1, message=b"message")
            other = r.all("prove", k=K, scores={i: other[i][K] for i in S})
            r.also = r.all("answer", block=1, links=other)
        r.out = r.all("answer", block=k // K, links=links), k

    def released(r): return r.out is not None and len({r.out[0][i] for i in r.good}) == 1

    def false(r):
        """A release whose opened sum, on the scores that an honest party kept at Prove, is not the true coin plus the true scores."""
        if not r.released():
            return False
        k, p = r.out[1], r.p[r.good[0]]
        bits = [int(r.e.a[r.e.place["s", k, i]] <= P // 2) for i in range(SQ)]
        true = lev.program.value(CHAIN, POINTS, next((i for i in range(CHAIN) if not bits[i]), CHAIN), sum(v << i for i, v in enumerate(bits[CHAIN:])))
        return (p.known[k][MQ] + sum(p.calls[k // K][3].values()) - true - sum(r.net.theta[i, k] for i in S)) % P != 0


def guesses(r, k):
    """For each choice of the signs of coin k, the values of its sources and masks that the opened values give."""
    p = r.lead
    forms, roots = coin(k, p.sq[k], p.known[k]), [root(x) for x in p.sq[k]]
    for signs in itertools.product((1, -1), repeat=SQ):
        v = {("s", k, i): x * y % P for i, (x, y) in enumerate(zip(signs, roots))}
        at = lambda x: 1 if x is None else v[x[1]] ** 2 if x[0] == "sq" else v["s", k, x[2]] * v["s", k, x[3]] if x[0] == "pr" else v[x]
        left = set(range(MQ))
        while left:
            for j in sorted(left):
                if all(x is None or x == ("m", k, j) or x[0] in ("s", "pr") or (x[1] if x[0] == "sq" else x) in v for x in forms[j]):
                    v["m", k, j] = (sum(c * at(x) for x, c in forms[j].items() if x != ("m", k, j)) - p.known[k][j]) % P
                    left.discard(j)
        yield v


def reads(r, equations, k=1):
    """The adversary holds equations on slots. It is handed the values of the other coins, and it wins if the equations leave under half of the signs of coin k, the true ones among them."""
    other = {v: r.e.a[x] for v, x in r.e.place.items() if v[0] == "z" or v[0] in "sm" and v[1] != k}
    equations = [(f, t) for f, t in equations if all(v is None or v[0] in "smz" for v, c in f.items() if c % P) and any(v and v[0] in "sm" and v[1] == k and c % P for v, c in f.items())]
    if not equations:
        return False
    fit = [v for v in guesses(r, k) if all((sum(c * (v[x] if x in v else other[x]) for x, c in f.items() if c % P) - t) % P == 0 for f, t in equations)]
    return 0 < len(fit) <= 2 ** (SQ - 1) and any(all(r.e.a[r.e.place[x]] == y for x, y in v.items()) for v in fit)


def mix(*parts):
    out = {}
    for c, f in parts:
        for v, x in f.items():
            out[v] = (out.get(v, 0) + c * x) % P
    return out


add = lambda at, by=1: lambda r, i, m: dict(m, sums=obj((x + by * (n == at % len(m["sums"]))) % P for n, x in enumerate(m["sums"])))
last = lambda k=1, by=1: add(k, by)
wins = lambda **h: lambda n: Run(n, **h).false()
inverse = lambda a: (lambda m: obj(solve(m, fold.base(1))))(obj(x for u in fold.UNIT for x in kmul(a, u)).reshape(DEG, DEG).T)


def solve(m, t):
    rows = [[int(x) for x in a] + [int(y)] for a, y in zip(m, t)]
    for i in range(len(rows)):
        j = next(j for j in range(i, len(rows)) if rows[j][i] % P)
        rows[i], rows[j] = rows[j], rows[i]
        rows[i] = [x * pow(rows[i][i], -1, P) % P for x in rows[i]]
        rows = [x if n == i else [(u - x[i] * w) % P for u, w in zip(x, rows[i])] for n, x in enumerate(rows)]
    return [x[-1] for x in rows]


def fitted(r, i, m):
    """The weights are known before the last openings. Six errors in the prime field cancel in the five coordinates of K."""
    w = fold.weights(r.lead.dg, len(COINS) * (SQ + MQ + 1))[0][SQ + MQ::SQ + MQ + 1]
    r.fit = [1] + solve(w[1:].T, -w[0]) if i == 0 else r.fit
    return dict(m, sums=obj((x + (r.fit[e] if e < len(COINS) else 0)) % P for e, x in enumerate(m["sums"])))


def shift(r, where, by):
    """Sums of points with the error by in K added at the point number where."""
    return lambda sums: obj((x + (by[n % DEG] if n // DEG == where else 0)) % P for n, x in enumerate(sums))


error = lambda r, k=1: r.lead.psi[k * (SQ + MQ + 1) + SQ + MQ]


def moved_sum(r, i, m): return dict(m, sums=shift(r, 1, error(r))(m["sums"]))


def fit_point(known):
    """A last opening is false. The points of h move by a polynomial that mends the sum and vanishes at the point, which the play knows ahead."""
    def move(r, i, m):
        at = known(r)
        big = fold.lagrange(range(2 * WIDTH), at)
        out = shift(r, 0, -kmul(kmul(error(r), big[1]), inverse(big[0])) % P if any(big[0]) else fold.base(0))(shift(r, 1, error(r))(m["sums"]))
        return dict(m, sums=out, **({"r": at} if known is named else {}))
    return move


named = lambda r: fold.base(WIDTH + 2)
seen = lambda r: fold.point(r.lead.first)


def moved_f(n):
    """The sum is mended at one point of h, and one value of f is fitted to e(r), which the play is handed in place of a guess."""
    def move(r, i, m):
        p = r.lead
        e, big = fold.lagrange(range(1, WIDTH + 1), p.r), fold.lagrange(range(2 * WIDTH), p.r)
        at = sum(e[s] * r.e.a[s * COLS] for s in range(WIDTH) if s * COLS in p.fold.name) % P
        return dict(m, sums=shift(r, 0, kmul(kmul(error(r), big[1]), inverse(at)))(m["sums"]))
    return wins(points=last(), values=moved_sum, check=move)(n)


def opened_f(n, **h):
    r = Run(n, until="values", **h)
    return all(v is not None for v in r.log["values"].values()) and reads(r, zip(r.p[0].f, sum(r.log["values"].values()) % P))


def two_bundles(n):
    r = Run(n, until="values")
    t, half = sum(r.log["values"].values()) % P, COLS * DEG
    f = [{("b", r.e.place[v]) if v[0] == "b" else v: c for v, c in x.items()} for x in r.p[0].f]
    return reads(r, [(mix((1, f[i]), (-1, f[half + i])), t[i] - t[half + i]) for i in range(half)])


def reads_h(r, *terms):
    """h at the points 1 to k is a known quadratic function of the slots of the coins. A term is a factor, a fold, its opened points and a point. The win is that of reads()."""
    part = lambda x, v, s: sum(w[0] * v[x.name[a]] * v[x.name[b]] for (a, b), w in x.g.items() if a // COLS % WIDTH == s - 1)
    other = {v: r.e.a[p] for v, p in r.e.place.items() if v[0] == "z" or v[0] in "sm" and v[1] != 1}
    fit = [v for v in guesses(r, 1) if sum(c * (part(x, {**other, **v}, s) - (sum(t.values()) % P)[DEG * s]) for c, x, t, s in terms) % P == 0]
    return 0 < len(fit) <= 2 ** (SQ - 1) and any(all(r.e.a[r.e.place[x]] == y for x, y in v.items()) for v in fit)


def opened_h(n, pair):
    r = Run(n, until="points")
    return reads_h(r, *[(c, r.p[0].fold, r.log["points"], s) for c, s in ((1, 1), (-pair, 2))])


def points_twice(n):
    """The reply to the last openings comes twice. The weights differ, and the masks of the points are the same."""
    r = Run(n, until="points")
    one, sums = r.p[0].fold, sum(r.log["program"].values()) % P
    again = {i: r.p[i].points(sums=sums) for i in S}
    return all(x is not None for x in again.values()) and reads_h(r, (1, one, r.log["points"], 1), (-1, r.p[0].fold, again, 1))


def second_try(n, again="before the verdict"):
    """A false value of f makes the Check fail and show e(r) in one slot number. The step runs again on the true values, before the messages of the first Check are handed on or after, and its Check passes.
    In the third form the messages of the first Check come twice, and the step does not run again."""
    r = Run(n, check=add(0), again=again)
    if not r.released():
        return False
    chi, claims, sums = r.e.shown[0]
    p, a, m = r.p[0], len(r.p[0].f), DEG
    true = [t - (i == 0) for i, (_, t) in enumerate(claims)]
    e = fold.lagrange(range(1, WIDTH + 1), p.r)
    found = [({p.fold.name[s * COLS]: -sum(chi[l][a + m + c] * e[s][c] for c in range(m)) % P for s in range(WIDTH) if s * COLS in p.fold.name}, (sums[l] - chi[l].dot(obj(true))) % P) for l in range(5)]
    return reads(r, found, p.fold.name[0][1])


def offset(n, **h):
    """Party 3 puts another share of the coin into its leaf, and scores on it."""
    def plant(r):
        r.lead.coin[1] = (r.lead.coin[1] + 500) % P
        r.first, r.log["lists"][3] = r.log["lists"][3], r.lead.entry()
    return wins(**{"after lists": plant}, **h)(n)


def picked(listed, bad=(1, 2, 3)):
    """The coordinator picks all secrets of Toss and reads the link weights from them and the list as it stands. Party 3 then fits its leaf, so that its share of the link stays.
    The cheaters commit to their picked secrets and tag them. For an honest party the commitment to the picked secret stands in the list of entries, or this secret opens nothing."""
    def play(n):
        x = {j: H("picked", j) for j in S}

        def plant(r):
            out, p = r.log["lists"], r.lead
            out.update({j: (out[j][0], H("secret", p.sid, j, x[j])) for j in S if listed or j in bad})
            for j in bad:
                r.p[j].secret = x[j]
            lw = words(H("seed", H("view", p.sid, (p.listed(out),)), x), "link 1", LINK)
            p.coin[1] = (p.coin[1] + 500) % P
            p.mu.update({(0, j): (p.mu[0, j] - 500 * lw[j]) % P for j in range(LINK)})
            out[3] = p.entry()
        return wins(bad=bad, **{"after lists": plant, "squares": lambda r, i, m: dict(m, secrets=x)})(n)
    return play


def offset_true(n):
    def mend(r, i, m):
        true = [r.e.value({("mu", 0, j): 1, **{("u", k): r.lead.lw[k][j] for k in SETS[0]}}) for j in range(LINK)]
        return dict(m, sums=obj(list(m["sums"][:len(COINS)]) + true + list(m["sums"][len(COINS) + LINK:])))
    return lambda **h: offset(n, points=mend, **h)


def two_nodes(n):
    """Party 0 is shown the node of the true leaf of party 3, and party 1 the node of the other leaf. The link is true."""
    return offset_true(n)(toss=lambda r, i, m: dict(entries={**m["entries"], 3: r.first}) if i == 0 else m)


def other_secret(n):
    """Party 3 sees the honest secrets and then tags another secret of its own. This is one try at weights that miss the other share, which passes with P^-4."""
    def swap(r): r.log["toss"][3] = H("another"), {j: r.lead.tag(3, j, H("another")) for j in S if j != 3}
    return offset(n, **{"after toss": swap})


def own_moved(n):
    """The link is true, and the share of party 0 is moved in the list so that the sum fits."""
    def move(r, i, m):
        gap = [(a - sum(x)) % P for a, x in zip(r.lead.kept[0], zip(*m["links"].values()))]
        return dict(m, links={**m["links"], 0: [(x + y) % P for x, y in zip(m["links"][0], gap)]})
    return offset_true(n)(bad=(1, 2, 3), answer=move)


def fifth_share(n):
    """The link is true, and the list has a share past the last signer, so that the sum fits."""
    def more(r, i, m): return dict(m, links={**m["links"], len(S): [(a - sum(x)) % P for a, x in zip(r.lead.kept[0], zip(*m["links"].values()))]})
    return offset_true(n)(answer=more)


def other_set(n):
    """A call names a part of the link set. The two shares of the link then show the share of another coin."""
    r = Run(n, until="prove", prove=lambda r, i, m: dict(m, members=[1]))
    got, p = r.log["prove"][0], r.p[0]
    ahead = r.log["program"][0][len(COINS):len(COINS) + LINK]
    return got is not None and (ahead[0] - got[0]) * pow(p.lw[0][0], -1, P) % P == p.coin[0]


def split(n):
    """No Check passes on unequal views, so the play is handed this state: party 1 holds another digest after the check."""
    def move(r):
        r.p[1].ready = H("another view")
    r = Run(n, bad=(3,), **{"after accept": move})
    return r.released()


def false_square(by):
    def move(r, i, m):
        if r.p[i].wait is not None:
            return m
        return dict(m, sums=obj(x * (by if e == SQ else 1) % P for e, x in enumerate(m["sums"])))
    return wins(program=move)


def moved_score(j, **h): return wins(**{"after score": lambda r: r.log["score"][j].update({1: (r.log["score"][j][1] + 500) % P})}, **h)


def false_masked(r, i, m):
    wait = list(r.p[i].wait or ())
    return add(wait.index((1, 0)))(r, i, m) if (1, 0) in wait else m


def rescored(n):
    """Prove reads a moved score of party 3, and Answer is handed the true list."""
    def move(r):
        r.true = {i: r.log["score"][i][1] for i in S}
        r.log["score"][3][1] = (r.log["score"][3][1] + 500) % P
    return wins(**{"after score": move, "answer": lambda r, i, m: dict(m, scores=r.true)})(n)


def two_lists(n):
    """Three of four are the threshold. Each honest party gets a list of shares that is false where it tests no proof."""
    def plant(r):
        r.p[1].coin[1] = (r.p[1].coin[1] + 500) % P
        r.log["lists"][1] = r.p[1].entry()

    def mend(r, i, m):
        true = [r.e.value({("mu", 0, j): 1, **{("u", k): r.lead.lw[k][j] for k in SETS[0]}}) for j in range(LINK)]
        return dict(m, sums=obj(list(m["sums"][:len(COINS)]) + true + list(m["sums"][len(COINS) + LINK:])))

    def move(r, i, m):
        at, gap = 1 if i == 0 else 3, [(a - sum(x)) % P for a, x in zip(r.lead.kept[0], zip(*m["links"].values()))]
        return dict(m, links={**m["links"], at: [(x + y) % P for x, y in zip(m["links"][at], gap)]})
    return wins(bad=(1, 3), t=3, **{"after lists": plant, "points": mend, "answer": move})(n)


def twice(n):
    """Block 0 is scored before the check and again after it, on one padded share."""
    first = {}
    r = Run(n, **{"after points": lambda r: first.update(o={i: r.p[i].score(block=0, message=b"one") for i in S}, t=dict(n.theta))})
    return r.released() and all((first["o"][i][1] - r.log["score"][i][1] - first["t"][i, 1] + n.theta[i, 1]) % P == 0 for i in r.good)


def one_mu(n):
    r = Run(n)
    p, l, (a,), (b,) = r.p[0], r.log["program"][0][len(COINS):].reshape(-1, LINK), SETS[1], SETS[3]
    return r.released() and solve([[p.lw[a][j], -p.lw[b][j]] for j in range(2)], (l[1] - l[3])[:2] % P) == [p.coin[a], p.coin[b]]


def again(n, opened, by):
    """Answer refuses a moved share of a link on block 0. Block 1 is proved before this refusal or after it, with the score of party 3 moved by the given amount. True if all honest parties answer there."""
    def prove(r):
        o = {i: r.p[i].score(block=1, message=b"other")[K] for i in S}
        r.other = {i: r.p[i].prove(k=K, scores={**o, 3: (o[3] + by) % P}) for i in S}
    move = lambda r, i, m: dict(m, links={**m["links"], 3: [(m["links"][3][0] + 1) % P, *m["links"][3][1:]]})
    r = Run(n, bad=(3,), answer=move, **{"after prove" if opened else "after answer": prove})
    if r.released() or any(v is None for v in r.other.values()):
        return False
    out = [r.p[i].answer(block=1, links=r.other) for i in r.good]
    return None not in out and len(set(out)) == 1


def false_product(kind):
    """An error on the square of a mask or on a cross of coin 1."""
    place = fold.layout(K, B, SET, WIDTH, COLS, UNITS, SQ, MQ)[0]
    a, b = (place["m", 1, 0],) * 2 if kind else (place["s", 1, UNITS[0][0]], place["s", 1, UNITS[0][1]])
    return wins(errors={(a // COLS, b // COLS): obj(i == a % COLS for i in range(COLS))})


late = lambda n: second_try(n, "after the verdict")

TABLE = [("last sums before the weights", "errors that are fitted to known weights pass", [wins(points=fitted)]),
         ("weights formed", "weights from a message pass a false last opening", [wins(points=lambda r, i, m: dict(last()(r, i, m), psi=obj([0] * (len(COINS) * (SQ + MQ + 1) * DEG)).reshape(-1, DEG)))]),
         ("weights on squares", "a false square of a source gives a false coin", [false_square(4)] * 3),
         ("weights on masked openings", "a false masked opening gives a false coin", [wins(program=false_masked)] * 3),
         ("weights on last openings", "a false last opening passes", [wins(points=last())]),
         ("a weight for each value", "errors on two coins cancel", [wins(points=lambda r, i, m: add(2, -1)(r, i, add(1)(r, i, m)))]),
         ("masks on points", "the points of h show signs", [lambda n: opened_h(n, 0)]),
         ("a mask for each point", "two points under one mask show signs", [lambda n: opened_h(n, 1)]),
         ("points before the point", "points that are fitted to a known point pass a false last opening", [wins(points=last(), values=fit_point(seen))]),
         ("point formed", "a point from a message does the same, or strips the spare from f", [wins(points=last(), values=fit_point(named)), lambda n: opened_f(n, values=lambda r, i, m: dict(m, r=fold.base(2)))]),
         ("spare in f", "the values of f show signs", [opened_f]),
         ("a spare for each bundle", "two bundles on one spare show signs", [two_bundles]),
         ("claims on f", "a fitted value of f passes a false last opening", [moved_f]),
         ("claim on the sum", "a false last opening passes", [wins(points=last())]),
         ("claim on the point", "an error on a square or a cross gives a false coin", [false_product(0), false_product(1)]),
         ("claim on the point", "a moved point of h passes a false last opening", [wins(points=last(), values=moved_sum)]),
         ("claims on links", "a false link passes another share in a leaf", [offset]),
         ("one check, order", "a failed Check shows signs, and a second one makes the pool ready", [second_try]),
         ("one check, order, a failed check ends the pool", "the same after the verdict of the first Check", [late]),
         ("order", "two rounds of points on one mask show signs", [points_twice]),
         ("ready", "a call before the check releases on a false coin", [wins(points=last(), skip=1)]),
         ("link sum", "another share in a leaf passes beside a true link", [lambda n: offset_true(n)()]),
         ("own share", "the same passes if the own share is moved", [own_moved]),
         ("proofs", "a moved score passes", [moved_score(3)]),
         ("own score", "a moved score of the one honest party passes", [moved_score(0, bad=(1, 2, 3))]),
         ("count", "a share or a score past the last signer moves the sum", [fifth_share, wins(prove=lambda r, i, m: dict(m, scores={**m["scores"], len(S): 500}))]),
         ("own secret, own entry, nodes in the digest", "a picked secret for the one honest party, with a listed commitment, passes another share in a leaf", [picked(1)]),
         ("own secret, secrets, nodes in the digest", "a picked secret that opens no commitment does the same", [picked(0)]),
         ("echo, own secret, own entry, nodes in the digest", "picked secrets for two honest parties do the same", [picked(1, (2, 3))]),
         ("link set formed", "a call on a part of a link set shows the share of another coin", [other_set]),
         ("a mask for each link set", "two sets on one mask show both shares", [one_mu]),
         ("erasure keeps the blocks", "a block scores twice on one share", [twice]),
         ("block state", "the same with no test of the state of the block", [twice]),
         ("scores kept", "a moved score passes on a list from the message of Answer", [rescored]),
         ("shares in the label", "two lists of shares pass another share in a leaf, with more signers than the threshold", [two_lists]),
         ("digest in the label, digest in the statement", "honest parties answer under one label on unequal digests", [split])]
IDLE = [("weights before the point", "the head of the weights in the digest", [wins(points=last(), values=moved_sum)]),
        ("C7", "C7, on a zero for a square", [false_square(0)]),
        ("one check", "the one call of Check", [second_try]),
        ("order", "the order of steps, on a second Check", [second_try]),
        ("a failed check ends the pool", "the end of the pool at a failed Check", [late, lambda n: second_try(n, "the verdict twice")]),
        ("not ended", "the end of the pool at a refused Answer", [lambda n: again(n, False, 500), lambda n: again(n, True, 500)]),
        ("own entry", "the own entry at Toss", [picked(1)]),
        ("own secret", "the own secret at Toss", [picked(0)]),
        ("echo", "the tags of the echo at Toss", [two_nodes]),
        ("secrets", "the test of secrets on their commitments, on one try", [other_secret]),
        ("nodes in the digest", "the nodes in the digest", [two_nodes]),
        ("digest in the label", "the digest in the label", [split]),
        ("digest in the statement", "the digest in the statement", [split])]
honest = lambda k, bad, t: lambda n: (lambda r: r.released() and not r.false())(Run(n, bad=bad, k=k, t=t))

two_open = lambda n: (lambda r: r.released() and not r.false() and len(set(r.also.values())) == 1)(Run(n, bad=(), second=1))

if __name__ == "__main__":
    bad = []
    check = lambda name, ok: (print("ok  " if ok else "FAIL", name, flush=True), bad.extend([] if ok else [name]))
    controls(check, TABLE, IDLE, [honest(k, b, t) for k in COINS for b, t in (((), 4), ((3,), 3), ((1, 2, 3), 4))] + [two_open])
    for rules, text, plays in TABLE:
        names = rules.split(", ")
        if len(names) > 1:
            check("with one of its %d rules kept no play works: %s" % (len(names), text), not any(p(Net(i, set(names) - {x})) for x in names for i, p in enumerate(plays)))
    for opened, rule in ((False, "prove"), (True, "answer")):
        n = Net(0)
        check("after a refused Answer a true call on the other block ends at %s, and it is answered with this rule dropped" % rule,
              not again(n, opened, 0) and n.refused[3:] == [(i, rule, "not ended") for i in range(3)] and again(Net(0, ["not ended"]), opened, 0))
    raise SystemExit(int(bool(bad)))
