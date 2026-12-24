"""Glaze on a ramp as messages between parties, with tests on each input and the rules V1 to V3 of proofs/glaze-variants.md.

Run: python3 glaze_ramp_inputs.py   (about four minutes)
A lying coordinator plays beside f cheaters in a row, at 3 of 5 and 5 of 7. Each move must show nothing under all rules, and the gain of its row with the test of this row dropped.
Three rows need a changed store or another build, which lie outside the model. Approvals and restarts come when the coordinator asks for them.
Ideal in the plays: the KEM, the signatures, the engine's check and the argument. A flag stands for a failed key check.
Values lie in a field of 32,003 elements, the comb has four points, the link two masks and the chain two bits.
The rank of the view decides what shows, so a gain that needs a search among small values counts only where a play makes this search.
Real: honest runs at full size make a key with no dealer and sign for a stock verifier. _glaze_inputs.py describes both kinds of values.
"""
import _glaze_inputs as base
from _glaze_inputs import *

SIZES, SEEN = (((3, 5), (2,)), ((5, 7), (2, 3))), set()


class Widths(Forms):
    """A piece reads the variance of its row."""

    def piece(a, seed, salt, m, row): return a.net.stream(seed, 1, row.get("program", "piece"), salt, m, row["v"])


class World(base.World):
    def __init__(n, seed=0, drop=(), real=False):
        super().__init__(seed, drop, real)
        n.alg = n.alg if real else Widths(n)


class Member(Pooler):
    """Whatever rule is dropped, an honest party refuses a step that reads a key which it does not hold, and it deals by Algorithm 1 of specs/moulin-majority.md."""

    def held(s, keys, j):
        s.must(j in keys)
        return keys.get(j, ZERO)

    def common(s, key, G):
        seeds = tuple(x for m, x in sorted(key["seeds"].items()) if set(G) <= set(holders(key["row"])[m]))
        s.must(seeds)
        return s.net.join(seeds, "group", G) if seeds else ZERO

    def tag(s, r, label, i, j, x):
        """The entry can leave the tags on the shares of links only."""
        return s.net.F(r["eng"][j if i == s.name else i], "echo", label, i, j, r["th"], s.net.enc(x) if label != "link" or s.forms("tag entry") else 0)

    def split(s, key, S):
        s.need(stored_kappa=S in key.get("kappa", (S,)))      # with this rule dropped, a party forms kappa at the join for a set that has none
        return super().split(key, S)

    def plan(s, r):
        D = r["D"] = r["S"] if s.forms("dealers") else r["D"]
        s.need(dealers_rise=rising(D))      # Form of the engine, on this list
        s.must(set(D) <= set(r["S"]))
        r["per"], r["wd"] = 2 * r["n"] + 3 + LINK, len(D) - r["row"]["f"]
        after = {i: [D[(D.index(i) + 1 + t) % len(D)] for t in range(r["deg"] + 1)] for i in D}
        s.must(r["wd"] > 0, s.name not in after.get(s.name, ()))
        r["deals"] = -(-r["per"] * r["count"] // max(r["wd"], s.corrupt))
        s.corrupt and r.get("rk", {}).setdefault(s.name, ZERO)      # a cheater that follows itself picks its point
        return after


def verdict(net, r, ideal=base.verdict):
    """The engine's check lists its coins and the values of its last test over the dealers. So it passes on any sums if cheaters deal beside too few honest dealers to fix a value at 0."""
    good = set(r["D"]) & net.good
    return ideal(net, r) or len(good) <= r["deg"] and len(good) < len(r["D"])


Group, base.verdict = functools.partial(Group, make=Member), verdict


def coins(net):
    """Names what the view fixes among exponentials and honest scores."""
    pools = {rid: c for rid, c in net.coins.items() if rid != "scores"}
    E = [sum(x[k, 0] for x in c.values()) for c in pools.values() for k in range(len(next(iter(c.values()))))]
    theta = [(i, t) for rid, _, i, t in set(net.coins.get("scores", ())) if rid in pools]
    less = lambda xs: [[x - y] for x, y in combinations(xs, 2)]
    kinds = (("exponentials", [[x] for x in E]), ("differences of exponentials", less(E)), ("scores", [[t] for _, t in theta]),
             ("differences of scores", [d for j in net.good for d in less([t for i, t in theta if i == j])]), ("relations between scores", [[t for _, t in theta]]))
    out = [name for name, groups in kinds if any(net.fixed(*groups))]
    return [x for x in out if x in ("exponentials", "scores") or not {"exponentials", "scores"} & set(out)] or ["a sum of both"]


def won(net):
    """An answer that a party sends again in the same bytes counts once."""
    sent = net.answers
    net.answers = list({(s.name, r["rid"], x["content"], k, label, z[0]): (s, r, x, k, label, z) for s, r, x, k, label, z in sent}.values())
    out, net.answers = base.won(net), sent
    return [x for x in out if x != "coin"] + (coins(net) if "coin" in out else [])


def both(body, *a, gain="release"):
    """The body judges its move, or it gives None and won() judges the view. A move that shows something must show this gain."""
    def play(size, C):
        def run(net):
            try:
                out = body(net, ROWS[size], C, *a)
            except Stop:
                out = None
            out = won(net) if out is None else out
            SEEN.update(out, ["NOT SEEN: " + gain] * bool(out and gain not in out))
            return out
        return run
    return [play(*x) for x in SIZES]


def born(net, row, C): return Group(net, row, C).generate()
def first(row): return range(1, row["T"] + 1)
def bare(x): return {a: y for a, y in x.items() if a != "pair"}
def up(pair, d): return pair[0] + d, pair[1]


def under(L, b, msg=b"m"):
    """An attempt under the window."""
    L.approve(msg)
    k = next((k for k, v in L.scored(b, msg).items() if 0 < (L.K.row["level"] - v) % P < P // 4), None)
    if k is None:
        raise Stop
    return k


def low(L, b):
    """The request to prove such an attempt lists a raised score at the place of a cheater."""
    return lift(L, under(L, b))


def lift(L, k):
    L.gap, c = L.K.row["level"] + 9 - L.v[k], L.bad()[0]
    L.hooks["prove"] = lambda L, m: [x["scores"].update({c: x["scores"][c] + L.gap}) for j, x in m.items() if j != c]
    return k


def course(L, msg=b"m"):
    for _ in L.sign(msg):
        return


def repeat(K, S, tries, move, **a):
    """New pools until the move has worked."""
    for t in range(tries):
        old = len(K.net.answers)
        try:
            move(Pool(K, S, **a))
        except Stop:
            pass
        if (t < 2 or len(K.net.answers) > old) and won(K.net):
            return


def answered(net, row, C, how):
    """The request to answer on an attempt under the window."""
    c, h = C[0], 1

    def hook(L, m):
        for j, x in m.items():
            raised = lambda i: x["pairs"].update({i: up(L.pairs[i], L.gap)})
            if how in ("proof", "replies", "verifiers", "order", "roots"):
                raised(c)
            if how == "replies":
                x["replies"].pop(c, None)
            if how == "verifiers":
                x.update(f=row["f"] - 1, replies={i: bare(L.pr[i]) for i in L.before(j, row["f"] - 1)})
            if how == "order":
                order = list(C) + [i for i in L.good() if i != j] + [j] if j not in C else L.S
                x.update(order=order, replies={i: bare(L.pr[i]) for i in L.before(j, order=order)})
            if how == "roots":
                r, n = L.mine(c), net
                said = r["said"][L.k] + np.array([L.gap] + [-t * L.gap for t in r["lam"]], object)
                tree = list(r["tree"])
                tree[L.B + L.k] = n.hash("leaf", r["rid"], c, *divmod(L.k, r["K"]), r["g"][L.k], said, ZERO)
                x.update(roots={c: H("root", tree)})
                if c in x["replies"]:
                    x["replies"][c] = L.p[c].proof(dict(r, tree=tree), r["blocks"][L.b], L.k, x["pairs"][c], L.B + L.k)
            if how == "pairs":
                x["pairs"][99] = (Lin(L.gap), [Lin()] * LINK)
            if how == "own":
                raised(h)
            if how == "list":
                raised(next(i for i in L.S if i != j and i not in x["replies"]))
    repeat(born(net, row, C), first(row), 8, lambda L: L.call(0, low(L.make(), 0)), answer=hook)


def alone(net, row, C):
    """No party is corrupt. Each party gets a list that is false in a pair which it does not check."""
    def move(L):
        k = under(L.make(), 0)
        gap, unread = row["level"] + 9 - L.v[k], {j: next(i for i in L.S if i != j and i not in L.before(j)) for j in L.S}
        L.hooks["prove"] = lambda L, m: [x["scores"].update({unread[j]: x["scores"][unread[j]] + gap}) for j, x in m.items()]
        L.hooks["answer"] = lambda L, m: [x["pairs"].update({unread[j]: up(L.pairs[unread[j]], gap)}) for j, x in m.items()]
        L.call(0, k)
    repeat(born(net, row, ()), first(row), 8, move)


def placed(net, row, C):
    """A cheater fills its tree with leaves for one attempt and picks the best after the toss."""
    K, c = born(net, row, C), C[0]
    K.p[c].lie["leaves"] = True

    def move(L):
        L.make().approve(b"m")
        v, r = L.scored(0, b"m")[0], L.mine(c)
        s = [net.alg.score(r["toss"], c, 0, g, r["blocks"][0]["c"][0]) for g in r["g"]]
        best = s.index(max(s))
        if not inside(row, v) and inside(row, v + s[best] - s[0]):
            def hook(L, m):
                pair = up(L.pairs[c], s[best] - s[0])
                for x in m.values():
                    x["pairs"][c] = pair
                    c in x["replies"] and x["replies"].update({c: K.p[c].proof(r, r["blocks"][0], 0, pair, L.B + best)})
            L.hooks["answer"] = hook
            L.call(0, lift(L, 0))
    repeat(K, first(row), 60, move, B=3)


def twice(net, row, C, how):
    L = Pool(born(net, row, C), first(row)).make()
    L.approve(b"m")
    L.scored(0, b"m")
    if how == "content":
        L.sums = {k: (x + 1) % 1024 for k, x in L.sums.items()}
        L.rescored(0, b"m")
    if how == "proof":
        for k in (0, 1):
            lift(L, k)
            L.turn("prove", lambda j: dict(b=0, k=k, scores={i: x[k] for i, x in L.o.items()}))


def again(net, row, C, how):
    """A true release, and then a second request to answer: the same one, or a list that differs where the receiver does not verify."""
    def move(L):
        for b, k, _ in L.make().sign(b"m"):
            old, d = L.seen["answer"], 1 if inside(row, L.v[k] + 1) else -1
            other = lambda j: {i: up(x, d * (i == next(u for u in L.S if u != j and u not in L.before(j)))) for i, x in old[j]["pairs"].items()}
            for j in L.good():
                z = net.show(L.p[j].answer(**old[j] | (dict(pairs=other(j)) if how == "list" else {})))
                SEEN.add("a second answer left" if z is not None else "refused")
            return
    repeat(born(net, row, C), first(row), 6, move)


def apart(net, row, C, how):
    """Honest signers on two contents, or on two attempts, are asked to answer."""
    L = Pool(born(net, row, C), first(row)).make()
    h = L.good()[0]
    L.approve(b"m"), L.approve(b"n")
    if how == "content":
        L.hooks["reveal"] = lambda L, m: m[h].update(msg=b"n")
    L.scored(0, b"m")
    ks = {j: int(how == "attempt" and j == h) for j in L.S}
    fill = lambda j: {i: x[ks[j]] + (row["level"] + 9 - L.v[ks[j]]) * (i == C[0] != j) for i, x in L.o.items()}
    pr = L.turn("prove", lambda j: dict(b=0, k=ks[j], scores=fill(j)))
    for j in L.S:
        net.show(L.p[j].answer(run=L.run[j], b=0, pairs={i: x["pair"] for i, x in pr.items()}, replies={i: bare(pr[i]) for i in L.before(j)}))


def unasked(net, row, C, how):
    """A release on a message that was approved for nothing, for another key or for another set."""
    K = born(net, row, C)
    old = K.kid
    how == "key" and K.generate()

    def move(L):
        L.approve = lambda msg: [p.approve(old, L.S if how == "key" else range(2, row["T"] + 2), msg) for p in K.p.values() if how != "none"]
        course(L.make())
    repeat(K, first(row), 12, move)


def shown(L):
    """Scores on all blocks and one proof for each block."""
    L.approve(b"m")
    for b in range(L.B):
        k = lift(L, next(iter(L.scored(b, b"m"))))
        L.turn("prove", lambda j: dict(b=b, k=k, scores={i: x[k] for i, x in L.o.items()}))


def tasked(net, row, C, how):
    K, S = born(net, row, C), first(row)
    task = dict(degree=dict(deg=0), dealers=dict(dealers=tuple(sorted((C * row["T"])[:row["T"]]))), cheaters=dict(dealers=C), one=dict(dealers=(1, *C)), chain=dict(n=1), far=dict(far=row["level"] + 900), size=dict(K=1), kind=dict(kind="batch"),
                keys=dict(keys={j: dict.fromkeys(S, ZERO) for j in S})).get(how, {})
    net.tell(ZERO)
    if how == "set":      # one party more
        S = range(1, row["T"] + 2)
    if how == "ghosts":      # f numbers that are no parties of the key stand in for honest signers
        ghosts = range(row["N"] + 1, row["N"] + 1 + row["f"])
        S = [1, *C, *ghosts]
        for g in ghosts:
            K.p[g] = Member(net, g, True)
            K.p[g].keys = {K.kid: dict(K.p[C[0]].keys[K.kid], engine={}, seeds={0: ZERO})}

    def sums(L, m):
        """If the cheaters dealt all values, they know all points and return the true sums."""
        rel = {j: L.p[j].runs[L.run[j]]["rel"] for j in L.S}
        forms = [y for x in rel.values() for t in x for y in t if y is not None]
        if how in ("dealers", "cheaters") and all(net.fixed(*([y] for y in forms))):
            value = lambda t, u: at({j: net.val(x[t][u] or 0) for j, x in rel.items()}, 0)
            [x.update(sums=[(value(t, 0) * value(t, 1) + value(t, 2)) % P for t in range(len(x["sums"]))]) for x in m.values()]
    repeat(K, S, 3 if how in ("dealers", "cheaters") else 48 if how == "chain" else 16, lambda L: course(L.make()), task=task, sums=sums)


def fewer(net, row, C):
    """The task names f + 2 dealers. The terms of the honest dealers show each source up to two values. The coordinator guesses one, returns the sums that are true on its guesses,
    and moves the last sum so that the exponential lies in the middle of the window. Only a release on this value counts, since a false guess meets the window of the small field too."""
    K, n, goal = born(net, row, C), row["n"], row["level"] + WIDE // 2
    start = len(net.forms)

    def sums(L, m):
        mine = {c: L.mine(c) for c in C}
        r = mine[C[0]]
        good, t = [j for j in r["D"] if j not in C], r["round"]
        w = dict(zip(r["D"], weights(r["D"])))
        seen = sum(L.out[j]["terms"] for j in good) + sum(L.p[c].zero(x, x["rk"], r["D"], len(r["rel"]), "reveal", len(x["log"])) for c, x in mine.items())
        share = lambda i, u, x, j: at({0: x} | {c: net.val(y["rel"][i][u] or 0) for c, y in mine.items()}, j)      # the share of j, if the value is x
        term = lambda i, x, y, z: sum(w[j] * (share(i, 0, x, j) * share(i, 1, y, j) + share(i, 2, z, j)) for j in good) - net.val(seen[i])
        if t == 0:
            roots = []
            for i in range(len(seen)):
                c0, c1, c2 = coefficients({x: term(i, x, x, 0) % P for x in range(3)})
                roots.append((int(net.rng.choice((1, -1))) * pow(c1 * c1 - 4 * c0 * c2, (P + 1) // 4, P) - c1) * inv(2 * c2) % P)
            L.signs = np.array([1 if x < P - x else -1 for x in roots], object).reshape(r["count"], -1)
            L.bits, out = (L.signs + 1) // 2, [x * x % P for x in roots]
            L.link = L.bits[:, n - 1] * (1 + r["far"] * inv(LN2) - n) % P
        elif "keep" not in r:
            pairs = list(zip(L.bits[:, n], L.bits[:, n + 1])) * (t == 1) + list(zip(L.bits[:, n - 1 - t], 1 + L.link))
            out = [(x * y - term(i, x, y, 0)) % P for i, (x, y) in enumerate(pairs)]
            L.link = L.bits[:, n - 1 - t] * (1 + L.link) % P
        else:
            L.guess = [exponential(x, n, r["far"]) for x in L.signs]
            out = [(goal - e - term(i, 0, 0, 0)) % P for i, e in enumerate(L.guess)]
        [x.update(sums=out) for x in m.values()]

    for _ in range(40):
        L = Pool(K, first(row), task=dict(dealers=tuple(first(row))[:row["f"] + 2]), sums=sums)
        try:
            L.make().approve(b"m")
            for b in range(L.B):
                k = next((k for k, v in L.scored(b, b"m").items() if abs(v - goal) <= row["T"] * REACH and not inside(row, v - goal + L.guess[k])), None)
                net.answers.clear()
                if k is not None and L.call(b, k) and at({j: net.val(L.mine(j)["E"][k]) for j in L.good()}, 0) % P == goal:
                    return [x for x in won(net) if x == "release"]
        except Stop:
            pass
        del net.forms[start:]
        net.coins.clear()
    return []


def replayed(net, row, C, how):
    """A second toss on the same coins, by the nonces of the first run, or by parties that start again from stores that were written at List."""
    K = born(net, row, C)
    L = Pool(K, first(row))
    out = L.engine()
    stores = {j: p.save() for j, p in K.p.items()}
    mine = {c: dict(L.mine(c)) for c in C}
    L.rest(out)
    if how == "nonce":
        Pool(K, first(row), nonces=lambda M, m: [x.update(nonces=L.run) for x in m.values()]).make()
        return
    for j, p in K.p.items():
        p.restart(), p.load(stores[j])
    for c in C:
        K.p[c].runs = {L.run[c]: mine[c]}
        out[c] = K.p[c].echo(mine[c], "list", K.p[c].leaves(mine[c]))
    L.rest(out)


def shifted(net, row, C):
    """The coordinator raises the sum that ties each exponential to its mask."""
    def hook(L, m):
        if L.mine(C[0])["round"] == max(row["n"] - 1, 1) + 1:
            [x.update(sums=[(z + 2 * LN2) % P for z in x["sums"]]) for x in m.values()]
    repeat(born(net, row, C), first(row), 12, lambda L: course(L.make()), sums=hook)


def ahead(net, row, C):
    """One party goes past the commit point while another has not passed the check."""
    L = Pool(born(net, row, C), first(row))
    L.hooks["checked"] = lambda L, m: m.pop(L.good()[1])
    L.hooks["committed"] = lambda L, m: m.pop(L.good()[1])
    out = L.engine()
    L.turn("listed", lambda j: dict(entries={i: out.get(i, out[C[0]])["entry"] for i in L.S}, tags=L.tags(out, j)), list(out))


def padded(net, row, C, count):
    K = born(net, row, C)
    for _ in range(count):
        shown(Pool(K, first(row)).make())


def forked(net, row, C):
    """A cheater shows its commitment in two forms."""
    L, c, other = Pool(born(net, row, C), first(row)), C[0], bytes(31) + b"1"
    h = L.good()[0]

    def listed(L, m):
        m[h]["entries"] = dict(m[h]["entries"]) | {c: (m[h]["entries"][c][0], net.hash("toss", L.mine(c)["rid"], c, other))}
        m[h]["tags"][c] = L.retag("list", c, h, m[h]["entries"][c])
        L.th = H("th", L.mine(c)["th"], m[h]["entries"])

    def tossed(L, m):
        m[h]["entries"] = dict(m[h]["entries"]) | {c: other}
        m[h]["tags"].update({i: L.retag("toss", i, h, m[h]["entries"][i], L.th) for i in C})
    L.hooks.update(listed=listed, tossed=tossed)
    L.make()


def chosen(net, row, C, how):
    """The coordinator picks the toss, by a late secret of a cheater or by commitments of its own at honest places. The pick reads the challenge 1, so it does not raise the true score."""
    K, c = born(net, row, C), C[0]

    def best(L, entries, secrets):
        r = L.mine(c)
        top = lambda x: net.alg.score(H("seed", K.kid, r["rid"], entries(x), secrets(x)), c, 0, r["g"][0], 1)
        return max((bytes([t]) * 32 for t in range(64)), key=top)

    def listed(L, m):
        if how == "own":
            rid, e = L.mine(c)["rid"], m[c]["entries"]
            entries = lambda x: {j: (y[0], net.hash("toss", rid, j, x)) if j not in C else y for j, y in e.items()}
            L.x = best(L, entries, lambda x: {j: L.mine(j)["secret"] if j in C else x for j in L.S})
            [y.update(entries=entries(L.x)) for y in m.values()]

    def tossed(L, m):
        e = m[c]["entries"]
        e = {j: y if j in C else L.x for j, y in e.items()} if how == "own" else e | {c: best(L, lambda x: L.mine(c)["list"], lambda x: e | {c: x})}
        for j, y in m.items():
            y["entries"] = e
            j != c and y["tags"].update({c: L.retag("toss", c, j, e[c])})
    repeat(K, first(row), 12, lambda L: course(L.make()), listed=listed, tossed=tossed)


def false(net, row, C, how):
    """A cheater commits to a raised share of each exponential, and the links are moved to fit."""
    K, c, f, d = born(net, row, C), C[0], row["f"], 2 * LN2
    K.p[c].lie["share"] = d
    zero = lambda xs, x: int(np.prod([(1 - x * inv(y)) % P for y in xs], dtype=object)) % P      # 1 at 0 and 0 on xs

    def move(L, x):
        lam, n = L.mine(c)["lam"], L.vec[c]["vector"].shape[0]
        flat = ([d * t % P for t in lam] * L.mine(c)["count"] + [0] * f)[:n * (f + 1)]
        return np.array([sum(v * pow(x, t, P) for t, v in enumerate(flat[g * (f + 1):(g + 1) * (f + 1)])) % P for g in range(n)], object)

    def linked(L, m):
        for j, x in m.items():
            by = {"fit link": lambda i: inv(weights(L.S)[L.S.index(c)]) * (i == c), "auth link": lambda i: zero([j], i), "own share": lambda i: zero([h for h in L.good() if h != j][:f], i)}.get(how if j not in C else "auth link")
            if by and how in ("fit link", "auth link", "own share"):
                x["shares"] = {i: y + by(i) * move(L, j) for i, y in x["shares"].items()} if j not in C else {i: y + move(L, j) for i, y in x["shares"].items()}
                x["tags"].update({i: L.retag("link", i, j, x["shares"][i]) for i in C if i != j})
                j in C and L.mine(j).update(kept=x["shares"][j])

    def ready(L, m):
        lam = L.mine(c)["lam"]
        for j, x in m.items():
            keep = {"fit values": 1, "auth values": j, "own values": next(h for h in L.good() if h != j)}.get(how)
            if how == "values":
                x["entries"] = {i: [(v + w) % P for v, w in zip(y, move(L, i))] for i, y in x["entries"].items()}
            elif keep:      # the first group holds the link of attempt 0, and its last coefficient makes the move vanish at one place
                co = [d * t % P for t in lam][:f]
                co.append(-sum(v * pow(keep, t, P) for t, v in enumerate(co)) * inv(pow(keep, f, P)) % P)
                touch = lambda i: i in C if how == "fit values" else True
                x["entries"] = {i: [(y[0] + touch(i) * sum(v * pow(i, t, P) for t, v in enumerate(co))) % P] + y[1:] for i, y in x["entries"].items()}
            x["tags"].update({i: L.retag("values", i, j, x["entries"][i]) for i in C if i != j})

    def go(L):
        L.make().approve(b"m")
        for b in range(L.B):
            for k, v in L.scored(b, b"m").items():
                if inside(row, v) and not inside(row, v - d) and (k == 0 or how not in ("fit values", "auth values", "own values")):
                    return L.call(b, k)
    repeat(K, first(row), 25, go, linked=linked, ready=ready)


def named(net, row, C, change):
    """The description names numbers of its own."""
    row = row | change
    repeat(born(net, row, C), first(row), 12, lambda L: course(L.make()))


def unchecked(net, row, C, last):
    """The key check fails at one honest party, and a set without this party is asked to sign."""
    K = Group(net, row, C)
    K.p[row["N"]].lie["fails"] = True
    repeat(K.generate(last), first(row), 12, lambda L: course(L.make()))


def written(net, row, C, how):
    """The stores of the honest signers come back changed (outside the model)."""
    K = born(net, row, C)
    net.tell(ZERO)
    for p in K.p.values():
        store = wire(p.save())
        key = store["keys"][K.kid]
        if how == "engine":
            key["engine"] = dict.fromkeys(key["engine"], ZERO)
        if how == "kappa" and p.name == 1:
            key["kappa"] = dict.fromkeys(key["kappa"], ZERO)
        if how == "seeds":
            key["seeds"] = dict.fromkeys(key["seeds"], ZERO)
        p.restart(), p.load(store)
    repeat(K, first(row), 12, lambda L: course(L.make()))


def planted(net, row, C, how):
    """An outsider takes a key that only cheaters signed, or a key on numbers that the description names."""
    K = Group(net, row | (dict(v=0.001) if how == "row" else {}), C)
    if how == "row":
        K.generate()
        return Outsider(net, 0).take(row=K.row, keys=K.keys, record=K.record, cert=K.cert) and ["taken"]
    record = (ZERO, ZERO, ZERO, [Lin(7)])
    kid = net.hash("kid", H("description", row, K.keys), *record)
    return Outsider(net, 0).take(row=row, keys=K.keys, record=record, cert=[net.sign(p.sk, kid, 8, j, b"") if p.corrupt else ZERO for j, p in K.p.items()]) and ["taken"]


def rebuilt(net, row, C):
    """The stores load under a build that holds other numbers for this size (outside the model). The view is judged under this build."""
    K, size = born(net, row, C), (row["T"], row["N"])
    stores = {j: p.save() for j, p in K.p.items()}
    K.row = ROWS[size] = row | (dict(beta=(70000, 50000)) if row["size"] else dict(v=0.3))
    try:
        [(p.restart(), p.load(stores[j])) for j, p in K.p.items()]
        repeat(K, first(row), 12, lambda L: course(L.make()))
        return won(net)
    finally:
        ROWS[size] = row


def redrawn(net, row, C):
    """One honest party loads its store under the same numbers and another program for pieces (outside the model)."""
    K = born(net, row, C)
    p = K.p[1]
    store, p.patch = p.save(), dict(program="another draw")
    p.restart(), p.load(store)
    repeat(K, first(row), 12, lambda L: course(L.make()))


def guessed(net, row, C, how):
    """The mask of the last relation has two candidates: a product of bits less an earlier sum, or a root of an opened square."""
    seen = []
    L = Pool(born(net, row, C), first(row), sums=lambda L, m: seen.append(m[1]["sums"])).make()
    r = L.mine(C[0])
    mask = lambda k: (-seen[1][k], 1 - seen[1][k]) if how == "mask" else [t * pow(seen[0][k * (row["n"] + 2)], (P + 1) // 4, P) for t in (1, -1)]
    return ["two candidates"] * all(net.true[r["rid"], k] in [(seen[-1][k] + x) % P for x in mask(k)] for k in range(r["count"]))


def numbered(net, row, C):
    """The task names a lower level, and the coordinator calls an attempt between the two levels."""
    K, lower = born(net, row, C), row | dict(level=row["level"] - LN2)

    def move(L):
        L.make().approve(b"m")
        for b in range(L.B):
            for k, v in L.scored(b, b"m").items():
                if inside(lower, v) and v < row["level"]:
                    return L.call(b, k)
    repeat(K, first(row), 12, move, task=dict(level=lower["level"]))


def second(net, row, C):
    """A second run certifies another key, and the honest parties start again."""
    K = born(net, row, C)
    old = K.kid
    for p in (p for p in K.generate().p.values() if not p.corrupt):
        store = p.save()
        p.restart(), p.load(store)
    K.kid = old
    try:
        Pool(K, first(row)).make()
    except Stop:
        return ["lost"]


def birthday(net, row, C):
    """A cheater sends the last nonce of two runs, and looks for names that meet on two bytes."""
    K, c = born(net, row, C), C[0]
    A, B = Pool(K, first(row)), Pool(K, first(row))
    word = lambda t: t.to_bytes(32, "little")
    name = lambda L, t: H("rid", L.mine(c)["task"], L.run | {c: word(t)})[:2]
    A.open(), B.open()
    seen = {name(A, t): t for t in range(700)}
    tb = next(t for t in range(10 ** 5) if name(B, t) in seen)
    for L, t in ((A, seen[name(B, tb)]), (B, tb)):
        L.hooks["nonces"] = lambda L, m: [x.update(nonces=x["nonces"] | {c: word(t)}) for x in m.values()]
        shown(L.rest(L.engine(False)))


def unlisted(net, row, C):
    """One cheater proves its true score. Each request to prove is true where its receiver verifies, and the score list is raised at the cheater."""
    K, c = born(net, row, C[:1]), C[0]

    def move(L):
        k = low(L.make(), 0)
        L.hooks["prove"] = lambda L, m: [x["scores"].update({i: x["scores"][i] + L.gap}) for j, x in m.items() if j != c for i in [next(i for i in L.S if i != j and i not in L.before(j))]]
        L.hooks["answer"] = lambda L, m: [x["pairs"].update({c: up(L.pairs[c], L.gap)}) for x in m.values()]
        L.call(0, k)
    repeat(K, first(row), 8, move)


def free(net, row, C, how):
    """A value that the tables read as free is changed. Gives True if the run went on and the view shows nothing."""
    def dealt(L, m):      # a shift by a polynomial of degree f, which the cheaters follow; at 3 of 5 no dealt value travels
        for d in L.good():
            delta = {j: int(net.rng.integers(1, P)) * (d in m[j]["parts"]) for j in L.good()}
            [m[j]["parts"].update({d: m[j]["parts"][d] + v}) for j, v in delta.items() if v]
            [L.p[c].lie.setdefault("shift", {}).update({d: at(delta, c) % P}) for c in C]
    def nonces(L, m): [x.update(nonces=x["nonces"] | dict.fromkeys(C, ZERO)) for x in m.values()]
    def reveal(L, m): [x.update(sums={k: (y + 3) % 1024 for k, y in x["sums"].items()}) for x in m.values()]
    L = Pool(born(net, row, C), first(row), **{how: locals()[how]})
    try:
        shown(L.make())
    except Stop:
        return False
    return not won(net)


def scaled(net, row, C):
    """All sums of the engine come back times 4. Gives the tests that refused, and the count of exponentials of this run that the view fixes."""
    L = Pool(born(net, row, C), first(row), sums=lambda L, m: [x.update(sums=[z * 4 % P for z in x["sums"]]) for x in m.values()])
    try:
        L.make()
    except Stop:
        pass
    E = at({j: L.p[j].runs[L.run[j]]["E"] for j in L.good()[:row["f"] + 1]}, 0)
    return {r for _, _, r in net.refused}, net.fixed(list(E))[0]


def honest(net, row, C, restart):
    """Eight pools, on two sets in turn, give two or more releases in all, also after restarts, and the view shows nothing more."""
    K, done = born(net, row, C), 0
    Outsider(net, 0).take(row=row, keys=K.keys, record=K.record, cert=K.cert)
    for S in (first(row), range(row["N"] - row["T"] + 1, row["N"] + 1)) * 4:
        for p in K.p.values() if restart else ():
            store = p.save()
            p.restart(), p.load(store)
        done += len(list(Pool(K, S).make().sign(b"m")))
    return done >= 2 and not net.refused and not won(net)


EX, REL = "exponentials", "relations between scores"
TABLE = (
    ("row", "a row of the build: the exponentials show at f = 0, and a narrow key signs or is taken", both(named, dict(f=0), gain=EX) + both(named, dict(v=0.001)) + both(planted, "row", gain="taken")),
    ("key check", "the key check: a key signs that failed at an honest party", both(unchecked, True)),
    ("certified", "all N signatures before a pool: the same", both(unchecked, False)),
    ("tag", "the tag of the store, on a changed store: the exponentials show, or a release is untested", both(written, "engine", gain=EX) + both(written, "kappa") + both(written, "seeds")),
    ("row again", "the row at a load, under another build: a release on rests that no check read", both(rebuilt)),
    ("programs named", "the programs in the digest: the same", both(redrawn)),
    ("one store each", "one store for each key: a live key is lost", both(second, gain="lost")),
    ("memory only", "no pool in the store: a second toss shows the exponentials", both(replayed, "store", gain=EX)),
    ("all sign", "an outsider counts N signatures: it takes a planted key", both(planted, "cert", gain="taken")),
    ("set, stored kappa", "a set of T parties of the key, and its stored kappa: T + 1 parties release", both(tasked, "set")),
    ("degree", "the degree from the row: the exponentials show", both(tasked, "degree", gain=EX)),
    ("dealers, dealers rise", "the dealers from the set, and Form on their list, against a list that repeats the cheaters: the same", both(tasked, "dealers", gain=EX)),
    ("engine keys", "the keys of the engine from the record: the same", both(tasked, "keys", gain=EX)),
    ("dealers", "the dealers from the set, against f + 2 dealers: a release on an exponential that the coordinator set", both(fewer)),
    ("chain", "the chain from the row: a release on other coins", both(tasked, "chain")),
    ("far", "far from the row: an untested release", both(tasked, "far")),
    ("numbers", "the level from the row: the same", both(numbered)),
    ("a mask", "a mask on the last relation: the exponentials show", both(padded, 1, gain=EX)),
    ("new mask", "no mask of an earlier relation: each shows up to two candidates", both(guessed, "mask", gain="two candidates")),
    ("no source", "no source as a mask: the same", both(guessed, "source", gain="two candidates")),
    ("mu unread", "no relation reads the masks of the link: the exponentials show", both(padded, 1, gain=EX)),
    ("mu link", "a mask of the link serves one entry: the same", both(padded, 1, gain=EX)),
    ("mu attempt", "and one attempt: their differences show", both(padded, 1, gain="differences of exponentials")),
    ("own nonce", "the own nonce: a second toss shows the exponentials", both(replayed, "nonce", gain=EX)),
    ("whole name", "the whole name of the run in the label of a pad: names meet, and linear relations between honest scores show", both(birthday, gain=REL)),
    ("own bytes", "bytes of its own for the list: the scores show", both(padded, 1, gain="scores")),
    ("check", "the engine's check: an untested release", both(shifted)),
    ("pads", "pads: linear relations between honest scores show", both(padded, 1, gain=REL)),
    ("five pads", "pads on the masks too: the same", both(padded, 1, gain=REL)),
    ("pad value", "the value in the label of a pad: the same", both(padded, 1, gain=REL)),
    ("pad attempt", "the attempt in this label: the same", both(padded, 1, gain=REL)),
    ("pad run", "the run in this label: the same", both(padded, 2, gain=REL)),
    ("auth toss", "tags on the openings of the toss: two tosses show the exponentials", both(forked, gain=EX)),
    ("opens", "each secret opens its commitment: a release on a chosen toss", both(chosen, "late")),
    ("own list, auth list, own toss, auth toss", "own entries and tags in list and toss: the same", both(chosen, "own")),
    ("own share", "the own share of a link from memory: an untested release", both(false, "own share")),
    ("auth link", "tags on the shares of links: the same", both(false, "auth link")),
    ("tag entry", "the entry in these tags: the same", both(false, "auth link")),
    ("fit link", "the fit of these shares: the same", both(false, "fit link")),
    ("fit values", "the fit of the values: the same", both(false, "fit values")),
    ("own values, auth values", "own entry and tags on the values: the same", both(false, "values")),
    ("auth values, label pool", "tags on the values, and the pool in the label: the same", both(false, "auth values")),
    ("approved", "an approval: a release with none", both(unasked, "none")),
    ("approved key", "for this key: the same", both(unasked, "key")),
    ("approved set", "for this set: the same", both(unasked, "set")),
    ("one content", "one content for a block: a difference of scores shows", both(twice, "content", gain="differences of scores")),
    ("one proof", "one proof for a block: the same", both(twice, "proof", gain="differences of scores")),
    ("pairs", "one pair for each member: an untested release", both(answered, "pairs")),
    ("own pair", "the own pair: the same", both(answered, "own")),
    ("link sum", "the sum of the link: the same", both(false, "none")),
    ("window", "the window at Answer: the same", both(answered, "window")),
    ("replies", "one reply for each of the f members: the same", both(answered, "replies")),
    ("verifiers", "f from the row: the same", both(answered, "verifiers")),
    ("order", "the order from the set: the same", both(answered, "order")),
    ("roots", "roots from the list: the same", both(answered, "roots")),
    ("places", "places from the attempt: the same", both(placed)),
    ("proof", "the proof: the same", both(answered, "proof")),
    ("listed pair", "the proof on the listed pair: the same", both(unlisted)),
    ("label list", "the score list in the label: the same", both(answered, "list")),
    ("label list", "the same with no corrupt party", both(alone)))
IDLE = (
    ("kind", "the kind of the task", both(tasked, "kind")), ("block size", "the size of a block from the row", both(tasked, "size")),
    ("set", "the test of the set", both(tasked, "set")), ("stored kappa", "the stored kappa of the set", both(tasked, "set")),
    ("set, stored kappa", "both, for numbers that are no parties of the key", both(tasked, "ghosts")),
    ("dealers", "the dealers from the set, for the cheaters once, repeated, or beside one honest dealer", both(tasked, "cheaters") + both(tasked, "dealers") + both(tasked, "one")),
    ("dealers rise", "Form on the list of dealers", both(tasked, "dealers")), ("auth committed", "tags at the commit point", both(ahead)),
    ("own list, auth list", "own entry and tags in the list", both(chosen, "own")), ("own toss", "the own secret in the toss", both(chosen, "own")),
    ("own values", "the own values", both(false, "own values")), ("auth values", "tags on the values", both(false, "auth values") + both(false, "values")),
    ("first window", "the window at Prove", both(answered, "window")), ("one answer", "one answer for a block", both(again, "same") + both(again, "list")),
    ("label pool", "the pool in the label", both(false, "auth values")), ("label content", "the content in the label", both(apart, "content")),
    ("label attempt", "the attempt in the label", both(apart, "attempt")))


def signs(size, n, goal):
    """Full size: key generation, pools on a chain of the row's length, and blocks, for a stock verifier."""
    row = ROWS[size] = ROWS[size] | dict(n=n)
    for seed in range(9):
        net, count = World(seed, real=True), dict(attempts=0, calls=0, signed=0, verified=0, forged=0, short=0)
        try:
            K = Group(net, row, ()).generate()
            break
        except Stop:
            print("   a key check failed")
    a = net.alg
    key = a.public(K.record[1], K.record[3], row)
    rest = np.mean([(p.split(p.keys[K.kid], S)[1] / a.rho) ** 2 for p in K.p.values() for S in sets(row, p.name)[:2]])
    while count["signed"] < goal:
        S, msg = sorted(net.rng.choice(np.arange(1, row["N"] + 1), row["T"], replace=False).tolist()), net.rng.bytes(8)
        L = Pool(K, S, B=3).make()
        for b, k, z in L.sign(msg):
            c = a.steer(key, msg, (L.sums[k] - sum(a.pad(K.p[j].runs[L.run[j]]["rid"], j, b, y, k) for j, y in L.seeds.items())) % 1024, row["T"])
            sig = a.combine(key, c, list(z.values()))
            count["calls"] += 1
            count["short"] += bool(a.combine(key, c, list(z.values())[1:])) + bool(a.combine(key | dict(phi=0 * key["phi"]), c, list(z.values())))
            if sig:
                count["signed"] += 1
                count["verified"] += a.ml.stock_verify(a.ps, key["pk"], b"", msg, sig)
                count["forged"] += a.ml.stock_verify(a.ps, key["pk"], b"", msg + b"x", sig)
        count["attempts"] += 3 * row["K"]
    print("   %d of %d: hidden sum %.3f and rests %.3f of a hard key's variance;" % (*size, width(row), rest), count)
    return count["verified"] == count["signed"] and count["forged"] == count["short"] == 0 and not net.refused


if __name__ == "__main__":
    def check(text, ok):
        print("ok  " if ok and not any(x.startswith("NOT") for x in SEEN) else "FAIL", text, *sorted(SEEN) and ["[%s]" % ", ".join(sorted(SEEN))], flush=True)
        SEEN.clear()
    wrap = lambda f, *a: [lambda net, x=x: f(net, ROWS[x[0]], x[1], *a) for x in SIZES]
    controls(check, TABLE, IDLE, wrap(honest, False) + wrap(honest, True), World)
    for how in ("nonces", "dealt", "reveal"):
        check("a free field is changed and nothing shows: %s" % how, all(p(World(i)) for i, p in enumerate(wrap(free, how))))
    kept, bare_ = ([p(World(i, drop)) for i, p in enumerate(wrap(scaled))] for drop in ((), ("a mask",)))
    check("changed sums end at the check, and %d and %d exponentials show (%d and %d with no mask on the last relation)" % tuple(x for _, x in kept + bare_),
          all(x == ({"check"}, 0) for x in kept) and all(x for _, x in bare_))
    for how, text, who, rule in (("cheaters", "all honest parties refuse the cheaters once, who deal no value", None, "base"), ("dealers", "Form refuses a list that repeats them", None, "dealers rise"),
                                 ("one", "one honest dealer beside them refuses, since it would follow itself", 1, "base")):
        nets = [World(i, ["dealers"]) for i in range(2)]
        [p(n) for p, n in zip(both(tasked, how), nets)]
        SEEN.clear()
        check("with the dealers dropped, at Deal: %s" % text, all(set(n.refused) == {(j, "nonces", rule) for j in first(ROWS[x]) if j == who or not who and j not in C} for n, (x, C) in zip(nets, SIZES)))
    check("full size at 3 of 5", signs((3, 5), 9, 12))
    check("full size at 5 of 7", signs((5, 7), 9, 8))
