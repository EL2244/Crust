#!/usr/bin/env python3
"""Plays against the table of inputs of ready pools on a menu (proofs/glaze-menu-rounds.md). Run: python3 menu_rounds_ready_toy.py   (from code/calc/variants; needs numpy, scipy and mpmath; about two minutes)

Three models on messages: the session (a plan in stacks under the fold), the calls (nonces, pins, Key at step 5, free masks, link sets, nodes, a host, a twin, two families and links, on real samples with eight columns), and the records of a key.
In the calls the coordinator and parties 3 and 4 are corrupt. A play works if a false release leaves, a host answers off a firm leaf, an honest link ends, or a relation on honest values shows.
"""
import sys

import _menu_rounds_coins as coins
from _menu_rounds_parties import *

IN, OUT, M, CELL = 52, 160, b"message", tiny.Q2 // 257
diff = lambda a, b: ((tiny.centre(a, 257) - tiny.centre(b, 257)) % tiny.Q2 + CELL // 2) // CELL % 257
shows = lambda a, b, u, v: any((u - v) % 257) and all(diff(a, b) == (u - v) % 257)      # samples a and b give the difference of their values u and v, which is not zero
ones = lambda n: setattr(n.form, "key", lambda s: (O([1]), None))
run = lambda n, S=(0, 3, 4), **k: Calls(n, S, bad=(3, 4), **k)
refused = lambda n, *rule: (0, *rule) in n.refused
BIG = next(c for t in itertools.count() for c in [H("try", t)] if num("rare", c) % 1024 == 0)
YES, NO = O([0, 0, 0, 7]), O([0, 0, 0, 249])


def until(play, times):
    def many(n):
        for _ in range(times):
            n.ps = None
            if play(n):
                return True
    return many


def memory(play):
    def go(n):
        n.memory = True
        return play(n)
    return go


def held(r, k, h, late=None):
    """What the cheater h holds on the proof of party 0 for attempt k: its keys and digit, the statement, pd and the last U."""
    q, f, y = r.p[h], r.f, r.y[0]
    (pub, hand), v, o = y["early"][0, k], late or y["late"][0, k], y["o"][k][0]
    lab, at, n = q.label(0, 0), lambda part, to=None: q.at(0, k, part, to), sum(f.sizes(q.row)[:3])
    keys = q.keyed(0, [[(lab, at("leaf"), pub[0]), (lab, at("first"), pub[3]), (lab, at("more"), pub[5]), (lab, at("mask", h), hand[h][0])], [(lab, at("late"), v["top"])]], hand[h][1])
    pd = H("pd", q.statement(0, k, o, v["link"]), [pub[x] for x in (0, 3, 4, 5)], v["top"])
    return f, f.named(q.kk[0], keys[:, :n], keys[:, n + f.hand:], q.row), f.digit(q.digits(0)), f.public(q, 0, k, o, v["link"], pub), pd, v["hand"][h][0][1][-1]


def masks(f, keys, D, st, pd, U):
    """For each guess of direction and kappa, the mask under the last U. A guess fixes the witness, and so the tags from keys and digit.
    The other share of the link set enters only through the link, so it is set to 0."""
    out = {}
    for *a, kap in itertools.product((-1, 0, 1), (-1, 0, 1), (-1, 0, 1), (0, 1)):
        n = int(st["c"][0].dot(O(a)) + st["c"][1] * kap)
        E = (st["o"] - kap * n) % 257
        g = dict(a=O(a) % 257, kap=O([kap]), E=O([E * (t == st["at"]) for t in range(2)]), mu=O([st["l"] - st["lam"][st["at"]] * E]) % 257, y=(st["z"] - st["G"].dot(O(a))) % 257,
                 t=O([a[1] * a[2] % 257]), n=O([n % 257]), u=O([n + 3 & 1, n + 3 >> 1 & 1, n + 3 >> 2]) % 257)
        out[(*a, kap)] = tuple((f.coefficients(g, {m: [(v - int(u) * D) % 257 for v, u in zip(keys[m], g[m])] for m in keys}, st, pd)[2] - U) % 257)
    return out


truth = lambda r, k: (*map(int, r.p[0].dirs[k]), int(r.p[0].kap[0]))


def one_guess(r, x, y):
    """Two lists U on attempt 0. The play works if one guess gives both the same mask, and it is the true one. A challenge whose first entry is 0 leaves a_0 open, so plays are repeated."""
    x, y = masks(*x), masks(*y)
    return [g for g in x if x[g] == y[g]] == [truth(r, 0)]


def two_verifiers(n):
    r = run(n)
    r.bind(0, M, [0])
    return one_guess(r, held(r, 0, 3), held(r, 0, 4))


def two_attempts(n):
    """The play works if one pair of guesses with one kappa gives both attempts the same masks toward both cheaters, and it is the true pair."""
    r = run(n)
    r.bind(0, M, [0, 1])
    x = {(k, h): masks(*held(r, k, h)) for k in (0, 1) for h in (3, 4)}
    return [(g, e) for g in x[0, 3] for e in x[0, 3] if g[3] == e[3] and all(x[0, h][g] == x[1, h][e] for h in (3, 4))] == [(truth(r, 0), truth(r, 1))]


def two_late(n):
    r = run(n)
    y = r.bind(0, M, [0])
    again = r.p[0].prove(b=0, k=0, total=y["sums"][0], path=y["path"], seeds=y["seeds"])
    return again and one_guess(r, held(r, 0, 3), held(r, 0, 3, again))


def key_twice(n):
    ones(n)
    r = run(n)
    top, hand = r.log["listing"][0]["key"]
    cw = [r.p[h].columns(3, 1, r.sid, 0, h, top, hand[h][0][0], hand[h][0][1])[:, 0] for h in (3, 4)]
    return [kap for kap in (0, 1) if all((hand[3][0][2] - hand[4][0][2] - kap * (cw[0] - cw[1])) % 257 == 0)] == [r.p[0].kap[0]]


def other_place(n):
    """Party 4 keeps a second leaf for attempt 0 at a place of block 1, and opens this one."""
    def listing(r, out):
        p = r.p[4]
        r.alt = (p.dirs[0] + 2) % 3 - 1
        r.leaf = r.f.sample(p, cat([r.alt, p.coins(0), p.mu[0]]), p.label(4, 0), p.at(4, 0, "leaf")), p.fresh()
        p.hashes[2] = H("leaf", p.sid, 4, 0, r.leaf[1], r.leaf[0]["top"])
        out[4]["nodes"] = p.nodes_of()

    def commit(r, out):
        p = r.p[4]
        p.dirs[0], p.leaf[0], way = r.alt, r.leaf, p.path(2)
        p.path = lambda k: way
    ones(n)
    r = run(n, B=2, e=1, coin=IN, listing=listing, commit=commit)
    r.bind(0, M, [0]) and r.call(0, 0)
    return n.seen.false


def lifted(**more):
    def play(n):
        def score(r, out):
            p = r.p[3]
            out[3][0][0] = p.x[0]["o"][0] = (p.x[0]["o"][0] + IN - OUT) % 257
            out[3][1][0] = dict(p.late(0), early=out[3][1][0]["early"])
        r = run(n, coin=OUT, score=score, **more)
        r.ok and r.bind(0, M, [0]) and r.call(0, 0)
        return n.seen.false
    return play


def chosen_masks(n, move):
    """Party 3 moves its score and hands samples over the cap, on mask values that it picks after the weights of the relation so that both U are zero."""
    def score(r, out):
        p, f = r.p[3], r.f
        o = out[3][0][0] = p.x[0]["o"][0] = (p.x[0]["o"][0] + move) % 257
        e, link, lab, v = p.led[0], p.link_share(0), p.label(3, 0), p.late(0)
        (_, pd, _, _, A, _), at, late = next(x for x in reversed(e["seen"]) if x[0] == 0), e["masks"][0]["at"], p.at(3, 0, "late")
        blank = f.sample(p, O([0] * 6), lab, at)
        ctr, t = p.tagged(0, [[(lab, q["at"], len(q["w"]), q["res"]) for q in (*e["parts"], blank)], [(lab, late, 4, None)]])
        w = cat([O([1, 1]), (A[1] - f.lifted(t[:, 33:37])[1]) % 257, A[2]])
        top = (blank["full"] + CELL * w) % tiny.Q2 >> tiny.CUTS[257]
        A = f.coefficients(e["seen"][-1][3], f.named(p.ktags[0], t[:, :31], t[:, 37:], p.row), e["seen"][-1][2], pd)
        hand = p.finish(0, pd, A, t, cat([e["values"], w, e["late"]]), 31, (top, ctr))
        out[3][1][0] = dict(v, early=(e["pub"], e["hand"] | {0: (top, ctr)}), hand=v["hand"] | {0: hand})
    n.ps = None
    r = run(n, coin=(IN - move) % 257, score=score)
    return r.bind(0, M, [0]) and r.call(0, 0)


def over_cap(n):
    """On a true score only the range stops such samples. The play works if they carry a moved score."""
    assert chosen_masks(n, 0) or refused(n, "answer", "free samples in range")
    chosen_masks(n, IN - OUT)
    return n.seen.false


# ---- a corrupt host, party 4
def ruled(*rules):
    """The host lists these rules for its leaves."""
    def to(r, i, m):
        order = itertools.cycle(rules)
        r.f.host_leaf = lambda s: dict(Little.host_leaf(r.f, s), rule=next(order).copy())
        return m
    return {"to listing": to}


def claims(p, got, k, leaves):
    """The host names these leaves for attempt k, with the last one as firm."""
    x, r = p.x[k // 2], p.net.seen.run
    total = (r.y[k // 2]["sums"][k] - sum(p.f.pad(p.sid, j, k // 2, v, k) for j, v in (r.y[k // 2]["seeds"] | {4: x["seed"]}).items())) % 2048
    tried = {l: p.f.steer(x["mu"], (total + (p.leaf[k]["gaps"][l][0] if l else 0)) % 2048) for l in leaves(p.f.first_leaf(total))}
    x["turn"][k], got["cts"][k], got["out"][k] = (max(tried), tried), tried[max(tried)], "firm"
    x["ct"][k], x["out"][k] = got["cts"][k], "firm"


def hosted(rules, picks=None, eager=(0,), times=6, coin=IN, **more):
    def play(n):
        r = run(n, host=4, coin=coin, **ruled(*rules), **({"picks": lambda r, out: picks(r, r.p[4], out[4])} if picks else {}), **more)
        r.ok and r.bind(0, M, eager) and r.call(0, 0)
        return n.seen.false
    return until(play, times)


def late_gap(r, p, got):
    p.leaf[0]["gaps"][2] = res(4, 2048, "late", p.fresh()), p.leaf[0]["gaps"][2][1]
    claims(p, got, 0, lambda first: range(first, 3))


def late_rule(r, p, got):
    first = min(p.x[0]["turn"].get(0, (0, {0: 0}))[1])
    claims(p, got, 0, lambda first: [first])
    l = p.x[0]["turn"][0][0]
    p.leaf[0]["rules"][l] = r.f.sample(p, YES, p.label(4, 0), r.f.base + r.f.rule * l), p.fresh()


def late_base(r, p, got):
    d = (IN - OUT) % 257
    p.e[0], p.mu[0] = (p.e[0] + d) % 257, (p.mu[0] - p.lam[0] * d) % 257
    p.leaf[0]["base"] = r.f.sample(p, cat([r.f.xi(p), p.coins(0), p.mu[0]]), p.label(4, 0), 0), p.fresh()
    got["o"][0] = p.x[0]["o"][0] = p.e[0]


def skipped(r, p, got): claims(p, got, 0, lambda first: [2])


def borrowed(n):
    """The host names a later leaf for attempt 0, and proves the rules of this attempt on the picks of attempt 1."""
    r = run(n, host=4, coin=IN, **ruled(YES), picks=lambda r, out: claims(r.p[4], out[4], 0, lambda first: range(first, 3)))
    y, p = r.bind(0, M, [0, 1]), r.p[4]
    r.keep(0, 4, 0, p.host_part(0, *p.x[0]["turn"][1]))
    r.call(0, 0)
    return n.seen.false


def other_share(n):
    """The cheaters name their shares, and the host scores attempt 1 with its share of coin 0."""
    make = n.pool

    def pool(sid, S, B):
        p = make(sid, S, B)
        p.u[4][0] = (p.u[4][1] + IN - OUT) % 257
        return p
    n.pool = pool
    r = run(n, host=4, coin=OUT, **ruled(YES), picks=lambda r, out: out[4]["o"].update({1: r.p[4].e[0]}))
    r.bind(0, M, [1])
    r.keep(0, 4, 1, r.p[4].host_part(1, *r.p[4].x[0]["turn"][1], o=r.p[4].e[0]))
    r.call(0, 1)
    return n.seen.false


def as_remote(n):
    """The host lists a key, and a leaf for attempt 0 at the place of attempt 1. It names a leaf that its rule refuses, and proves as a remote signer."""
    def listing(r, out):
        p = r.p[4]
        p.kap, r.alt = O([0]), r.f.direction(p)
        r.leaf = r.f.sample(p, cat([r.alt, p.coins(0), p.mu[0]]), p.label(4, 0), p.at(4, 0, "leaf")), p.fresh()
        p.hashes[1] = H("leaf", p.sid, 4, 0, r.leaf[1], r.leaf[0]["top"])
        out[4].update(nodes=p.nodes_of(), key=p.key_step())
    r = run(n, host=4, coin=IN, **ruled(NO), listing=listing, picks=lambda r, out: claims(r.p[4], out[4], 0, lambda first: [first] if first < 2 else range(first, 3)))
    if not (r.ok and r.bind(0, M, [0])):
        return False
    p, way = r.p[4], r.p[4].path(1)
    p.dirs[0], p.leaf[0], p.path, p.bytes = r.alt, r.leaf, lambda k: way, p.fresh()
    r.keep(0, 4, 0, p.late(0))
    r.call(0, 0)
    return n.seen.false


def two_slices(n):
    r = run(n)
    y, p = r.bind(0, M, [0, 1]), r.p[0]
    return shows(y["early"][0, 0][0][0], y["early"][0, 1][0][0], p.leaf[0][0]["w"], p.leaf[1][0]["w"])


def rare(how, **more):
    """The coordinator brings party 0 to a challenge on which its witness fails just if kappa is 1. The play works if the party replies at kappa 0 and refuses at kappa 1."""
    def replies(n, kap):
        n.ps, n.form.key = None, lambda s: (O([kap]), None)
        r = run(n, **more, **{"to score": lambda r, i, m: dict(m, cts=m["cts"] | {0: BIG}, **({"sent": True} if how == "sent" else {}))})
        r.bind(0, M, [] if how == "lazy" else [0]) and how == "lazy" and r.call(0, 0)
        return r.log["prove" if how == "lazy" else "score"][0] is not None
    return lambda n: replies(n, 0) and not replies(n, 1)


def chosen(r, p, got): got["cts"][0] = p.x[0]["ct"][0] = H("chosen")


def two_leaves(n):
    """Parties 0 and 1 are honest, and only party 0 tests the proof of the host. Party 1 is told another leaf."""
    def told(r, i, m): return dict(m, openings={0: r.p[4].opening(0, 2)}) if i == 1 else m
    r = run(n, (0, 3, 1, 4), host=4, coin=IN, **ruled(YES), **{"to score": told})
    r.bind(0, M, [0]) and r.call(0, 0)
    return n.seen.false


# ---- an honest host, party 0
def rest_of_link(r, k):
    """The share of party 0, from the opened link and the shares of the cheaters."""
    return (r.p[3].ell[r.p[3].group(k)] - r.p[3].link_share(k) - r.p[4].link_share(k)) % 257


def soft(proved):
    def play(n):
        r = run(n, host=0, B=8, coin=IN)
        for b in range(8):
            y = r.bind(b, M)
            for k in (k for k in y["out"] if y["out"][k] == "soft"):
                [r.keep(b, j, k, r.p[j].late(k)) for j in (3, 4)]
                if not proved:
                    y["late"][0, k] = dict(host=None, link=rest_of_link(r, k), hand=dict.fromkeys(r.S, (0, 0)))
                r.call(b, k)
                break
        return n.soft
    return until(play, 3)


def untested(n):
    """The host is asked for Reveal and Score, and answers a chosen challenge."""
    r = run(n, host=0, coin=IN)
    r.far, r.host, r.wide = [0, 3, 4], None, True
    for j in (3, 4):
        r.p[j].row = r.f.rows["twin"]
    y = r.bind(0, M)
    if not y:
        return False
    for j in (3, 4):
        r.p[j].row = r.p[0].row
        r.keep(0, j, 0, r.p[j].late(0))
    links, r.far, r.host = {0: rest_of_link(r, 0)} | {j: r.p[j].link_share(0) for j in (3, 4)}, [3, 4], 0
    r.p[0].answer(b=0, k=0, scores=y["o"][0], links=links, proofs={j: r.message(0, 0, j, 0) for j in (3, 4)})
    return n.soft


def two_rules(n):
    """Two proofs of one block open the rules of two attempts at the places of one leaf."""
    r = run(n, host=0, B=6)
    for b in range(6):
        y, p = r.bind(b, M), r.p[0]
        got = {k: p.host_prove(b=b, k=k) for k in y["out"] if y["out"][k] == "firm"}
        if len(got) == 2 and None not in got.values():
            top = lambda k, l: got[k]["host"][5][1 + 2 * list(got[k]["host"][1]).index(l)]
            if any(shows(*[top(k, l) for k in got], *[p.leaf[k]["rules"][l][0]["w"] for k in got]) for l in set.intersection(*[set(got[k]["host"][1]) for k in got])):
                return True


def picked_twice(n):
    r = run(n, host=0, close=False)
    y = r.bind(0, M)
    r.all("ready")
    r.p[0].approved.add((b"other", tuple(r.S)))
    r.p[0].picks(b=0, msg=b"other", e=y["e"], seeds={j: y["seeds"][j] for j in (3, 4)}, sums=y["sums"], path=y["path"])
    return max(map(len, n.met_by.values())) > 1


def opened_soft(n):
    r = run(n, host=0, B=4, coin=IN)
    for b in range(4):
        y = r.bind(b, M)
        y["open"].update(r.p[0].opens(b=b, ks=list(y["out"])) or {})
        [r.call(b, k) for k in list(y["out"])[:1] if y["out"][k] != "void"]
    return n.soft or n.seen.false


# ---- links in memory
def second_counters(n):
    r = run(n)
    r.all("commit", b=0)
    one = r.p[0].lead(b=0, ks=[0])
    r.p[3].relink(0)
    two = r.p[0].lead(b=0, ks=[0], ends={3: r.p[3].mine[0]})
    return two and all(one[0][1][3][0] == two[0][1][3][0]) and one[0][1][3][1] != two[0][1][3][1]


def old_name(n):
    n.ps = [Signer(n, i, i in (3, 4)) for i in range(5)]
    n.ps[0].relink(1)
    run(n, (0, 1, 4), **{"to listing": lambda r, i, m: dict(m, ends=m["ends"] | {0: 0}) if i == 1 else m})
    return (1, 0) in n.lost


def probe(r, k, c, theta):
    """The first mask of party 4 toward party 0 gets a long noise, and its tag lies at an edge in column c, where the key is one more just if the digit is theta or more."""
    p, f, step_ = r.p[4], r.f, CELL // 64
    e, lab = p.led[k], p.label(4, k // 2)
    m = f.free(p, 6, lab, p.at(4, k, "mask", 0), O([2 * step_, 0, 0, 0, 0, 0]))
    parts = [(lab, p.at(4, k, "leaf"), 31), (lab, m["at"], 6)]
    top, w = cat([e["pub"][0], e["pub"][3], e["pub"][5], m["top"]]), cat([e["values"], m["w"]])
    tau = (tiny.centre(top, 257) - f.dots(f.s(4), parts) - CELL * w + tiny.Q2 // 2) % tiny.Q2 - tiny.Q2 // 2
    N = f.numbers(("tags", 4, p.end(0, 0)), parts)
    ctr = f.counters(N, 8 * abs(tau) + 8)
    t = min(range(64), key=lambda t: abs((N[c][31] + t * step_ + (2 * theta - 1) * tau[31] // 2 + CELL // 2) % CELL - CELL // 2))
    cells = lambda i: [(N[c][i] + t * step_ + d * tau[i]) // CELL for d in range(-8, 8)]
    fits = all(len(set(cells(i))) == 1 for i in range(24, 31)) and [x - cells(31)[0] for x in cells(31)] == [int(d >= theta) for d in range(-8, 8)]
    ctr[c][3] = t if fits else ctr[c][3]
    tags = f.quotient(N, ctr)
    tags[c][31] = (N[c][31] + ctr[c][3] * step_ + 7 * tau[31]) % tiny.Q2 // CELL
    e["tags"][0], e["hand"][0], e["masks"][0] = cat([tags, e["tags"][0][:, 37:]], 1), (m["top"], [ctr, e["hand"][0][1][1]]), m
    return fits


def search(n, runs, verdict):
    """A search on the digits of party 0 toward party 4. verdict(run, column, threshold) gives None if no probe fits, and else whether the message passed."""
    lo, hi, want = [-8] * 8, [7] * 8, list(n.ps[0].digits(4))
    for r in runs:
        if lo == hi:
            break
        c = next(c for c in range(8) if lo[c] < hi[c])
        theta, was = (lo[c] + hi[c] + 1) // 2, len(n.refused)
        got = verdict(r, c, theta)
        if any(x[0] == 0 and x[2] != "digit test" for x in n.refused[was:]):
            return False
        if got is not None:
            lo[c], hi[c] = (theta, hi[c]) if got else (lo[c], theta - 1)
    return lo == want


def digits(pools, blocks):
    """One verdict at Answer for each block, on pools that are all ready first."""
    def play(n):
        def lead(r, out):
            r.fits = probe(r, r.k, *r.ask)
            out[4] = {r.k: (r.p[4].led[r.k]["pub"], r.p[4].led[r.k]["hand"])}

        def verdict(x, c, theta):
            r, b = x
            r.k, r.ask = 2 * b, (c, theta)
            r.bind(b, M, [r.k], [r.k])
            return bool(r.call(b, r.k)) if getattr(r, "fits", False) else None
        runs = [run(n, B=blocks, e=3, coin=IN, lead=lead) for _ in range(pools)]
        return search(n, ((r, b) for r in runs for b in range(blocks)), verdict)
    return play


def scored_digits(n):
    """The same beside a mark, which each step reads. All blocks are bound and scored before the first Answer, and party 4 forms its handed fields and its late part again for each call."""
    def verdict(r, c, theta):
        p = r.p[4]
        p.enter(r.pool)
        if not probe(r, 0, c, theta):
            return None
        r.keep(0, 4, 0, dict(p.late(0), early=(p.led[0]["pub"], p.led[0]["hand"])))
        return bool(r.call(0, 0))
    runs = [run(n, e=3, coin=IN) for _ in range(64)]
    return search(n, [r for r in runs if r.bind(0, M, [0], [0])], verdict)


def probe_key(r, c, theta):
    """The same probe on the first mask of Key, in a pool that is listed."""
    [p.enter(r.pool) for p in r.p.values()]
    p, f, step_ = r.p[4], r.f, CELL // 64
    lab = p.label(4, "key")
    m = f.free(p, 2, lab, 1, O([2 * step_, 0]))
    parts, top, w = [(lab, 0, 3)], cat([p.kx["top"], m["top"]]), cat([p.kap, m["w"]])
    tau = (tiny.centre(top, 257) - f.dots(f.s(4), parts) - CELL * w + tiny.Q2 // 2) % tiny.Q2 - tiny.Q2 // 2
    N = f.numbers(("tags", 4, p.end(0, 0)), parts)
    ctr = f.counters(N, 8 * abs(tau) + 8)
    t = min(range(64), key=lambda t: abs((N[c][1] + t * step_ + (2 * theta - 1) * tau[1] // 2 + CELL // 2) % CELL - CELL // 2))
    cells = lambda i: [(N[c][i] + t * step_ + d * tau[i]) // CELL for d in range(-8, 8)]
    if not (len(set(cells(0))) == len(set(cells(2))) == 1 and [x - cells(1)[0] for x in cells(1)] == [int(d >= theta) for d in range(-8, 8)]):
        return False
    ctr[c][0] = t
    tags = f.quotient(N, ctr)
    tags[c][1] = (N[c][1] + t * step_ + 7 * tau[1]) % tiny.Q2 // CELL
    cw = p.columns(3, 1, p.sid, 4, 0, p.kx["top"], m["top"], [ctr])
    x = m["top"], [ctr], cw.dot(w) % 257, H("key sums", p.sid, tags.dot(cw.T) % 257)
    r.log["listing"][4]["key"][1][0] = x, p.tag(4, 0, "key", p.kx["top"], x)
    return True


def key_digits(ahead):
    """One verdict on Key at step 5 for each pool. The pools are listed first, or one after another."""
    def play(n):
        def verdict(r, c, theta):
            r = r or run(n, wait=True)
            return bool(r.on(False)) if r.ok and probe_key(r, c, theta) else None
        n.ps = [Signer(n, i, i in (3, 4)) for i in range(5)]
        first = run(n, wait=True)
        return search(n, [first] + [run(n, wait=True) if ahead else None for _ in range(120)], verdict)
    return play


def tossed_digits(n):
    """The same beside a mark, which each step reads. The messages of Key come with Toss, so a pool for each column and threshold has its seed before the first verdict, and the search picks among these pools."""
    tossed = lambda c, theta: next(r for r in iter(lambda: run(n, wait=True), None) if probe_key(r, c, theta) and r.toss())
    pools = {(c, theta): tossed(c, theta) for c in range(8) for theta in range(-7, 8)}
    return search(n, range(32), lambda _, c, theta: bool(pools[c, theta].all("five")))


def marked(n):
    lifted()(n)
    return n.ps[0].marks and run(n, wait=True).ok


def stale(n):
    """A link ends between the nonce and the task, and the party still lists."""
    def start(r, out): r.p[0].relink(4)
    return run(n, wait=True, start=start).ok


def replayed(n):
    """A second pool takes the nonces of the first."""
    one = run(n)
    y, old = one.bind(0, M, [0]), {h: x[0] for h, x in one.log["start"].items()}
    w = one.p[0].leaf[0][0]["w"]
    two = run(n, **{"to listing": lambda r, i, m: dict(m, nonces=old)})
    z = two.ok and two.bind(0, M, [0])
    return z and shows(y["early"][0, 0][0][0], z["early"][0, 0][0][0], w, two.p[0].leaf[0][0]["w"])


def solve(rows, want):
    """A vector x modulo 257 with rows x = want."""
    a, at = [[int(v) % 257 for v in r] + [int(y) % 257] for r, y in zip(rows, want)], []
    for i in range(len(a)):
        j = next(j for j in range(len(a[i]) - 1) if a[i][j])
        a[i] = [v * pow(a[i][j], -1, 257) % 257 for v in a[i]]
        a = [r if e == i else [(v - r[j] * u) % 257 for v, u in zip(r, a[i])] for e, r in enumerate(a)]
        at.append(j)
    x = [0] * (len(a[0]) - 1)
    for r, j in zip(a, at):
        x[j] = r[-1]
    return O(x)


def later_link(n):
    """Party 4 lists kappa = 0, whose keys read no digit. It makes a new link to party 0 after step 5, on a secret that moves its share of the coin. The play is handed a long secret."""
    def five(r, out):
        p, f, d = r.p[4], r.f, (IN - OUT) % 257
        move = O([0, 0, 0, d, 0, -p.lam[0][0] * d])
        f.own[4] = f.s(4) - CELL * solve(f.dots(np.eye(16, dtype=object), [(p.label(4, 0), p.at(4, 0, "leaf"), 6)]).T, move)
        p.leaf[0][0]["w"] = (p.leaf[0][0]["w"] + move) % 257
        p.e[0], p.mu[0] = (p.e[0] + d) % 257, (p.mu[0] + move[5]) % 257
        r.p[0].relink(4)
        p.pins[0][0] = r.p[0].pins[1][4]      # the name that party 0 reads
    key = n.form.key
    n.form.key = lambda s: (O([0]), None) if s.i == 4 else key(s)
    r = run(n, coin=OUT, five=five)
    r.ok and r.bind(0, M, [0]) and r.call(0, 0)
    return n.seen.false


def after_refusal(n):
    """A false tag ends an Answer, and the next block is answered."""
    def to(r, i, m): return dict(m, proofs={j: (*x[:-1], (x[-1][0], b"")) for j, x in m["proofs"].items()}) if i == 0 and m["b"] == 0 else m
    r = run(n, B=2, coin=IN, **{"to answer": to})
    return bool([r.bind(b, M, [2 * b]) and r.call(b, 2 * b) for b in (0, 1)][1])


# ---- families
def wide_late(n):
    """On the layout of the family late the last limb of a wide twin and the first mask share a place."""
    r = run(n, row="twin", family="late", coin=IN)
    if not (r.ok and r.bind(0, M) and r.call(0, 0)):
        return False
    e = r.p[0].led[0]
    return shows(r.y[0]["late"][0, 0]["top"][-1:], r.y[0]["early"][0, 0][1][3][0][:1], e["late"][-1:], e["masks"][3]["w"][:1])


def eager_late(how):
    def play(n):
        r = run(n, family="late", coin=IN)
        y, p = r.bind(0, M, [0, 1] * (how == "eager"), [0, 1] * (how == "lead")), r.p[0]
        if y and how == "prove":
            y["early"].update({(0, k): (p.prove(b=0, k=k, total=y["sums"][k], path=y["path"], seeds=y["seeds"]) or dict(early=None))["early"] for k in (0, 1)})
        x = [r.y[0]["early"].get((0, k)) for k in (0, 1)]
        return None not in x and shows(x[0][0][0], x[1][0][0], p.leaf[0][0]["w"], p.leaf[1][0]["w"])
    return play


def two_families(n):
    r = run(n, (0, 1, 4), coin=IN, **{"to listing": lambda r, i, m: dict(m, task=m["task"] | dict(family="late")) if i == 1 else m})
    r.ok and r.bind(0, M) and r.call(0, 1)
    return n.ps[0].marks & {1} or n.ps[1].marks & {0}


# ---- the states of a host
def shown(when):
    """Open gives the difference of a leaf that Pick has not steered on."""
    def play(n):
        r = run(n, host=0, B=4)
        if when == "before":
            r.all("commit", b=0)
            return r.p[0].opens(b=0, ks=[0])
        for b in range(4):
            y = r.bind(b, M)
            for k in (k for k in y["out"] if y["out"][k] == "firm" and y["open"][k][0] < 2):
                return 2 in r.p[0].opens(b=b, ks=[k], upto=2)[k][1]
    return play


def lost_block(n):
    """False sums at Pick, and then the true ones."""
    def to(r, i, m):
        r.p[0].picks(**dict(m, sums={k: (x + 1) % 2048 for k, x in m["sums"].items()}))
        return m
    return not run(n, host=0, **{"to picks": to}).bind(0, M)


def honest(S, **k):
    def play(n):
        r, done, ahead = Calls(n, S, B=9, coin=IN, close=False, **k), 0, "family" not in k
        for b in range(9):
            y = r.bind(b, M, [2 * b] * (b % 3 > 0) * ahead, [2 * b, 2 * b + 1] * (b % 2) * ahead)
            b == 1 and r.all("ready")
            done += sum(bool(r.call(b, t)) for t in [t for t in r.passing(b) if r.host is None or y["out"][t] == "firm"][:b > 0])
        return done > 3 and not n.refused and not n.seen.false and not n.lost and not any(p.marks for p in n.ps) and max(n.counted.values()) == 1
    return play


CALLS = [
    ("masks of Key for each verifier", "two verifiers read kappa from the sums of Key", [key_twice]),
    ("masks for each verifier", "two verifiers read direction and kappa", [until(two_verifiers, 6)]),
    ("masks for each attempt", "two attempts show both directions and kappa", [until(two_attempts, 8)]),
    ("a slice for each attempt", "two open leaves show a difference of witnesses", [two_slices]),
    ("place from block and attempt", "a leaf from another block under the node passes", [until(other_place, 8)]),
    ("picks or sent from the record", "a sent challenge on a base row reads kappa from a refusal", [rare("sent")]),
    ("the range from the record", "the same on a twin with the range of its base", [rare("twin", row="twin")]),
    ("differences under the node", "a difference that follows the sum takes a release off the choice", [hosted((NO, NO, YES), late_gap)]),
    ("all leaves from the start", "a skipped leaf does the same", [hosted((YES,), skipped)]),
    ("rules under the node", "a rule that follows the challenge does the same", [hosted((NO,), late_rule)]),
    ("leaf and picks follow k", "the picks of another attempt do the same", [until(borrowed, 6)]),
    ("no key from the host, a proof in the form of its role, place from block and attempt", "a host that proves as a remote signer does the same", [as_remote]),
    ("the share at the place of k", "a host scores with its share of another coin", [other_share]),
    ("the base under the node", "a host scores with a share from a base that follows the toss", [hosted((YES,), late_base, coin=OUT)]),
    ("the pick of the leaf at Prove", "a sent challenge reads kappa from a refusal, beside a host", [rare("lazy", host=4, **ruled(YES))]),
    ("the pick of the leaf at Answer", "on a twin a release leaves the choice of the host", [hosted((YES,), chosen, row="twin")]),
    ("firm", "a host answers in the band", [soft(True)]),
    ("the host answers on its proof", "the same, with no proof of the host", [soft(False)]),
    ("role from the task, the host answers on its proof", "a host answers on a nonce that no test read", [untested]),
    ("the host proves once", "two rules at one place show their difference", [until(two_rules, 3)]),
    ("ready keeps the blocks", "a nonce of the host meets two challenges at Pick", [picked_twice]),
    ("counters on the pinned end", "a second set of counters leaves on one place", [memory(second_counters)]),
    ("names in tags", "a prover on an older end ends an honest link", [memory(old_name)]),
    ("a failure ends the end", "verdicts at Answer or on Key read all digits", [memory(digits(120, 1)), memory(key_digits(False))]),
    ("marks and ends at Answer", "the same at Answer, on blocks that were scored before a mark", [scored_digits]),
    ("marks and ends at step 5", "the same on Key, in pools that were tossed before a mark", [tossed_digits]),
    ("marks and ends at Answer, a pool ends with its end, an end is erased", "the same at Answer, in ready pools on an end that has ended", [memory(digits(120, 1))]),
    ("marks and ends at step 5, a pool ends with its end, an end is erased", "the same on Key, in pools that were listed before the end ended", [memory(key_digits(True))]),
    ("pins with the nonce", "a link that follows step 5 moves a share of a coin", [memory(later_link)]),
    ("the own nonce", "a second pool on one sid shows a difference of witnesses", [replayed]),
    ("twins by family", "a limb and a mask at one place show their difference", [wide_late]),
    ("steps of the family", "two leaves at the places of one block show their difference", [eager_late("eager"), eager_late("lead"), eager_late("prove")]),
    ("the family in sid", "two families on one sid mark an honest prover", [two_families]),
    ("marks and ends at the task", "a pool is listed beside a mark or on an ended pin (asks less)", [marked, memory(stale)]),
    ("an ended pool takes no step", "a call follows a refusal (asks less)", [after_refusal]),
    ("Open follows Pick", "the differences of the leaves show before Pick (asks less)", [shown("before")]),
    ("Open ends at the kept leaf", "the difference of an untested leaf shows (asks less)", [until(shown("past"), 3)]),
    ("a failed Pick changes nothing", "false sums cost the host a block (asks less)", [lost_block]),
]
GENERAL = [lifted(), lifted(e=1, B=2), lifted(row="twin"), lifted(host=4, **ruled(YES)), memory(lifted())]
IDLE = [("masks in the column weights", "the masks in the weights of the column test, at which these plays on moved scores do not aim", GENERAL),
        ("free samples in range", "the range of free samples", [over_cap]),
        ("marks and ends at Answer, marks and ends at step 5, an end is erased", "the tests on ends and the erasure of an end, since the pool ends with its end", [memory(digits(120, 1)), memory(key_digits(True))]),
        ("a pool ends with its end, an end is erased", "the end of a pool with its end and the erasure of the end, since step 5 and Answer test the end", [memory(digits(120, 1)), memory(key_digits(True))]),
        ("marks and ends at Answer, marks and ends at step 5, a pool ends with its end", "the tests on ends and the end of the pool, since the end is erased", [memory(digits(120, 1)), memory(key_digits(True))]),
        ("a pool ends with its end, marks and ends at Answer, an end is erased", "all three rules on ends, for a later link, since keys stay on the pin", [memory(later_link)]),
        ("no key from the host, a proof in the form of its role", "the refusals of a key and of a remote proof from the host alone, since its place under the node holds a digest", [as_remote]),
        ("the leaf in the label", "the leaf in the label", [until(two_leaves, 4)]), ("open firm attempts", "the word firm at Open", [opened_soft]),
        ("one late part", "the mark proved at a remote signer, since a second late part repeats the bytes of the first", [two_late])]


# ---- the records of a key
class Holder(Party):
    """A build is a table of rows. The model holds no key: a check notes the numbers that it reads, and Keys counts numbers that no check has noted."""

    def load(s, build):
        s.build = build
        s.need(a_twin_equals_its_base=all(r["checked"] == build[r["base"]]["checked"] for r in build.values()))
        return H("cd", {k: r for k, r in build.items() if r["base"] == k or s.keeps("twins in cd")})

    def check(s):
        s.net.read |= {(s.name, r["checked"]) for k, r in s.build.items() if r["base"] == k}

    @step("row")
    def keys(s, row):
        s.net.unread += (s.name, s.build[row]["checked"]) not in s.net.read
        return H("record", s.build[row])


def keyed(*builds):
    def play(n):
        n.read, n.unread, p = set(), 0, [Holder(n, i) for i in range(len(builds))]
        try:
            names = {x.load(b) for x, b in zip(p, builds)}
        except Refused as e:
            n.refused.append((0, "load", e.args[0]))
            return False
        [x.check() for x in p]
        return len(names) == 1 and (len({x.keys(row=581) for x in p}), n.unread)
    return play


menu = lambda m1=86, slack=1555: {481: dict(base=481, checked=(86, 143), slack=847), 581: dict(base=481, checked=(m1, 143), slack=slack)}
KEYS = [("a twin equals its base", "Keys runs on numbers that no check has read (a faulty menu)", [lambda n: (lambda x: x and x[1] > 0)(keyed(menu(90), menu(90))(n))]),
        ("twins in cd", "a key stands on two records (a faulty build)", [lambda n: (lambda x: x and x[0] > 1)(keyed(menu(), menu(slack=1600))(n))])]


def main():
    bad, only = [], sys.argv[1:]

    def check(text, ok):
        print("%-4s %s" % ("ok" if ok else "FAIL", text), flush=True)
        bad.extend([text] * (not ok))
    pick = lambda rows: [x for x in rows if not only or x[0] in only]
    print("the session")
    controls(check, pick(coins.TABLE), (), coins.HONEST)
    print("the calls")
    controls(check, pick(CALLS), pick(IDLE), [g(honest(S, **k)) for S, k in (([0, 1, 2], {}), ([0, 1, 2, 4], dict(host=1, e=2)), (range(5), dict(row="twin", e=1)), ([1, 3, 4], dict(row="twin", host=4, e=3)), ([0, 2, 3], dict(family="late"))) for g in (lambda x: x, memory)], Place)
    print("the records")
    controls(check, pick(KEYS), (), [lambda n: keyed(menu(), menu())(n) == (1, 0)])
    print("FAILED" if bad else "all checks pass")
    raise SystemExit(int(bool(bad)))


if __name__ == "__main__":
    main()
