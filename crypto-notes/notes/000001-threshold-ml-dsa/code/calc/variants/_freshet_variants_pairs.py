"""Plays on Table F (sacrifice) for freshet_variants_inputs.py, and the count of views that false bodies spoil."""
import itertools
from math import comb

import numpy as np

from _freshet_variants_lead import Lead, terms, values
from _freshet_variants_party import message
from _freshet_variants_plays import C, begin, counts, nothing, play, zero_at


def votes(r, who=None): [r.vote(message(v + 1), who) for v, e in enumerate(r.entries) if e]
def lots_of(r, j): return {i: r.listed(r.plan_, r.P, r.lots, r.two, [j], i) for i in r.P}


@play
def pairs(net, box, how):
    """A lying coordinator, from the plan to the votes."""
    t = terms(3) if how == "far" else terms(4, span=2, block=2) if how == "block" else terms(2)
    r = begin(net, box, "pairs", t, **(dict(ny=4, L=2) if how == "block" else {}))
    few, most, P = r.good[:r.f], r.good[r.f:] + r.C, None
    r.deal(), r.spares()
    while how == "both" and not (P and {0, 1} in map(set, r.pairs(r.laid(P)[2], P)[1])):      # the coordinator tries orders until nonces 0 and 1 form a pair
        P = net.rng.permutation(r.passing).tolist()
    r.plan(P)
    told = dict(g=lambda l: dict(g=3 + (l in few)), shared=lambda l: dict(pairs=[(0, 1), (2, 1)]), twin=lambda l: dict(pairs=[(0, 0), (2, 3)])).get(how, lambda l: {})
    r.test(each=told)
    if how in ("shared", "twin"):
        r.two = told(0)["pairs"]
    if how in ("again", "restart"):
        r.listing([0]), r.open(), [r.p[l].restart() for l in r.good if how == "restart"]
        r.seen["echo_list"] = {}
    if how in ("one", "points"):
        r.listing([0], few), r.open(few) if how == "one" else [r.ask("show", few, dealer=i, round=10) for i in r.P]
    who = most if how in ("one", "points") else None
    r.listing(dict(table=[0], legal=[0], beyond=[1, 1, 9]).get(how, []), who)
    r.open(who, **(dict(lots=lots_of(r, 0)) if how == "seeds" else {}))
    if how == "shown":
        [r.ask("show", dealer=i, round=10, lots=v) for i, v in lots_of(r, 0).items()]
    if how == "legal":      # all that the rules give for a listed pair, and votes on the pair that is left
        [r.ask("show", dealer=i, round=10) for i in r.P]
    if how == "early":      # one read between rounds 10 and 11
        r.read(r.good[:1])
    if how == "both":      # the numbers 0 and 1 name two pairs under the rule, and two nonces without it
        r.images()
        r.table(entries=[r.entry(n, n) for n in (0, 1)])
    else:
        r.table(dict(table=[0, 1], twice=[0, 0], far=[0, 1, 2], block=[0, 2, 3, None], beyond=[0, None]).get(how), who)
    if how in ("early", "late"):
        return r.falls(r.good[:how == "late"]) == r.nu
    votes(r, who)
    return True if how == "block" and max(counts(r, 0), counts(r, 1)) > r.par["L"] else None


@play
def plans(net, box, how):
    """Two groups get two plans. With f + 1 dealers each nonce holds one honest lot, and the coordinator tries sums until both plans pair the same nonces."""
    r = begin(net, box, "pairs", ny=4)
    few, most, P = r.good[:r.f], r.good[r.f:] + r.C, [1] + r.C
    r.deal(), r.spares(), r.plan(P, most)
    mine = r.total, r.plan_, r.g, r.two
    for x in itertools.count(1):
        total = [(v + x) % net.m for v in mine[0]]
        other = r.G("plan", r.deal_, total, r.K, P)
        if how == "list" or set(r.pairs(other, P)[1][0]) == set(mine[3][0]):
            break
    r.echo("echo_plan", few, total=total, K=r.K, P=P)
    r.test()
    if how == "list":
        r.listing([0]), r.open()
    else:
        r.listing([], most), r.open(most)
    r.table(who=most), votes(r, most)


@play
def salted(net, box):
    r = begin(net, box, "pairs")
    r.deal(), r.spares(), r.plan(), r.test()
    r.ld = r.G("void", r.plan_, [], b"x")
    r.echo("echo_list", void=[], salt=b"x"), r.open(), r.table(), votes(r)


def spoiled(r): return any(e and r.sign(message(v + 1)) is None for v, e in enumerate(r.entries))


def judged(net, how):
    """An honest coordinator beside cheaters, on the ring. A session in which the false lots fall badly is tried again."""
    N = 4 if how in ("named", "halves", "cancel") else 7
    for _ in range(400):
        keep = net.met.add("spares kept") or "spares kept" not in net.drop
        r = Lead(net, values(N, "pairs", ny=3 if how == "named" else 2, xy=int(keep)), (2,) if N == 4 else C, terms(3 if how == "named" else 2))
        lie, half, at = r.p[2].lie, dict(body=1 << 13), (2 + net.rng.permutation(r.par["ny"] + 1)).tolist()
        long = dict(vector=lambda x, y: (x + net.rng.integers(0, net.m, x.shape), y))
        off = zero_at(net, r.good[:3] + [-1], r.all)[:, None, None] * net.rng.integers(1, net.m, (2, 256)) % net.m
        if how == "halves":
            lie["lots"] = half
        elif how == "moved":
            lie.update(scored=True, points=lambda l, p: p | dict(x=p["x"] | {at[0]: (p["x"][at[0]] + off[l - 1]) % net.m}))
        else:
            lie["lot", at[0]] = dict(long=long, body=dict(body=net.rng.integers(0, 1 << 14, (6, 256))), named=half, cancel=half)[how]
        if how == "named":
            lie["lot", at[1]], lie["lot", at[2]] = half, long
        if how == "cancel":
            lie["lot", at[1]] = half
        r.deal()
        if how == "moved":
            r.p[5].pts[2]["x"][at[0]] = (r.p[5].pts[2]["x"][at[0]] - off[4]) % net.m
            r.twist["finalize"] = lambda l, v: None
        r.spares(), r.plan()
        if how == "halves" and 2 not in r.P:
            r.test(), r.listing(), r.open(), r.table()
            return r
        has = lambda n: {a for i, a, _ in r.nonce(r.plan_, r.P, r.lots, n) if i == 2}
        if any(has(n) and has(m) if how == "halves" else has(n) | has(m) == set(at[:2]) if how in ("named", "cancel") else at[0] in has(n) for n, m in r.two) and (how != "named" or at[2] in r.lots[2]["y"]):
            r.test(), r.listing(), r.open(), r.table()
            return r


def rivals(net, spared):
    """T - e senders put their shares of round 8 on a second polynomial, in all pairs but the first few. The step that identifies them later is left out."""
    r = Lead(net, values(7, "pairs", ny=3), C, terms(3))
    rival, e = zero_at(net, r.good[:r.e], r.all), net.rng.integers(1, net.m, (2, 256))
    r.twist["test"] = lambda l, v: v | dict(v=[(x + rival[l - 1] * e * (j >= spared and l in r.C[:r.T - r.e])) % net.m for j, x in enumerate(v["v"])])
    return r.prepare()


def emptied(net):
    """The parties vouch for a table with no nonce."""
    r = rivals(net, 0)
    return bool(r.outsider()) and not any(r.entries)


def spoils(net, how): r = judged(net, how); return spoiled(r) and (how != "halves" or not r.named)


def cancel(N, views=1024, spare=48):
    """False bodies of half the modulus cancel in a pair. Views spoiled in one session, and until all cheaters are caught, at the best common number of false lots."""
    f, kept = (N - 1) // 3, -(-2 * views * ((N - 1) // 3 + 1) // N)
    m, total = kept + spare, [0.0]
    passes = lambda k: comb(m - k, spare) / comb(m, spare)
    nonces = lambda u: min(2 * views, (N - f + u) * kept // (f + 1))      # what the plan gives if u cheaters pass
    spoil = lambda u, k: nonces(u) // 2 * ((1 - (1 - 2 * k / nonces(u)) ** u) / 2) ** 2      # a nonce holds a false lot of one cheater with chance k / nonces
    mean = lambda j, k, after: sum(comb(j, u) * passes(k) ** u * (1 - passes(k)) ** (j - u) * (spoil(u, k) + after(u)) for u in range(j + 1))
    for j in range(1, f + 1):
        total.append(max(mean(j, k, lambda u: total[u] if u < j else 0) / (1 - passes(k) ** j) for k in range(1, 200)))
    return max(mean(f, k, lambda u: 0) for k in range(1, 200)), total[f]
