"""The summed proof of the signers with one dealer, for leaders_inputs_toy.py (section 2.6 of proofs/nunatak.md).

Two levels of three blocks over a prime field of 16 bits. Pads are ideal: the coordinator sees sums only. The signers 1 and 2 of four cheat.
"""
from functools import reduce

import numpy as np

from _inputs_kit import Party, Refused, step

P, L, S = 65521, 3, (1, 2, 3, 4)
NODES = (list(range(1, 2 * L)), list(range(2 * L + 1)))


def at(xs, ys, z): return sum(reduce(lambda w, a: w * ((z - a) * pow(x - a, -1, P) % P) % P, [a for a in xs if a != x], y) for x, y in zip(xs, ys)) % P
def blocks(X, z): return [at(range(1, L + 1), X[i::L], z) for i in range(L)]
def whole(i, part, claim): return [part[x] if x != L else (claim - sum(part[y] for y in range(1, L))) % P for x in NODES[i]]


def fold(body, coins):
    """The part of the last pair that these dealt values give."""
    z = body["mask"]
    for i, c in enumerate(coins):
        z = at(NODES[i], whole(i, body["s"][i], z), c)
    return at(range(L + 1), [body["u0"]] + blocks(body["U"], coins[0]), coins[1]), z


def deal(n):
    r = lambda k=None: int(n.rng.integers(P)) if k is None else [r() for _ in range(k)]
    body = {j: dict(U=r(L * L), mask=r(), u0=r(), s=[{x: r() for x in ns if x != L} for ns in NODES], coin=r(2), key=r(2), pad=r(3), tags={}) for j in S}
    n.met.add("a key for each sum")
    for b in body.values() if "a key for each sum" in n.drop else ():
        b["key"][1] = b["key"][0]
    coins = [sum(b["coin"][i] for b in body.values()) % P for i in (0, 1)]
    pair = [sum(x) % P for x in zip(*[fold(b, coins) for b in body.values()])]
    for v in S:
        k, pad = body[v]["key"], body[v]["pad"]
        for i, tag in enumerate((k[0] * coins[0], k[0] * coins[1], k[0] * pair[0] + k[1] * pair[1])):
            parts = r(len(S) - 1)
            for j, x in zip(S, parts + [(tag + pad[i] - sum(parts)) % P]):
                body[j]["tags"][i, v] = x
    return body, pair


class Prover(Party):
    def holds(s, i, tag, *x): return (tag + s.b["tags"][i, s.name] - s.b["pad"][i] - sum(k * y for k, y in zip(s.b["key"], x))) % P == 0
    def tags(s, i): return {v: s.b["tags"][i, v] for v in S if v != s.name}
    def terms(s, i, G): return {x: (G(x) - y) % P for x, y in s.b["s"][i].items()}

    @step("body", "V", "v0", "pair?")
    def dealt(s, body, V, v0, pair=None):
        s.net.met.add("pair after the coin")
        s.b, s.V, s.v0, s.pair, s.levels, s.coins = body, V, v0, pair, [], []
        return (sum(u * v for u, v in zip(body["U"], V)) - body["mask"]) % P

    @step("total")
    def told(s, total):
        s.z = total
        return s.terms(0, lambda x: sum(u * v for u, v in zip(blocks(s.b["U"], x), blocks(s.V, x))))

    @step("sums")
    def level(s, sums):
        s.levels.append(sums)
        return ()

    @step("i")
    def coin(s, i):
        s.need(coin_in_turn=len(s.levels) > i)
        return s.b["coin"][i], s.tags(i)

    @step("coin", "tag")
    def folded(s, coin, tag):
        i = len(s.coins)
        if not s.corrupt and not s.holds(i, tag, coin):
            raise Refused("base")
        s.coins.append(coin)
        s.z = at(NODES[i], whole(i, s.levels[i], s.z), coin)
        if i:
            return fold(s.b, s.coins), s.tags(2)
        s.V = [s.v0] + blocks(s.V, coin)
        U = [s.b["u0"]] + blocks(s.b["U"], coin)
        return s.terms(1, lambda x: at(range(L + 1), U, x) * at(range(L + 1), s.V, x))

    @step("pair", "tag")
    def last(s, pair, tag):
        s.need(tag_on_the_pair=s.holds(2, tag, *pair), proof_of_signers=(pair[0] * at(range(L + 1), s.V, s.coins[1]) - pair[1] - s.z) % P == 0)
        return True


def summed(n, how):
    """The cheaters shift one sum by 1. Gives True if both honest signers pass."""
    body, pair = deal(n)
    who, V, v0, err = {j: Prover(n, j, j < 3) for j in S}, [int(x) for x in n.rng.integers(P, size=L * L)], int(n.rng.integers(P)), int(how != "honest")
    add = lambda out: {x: sum(m[x] for m in out) % P for x in out[0]}
    toward = lambda out, v: sum(m[1][v] for j, m in out.items() if j != v) % P
    ahead = dict(pair=pair) if "pair after the coin" in n.drop else {}
    total = (sum(p.dealt(body=body[j], V=V, v0=v0, **ahead) for j, p in who.items()) + err) % P
    sums = add([p.told(total=total) for p in who.values()])
    [p.level(sums=sums) for p in who.values()]
    out = {j: p.coin(i=0) for j, p in who.items()}
    c = sum(m[0] for m in out.values()) % P
    sums = add([p.folded(coin=c, tag=toward(out, j)) for j, p in who.items()])
    err, me, roots = err * at(NODES[0], [int(x == L) for x in NODES[0]], c) % P, who[1], [int(n.rng.integers(P))]
    early = {j: p.coin(i=1) for j, p in who.items()} if how == "early" else {}
    if early and None not in early.values():
        roots = [sum(m[0] for m in early.values()) % P]
    if how == "ahead" and me.pair:
        Z = np.arange(P, dtype=np.int64)
        roots = [int(z) for z in Z[(me.pair[0] * at(range(L + 1), me.V, Z) - me.pair[1] - at(NODES[1], whole(1, sums, me.z - err), Z)) % P == 0]]
    if how in ("early", "ahead"):
        E = lambda x: reduce(lambda a, b: a * (x - b) % P, roots, 1)
        k = err * pow(sum(E(x) for x in range(1, L + 1)), -1, P) % P
        sums = {x: (y + k * E(x)) % P for x, y in sums.items()}
    [p.level(sums=sums) for p in who.values()]
    out = {j: p.coin(i=1) for j, p in who.items()}
    c = sum(m[0] for m in out.values()) % P
    out = {j: p.folded(coin=c, tag=toward(out, j)) for j, p in who.items()}
    u, z = (sum(m[0][i] for m in out.values()) % P for i in (0, 1))
    if how == "shift":
        z = (u * at(range(L + 1), me.V, c) - me.z) % P
    if how == "both":
        v = at(range(L + 1), me.V, c)
        d = (z + me.z - u * v) * pow(v + 1, -1, P) % P
        u, z = (u + d) % P, (z - d) % P
    return all(who[j].last(pair=(u, z), tag=toward(out, j)) for j in (3, 4))
