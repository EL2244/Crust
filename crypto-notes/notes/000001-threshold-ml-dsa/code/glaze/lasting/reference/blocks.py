#!/usr/bin/env python3
"""Sections 8 and 9: one merged block, the strings of signing, and whole runs on the keys, stores and seeds of the tests.

Run: python3 blocks.py FILE   for relation.txt or signing.txt of ../vectors. It forms each line and exits 0 if all agree.
"""
import os
import sys
from multiprocessing import Pool as Workers

import merged
from merged import *
from desk import Desk
from lab import ONLINE, Meter, seeds
import glaze_groups
import keys

SEEDS, text = seeds("glaze-lasting/vectors"), lambda x: " ".join(map(str, x))
MEMBERS = 0, 4, 5, 6, 7, 8, 9


def relation():
    r, d = glaze_groups.row(142), J.Raw("glaze-lasting/vectors", string(b"relation"))
    seed, sid, binding, c = d.read(64), d.read(64), d.read(64), [0] * 256
    while sum(map(abs, c)) < 60:
        c[d.below(256)] = 1 - 2 * d.below(2)  # the sign is drawn first
    kappa = [d.below(81) - 40 for _ in range(128)]
    kappa[0], z = isqrt(r.b**2 // 100), obj(draws.normal(d) for _ in range(257))
    a, j = (((z << 96) // isqrt(z.dot(z)) + 2**83) >> 84).astype(np.int64), [d.u64() % 32, d.u64() % 32]
    shifts, O = J.shifts(seed, 3, 5), draws.rotation(seed, 3, 0)
    radius, kc, f = (draws.radius(d, *j, shifts) + 2**85) >> 86, J.mul(kappa + [0] + [-v for v in kappa[:0:-1]], c), O @ a
    n1 = (int(kc @ f[:256]) + isqrt(r.b**2 - int(kc @ kc)) * int(f[256]) + 2**19) >> 20
    E, *more = (d.below(P) for _ in range(9))
    mu, lam, ctx, own = more[:4], more[4:], J.context(sid, 3, 0), d.read(32)
    link, score = [(x + y * E) % P for x, y in zip(mu, lam)], (E + r.C - radius * (r.m0 * n1 + r.m1 * radius) + 12345) % P
    yield "numbers", text((r.m0, r.m1, r.b, r.C, r.slack, r.N1))
    yield from zip(("toss seed", "context", "binding", "block seed"), (x.hex() for x in (seed, ctx, binding, own)))
    yield from zip(("c", "kappa", "a"), map(text, (c, kappa, a)))
    yield "j, j', shifts, radius", f"{j} {shifts} {radius}"
    yield "E, mu, lambda, link, score", pack([E, *mu, *lam, *link, score], 44).hex()
    st = {"row": r, "ctx": ctx, "a": 5, "c": c, "O": O, "shifts": shifts, "o": score, "l": link, "lambda": lam, "binding": binding}
    held, e, b = dict(a=a, j=j[0], j2=j[1], E=[E], mu=mu), argument.MERGE, argument.Block(argument.MERGED, ctx, own, kappa)
    entries, (later, bits) = np.zeros(2096, np.int64), argument.witness(st, kappa, held, radius)
    entries[:128], entries[e["leaf"]], entries[e["later"]] = argument.hat(kappa), argument.array([*a, *j, E, *mu]), later
    entries[e["bits"]:] = np.append(bits, argument.key_bits(kappa))
    yield "entries digest, with zero for y", digest(pack(entries, 44))
    block, leaf, proof = b.tested(), b.leaf(5, held), b.prove(st, held, radius, b"\7" * 32)
    assert argument.verify(b.l, st, proof) == (block, leaf)
    yield from (("leaf", leaf.hex()), ("plain block", block.hex()), ("plain cap digest", digest(b.cap)), ("plain proof bytes", str(len(proof))))
    yield from (("plain proof, first 96 bytes", proof[:96].hex()), ("plain proof digest", digest(proof)))
    b = argument.Block(argument.MERGED_TOSSED, ctx, own, kappa)
    gamma, places = argument.gamma(b.l, b"\1" * 64, ctx), argument.positions(b.l, sid, 0, b"\2" * 64, b"\3" * 64, 3)
    block, (first, m) = b.tested(gamma), b.prove(st, held, radius, b"\7" * 32)
    proof = first + b.second(places)
    assert argument.verify(b.l, st, proof, b.root, gamma, places) == (block, leaf, m)
    yield from (("tossed root", b.root.hex()), ("coefficients digest, early seed 01", digest(pack(gamma.ravel(), 44))), ("tossed block", block.hex()))
    yield from (("positions, view 02, two secrets 03", str(places)), ("string m", m.hex()), ("tossed proof bytes", str(len(proof))))
    yield from (("first part digest", digest(first)), ("tossed proof digest", digest(proof)))


class Tossed(merged.Tossed):
    layout = argument.MERGED_TOSSED


def dealt(r):
    """The key, and share, rest, scale and pair keys by party, from the first deal that passes."""
    if r.N == r.T:
        pieces, _, pairs, kappa = J.deal(r, bytes(32))
        return sum(map(np.array, pieces)), [(np.array(x), np.array(x)) for x in pieces], 1, kappa, lambda i, j: pairs[i, j]
    for first in range(4):
        seed = J.D("deal-list", bytes([first]) + SEEDS("deal", 0, 0, 1) * 31, r.record, le(2**r.size - 1, 4))
        s, held, D = keys.big(r, seed, range(r.size))
        kappa = [J.key_check(r, rest, D) for _, rest in held]
        if None not in kappa:
            return s, held, D, kappa, lambda i, j: J.H("test-pairs", seed, le(i, 8), le(j, 8)).read(32)


def on_groups(kind):
    """The same on row 148, for the second listed set of the tests, from the first deal."""
    G = glaze_groups
    c = G.Class([148], sorted([G.mask(range(7)), G.mask(MEMBERS)]), *(kind, 192) * (kind != PLAIN))
    record, stores, shares, s = G.deal(c, b"\5" * 64, SEEDS("deal", 0, 0, 64), MEMBERS, under=keys.RHO)
    kid, (sid, salt), held, pairs = G.H("id", record).read(64), J.cut(record[142:270], 64), [], {}
    for i in MEMBERS:
        by, seeds = J.cut(stores[i][:32 * (c.N - 1)], 32), J.cut(stores[i][32 * (c.N - 1):-112 - 640 * c.rows[0].l], 32)
        held.append(((c.D * G.lagrange(i, MEMBERS) % G.PP * shares[i]).reshape(-1, N), G.Party(c, i, sid, salt, seeds[0], seeds[1:]).rest(MEMBERS)))
        by.insert(i, G.H("own", kid, le(i, 2), b"".join(by)).read(32))
        pairs.update({(min(i, j), max(i, j)): x for j, x in enumerate(by)})
    return c.rows[0], (s, held, c.D, [G.check(c.rows[0], rest, c.D) for _, rest in held], lambda i, j: pairs[i, j])


def run(number, kind, per_block, blocks, seed):
    """The tests change the size of a block, and on rows 148 and 211 level and window, after the name of the steering is formed."""
    r = J.Row(number, (kind, 192))
    r, (s, held, D, kappa, pair) = on_groups(kind) if number == 148 else (r, dealt(r))
    members = MEMBERS if number == 148 else range(r.size)
    g = keys.group(r, keys.RHO, keys.image(r, keys.RHO, s))
    r.kind, r.chain, r.comb, r.Kb = kind, J.TABLE[number][15], J.TABLE[number][17], per_block
    r.record = r.record[:136] + le(per_block, 8) + r.record[144:]
    if number != 207:
        r.level, r.window = 0, P
    own = [Named(i=i, set=members, row=r, g=g.g, share=keys.centred(share), rest=rest, scale=D, kappa=kappa, pairs=[pair(min(i, j), max(i, j)) for j in range(r.N)])
           for i, (share, rest), kappa in zip(members, held, kappa)]
    by = {k.i: k.pairs for k in own}
    stores = columned.dealt(2, 3, r.T, [by.get(i) for i in range(members[-1] + 1)], seed)
    stores, desk = [stores[i] for i in members], Desk(Meter(r.N), SEEDS, 1)
    desk.meter.begin(ONLINE)
    pool = lambda count, fresh: (Tossed if kind == TOSSED else Pool)(g, own, stores, blocks, 2, True, count, fresh)
    signature = desk.first(pool, b"m")
    lines = [desk.pool.task.hex(), desk.text(), desk.meter.transcript(), digest(signature)]
    if number == 207:
        desk.further(b"m", 1)
        signature = desk.first(pool, b"m", desk.number + 1)
        lines += [desk.text(), desk.meter.transcript(), digest(signature)]
    return lines


def signing():
    x = lambda byte: bytes([byte]) * 64
    d = J.Raw("glaze-lasting/link", strings((x(1), le(7, 4))))
    yield "lambda', toss 1, attempt 7", text(d.below(P) for _ in range(4))
    yield "content, sid 1, toss 2, block 3, set 0 2 5, mu 4, bound 5", Signer.content_of(Named(pool=Named(sid=x(1), toss=x(2), set=(0, 2, 5)), b=3, mu=x(4), bound=x(5))).hex()
    yield "V1, content 1, dg 2, k 3, group 4, scores 5 6 7", H("first-view", x(1), x(2), le(3, 2), le(4, 2), pack([5, 6, 7], 44)).read(64).hex()
    yield "V, V1 1, parts a, b, c", Block.view(Named(V1=x(1), links=b"a", sums=b"c"), b"b").hex()
    yield "vw, sid 1, block 2, V 3, secrets a", H("tossed-lanes", x(1), le(2, 4), x(3), b"a").read(64).hex()
    yield "label, V 1", H("label", x(1)).read(64).hex()
    with Workers(6) as workers:
        made = workers.starmap(run, [(*x, kind, *y) for x, y in (((207,), (4, 3, bytes(32))), ((211,), (2, 2, b"\1" * 32)), ((148,), (2, 2, b"\1" * 32))) for kind in (PLAIN, TOSSED)])
    for name, lines in zip(("plain", "tossed"), made):
        yield from zip((f"{what}, {name}" for what in ("task", "run", "transcript", "signature")), lines)
    for name, lines in zip(("plain", "tossed"), made[2:]):
        yield from zip((f"{what} on row 211, {name}" for what in ("transcript", "signature")), lines[2:])
    for name, lines in zip(("plain", "tossed"), made):
        yield from zip((f"{what} with later blocks and pools, {name}" for what in ("run", "transcript", "signature")), lines[4:])
    for name, lines in zip(("plain", "tossed"), made[4:]):
        yield from zip((f"{what} on row 148, set {text(MEMBERS)}, {name}" for what in ("transcript", "signature")), lines[2:])


def lines(given): return relation() if "leaf" in given else signing()


if __name__ == "__main__":
    judge(dict(relation="__main__", signing="__main__"))
