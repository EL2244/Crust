"""Section 8 of specs/glaze-lasting-samples.md: List on leaves of samples, Prove, Weigh and Answer."""
import score
from pool import *

S = score.S


class Pool(Pool):
    def started(p, hedged): return S("pool-coins", hedged)
    def block(p, b): return Block(p, b)

    def drawn(p, start, i):
        d = S("list", start, p.sid, le(i, 2))
        return d.read(32), None, [d.read(32) for _ in range(p.blocks)]

    def committed(p, place, b):
        s, bits = p.seats[place], lambda j: [j >> e & 1 for e in range(5)]
        leaf = lambda a: obj([*s.fixed[a][1], *p.keys[place].kappa, *bits(s.fixed[a][2]), *bits(s.fixed[a][3]), s.E[a], *s.mu[b]])
        return score.Block(p.stores[place].sid, p.context(place, b), s.seeds[b], p.stores[place].os, {a: leaf(a) for a in range(b * p.l.per, (b + 1) * p.l.per)})


class Block(Block):
    def statement(b, place):
        p, r, i, ct = b.pool, b.pool.group.row, b.pool.set[place], b.pick[1]
        name = S("statement", b.content, p.digest(b.b), le(i, 2), le(b.k, 2), ct, b.five(place), r.record).read(64)
        return score.Statement(r, p.context(place, b.b), b.a, J.C.ball(ct, r.tau), p.toss, draws.rotation(p.toss, i, b.b), J.shifts(p.toss, i, b.a), b.lam, b.o[place], b.l[place], name)

    def call(b, k, group, fresh):
        p, count = b.pool, len(b.pool.set)
        request, others, depth = b.called(k, group, fresh), range(p.group.row.T - 1), (p.l.per - 1).bit_length()
        told, listed, handed = [b.statement(a) for a in p.places], [], []
        for a, x in enumerate(p.by):
            after, own = [p.set[(a + 1 + i) % count] for i in others], p.seats[a].blocks[b.b]
            part, context, each = own.prove(told[a], own.path(k), b.signers[a].radius[k], b.coins[a], [(h, x.toward[h].long) for h in after])
            listed.append(part)
            handed.append([le(len(m) + 32, 2) + x.hand(h, 13, context, m) for h, m in zip(after, each)])
        yield b.all(request), [pack(b.l[a], 44) + pack(b.df[a], 44) + listed[a] + b"".join(handed[a]) for a in p.places]
        view = b.view()
        sent = b.check(view)
        yield b.all(b.head + b.links + b.sums), [rising(x) for x in sent.values()]
        opened, seen = zip(*[score.read(told[a], depth, listed[a]) for a in p.places])
        assert all(score.node(s.ctx, J.up(leaf, k, path, J.leaf_node(s.ctx))) == x.blocks[b.b].node for s, (path, leaf), x in zip(told, opened, p.seats))
        for a, x in enumerate(p.by):
            for i in others:
                j, end = (a - 1 - i) % count, x.on[p.set[(a - 1 - i) % count]]
                assert score.test(told[j], p.stores[a].sid, seen[j], x.i, i, x.handed(p.set[j], 13, seen[j][-1], handed[j][i][2:]), end.digits, end.long)
            x.accept(toward(sent, x.i))
        before = lambda a, part: b"".join(part((a - 1 - i) % count, i) for i in others)
        yield [b.head + rising(toward(sent, i)) + before(a, lambda j, _: listed[j]) + before(a, lambda j, i: handed[j][i]) for a, i in enumerate(p.set)], b.respond(view)
