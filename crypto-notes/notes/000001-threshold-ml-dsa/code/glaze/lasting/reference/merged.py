"""Section 9 of specs/glaze-lasting.md on merged blocks, under the plain and the tossed proof."""
import os
import sys

GLAZE = os.path.dirname(os.path.abspath(__file__)) + "/../.."
sys.path += [f"{GLAZE}/{x}/reference" for x in ("lasting", "joined")]
import argument
from rows import PLAIN, TOSSED, need
from pool import *
from glaze_tossed import T, T48, node
import columned


class Pool(Pool):
    """The plain form. width counts the lanes of Check."""
    width, layout = 5, argument.MERGED

    def named(p):
        r, store = p.group.row, p.stores[0]
        need(r.kind in (PLAIN, TOSSED), "the form")
        return task(b"glaze/lp", p.group.g, p.set, H("pool-task", b"".join(le(x, 4) for x in (*p.sizes, p.width)), le(r.far, 8), p.group.sn, store.name, store.form.bytes).read(64))

    def session(p, place, secret): return columned.Session(p.stores[place], p.set, p.opened, p.groups, p.sid, secret, p.width)
    def block(p, b): return Block(p, b)

    def drawn(p, start, i):
        d = H("list", start, p.sid, le(i, 2))
        return d.read(32), d.read(32), [d.read(32) for _ in range(p.blocks)]

    def grown(p, place, b): return argument.Block(p.layout, p.context(place, b), p.seats[place].seeds[b], p.keys[place].kappa, None)

    def leaves(p, place, b, block):
        """What the leaves hold, their digests and the root of their tree."""
        s, first = p.seats[place], b * p.l.per
        held = [dict(a=s.fixed[a][1], j=s.fixed[a][2], j2=s.fixed[a][3], E=[s.E[a]], mu=list(s.mu[b])) for a in range(first, first + p.l.per)]
        leaves = [block.leaf(first + k, x) for k, x in enumerate(held)]
        return dict(block=block, held=held, leaves=leaves, root=J.root_of(leaves, J.leaf_node(p.context(place, b)), bytes(48)))

    def committed(p, place, b):
        block = p.grown(place, b)
        x = Named(**p.leaves(place, b, block))
        x.node = J.R("block", string(p.context(place, b)), block.tested(), x.root).read(48)
        return x


class Tossed(Pool):
    seeded, width, layout = 4, 3, argument.MERGED_TOSSED

    def first(p):
        for a, s in enumerate(p.seats):
            s.grown = [p.grown(a, b) for b in range(p.blocks)]
        return [b"".join(x.root for x in s.grown) + T("early-commit", p.sid, le(i, 2), s.more).read(64) for i, s in zip(p.set, p.seats)]

    def third(p):
        p.entries = [p.listed(a) for a in p.places]
        return p.entries

    def extra(p, number): return [s.more if number == 1 else s.secret for s in p.seats]
    def block(p, b): return TossedBlock(p, b)

    def tossed(p, number, dg):
        if number == 1:
            p.early = T("early", p.group.g, p.group.sn, dg, b"".join(s.more for s in p.seats)).read(64)
        else:
            super().tossed(1, dg)

    def committed(p, place, b):
        s, ctx = p.seats[place], p.context(place, b)
        x = Named(**p.leaves(place, b, s.grown[b]), gamma=argument.gamma(p.layout, p.early, ctx), r=T("call-secret", ctx, s.seeds[b]).read(32))
        x.half = T48("half", ctx, x.block.tested(x.gamma), x.root)
        x.node = node(ctx, x.half, x.r)
        return x


def path(leaves, k, join):
    level, out = leaves + [bytes(48)] * (-len(leaves) % 2 ** (len(leaves) - 1).bit_length()), b""
    while len(level) > 1:
        out, level, k = out + level[k ^ 1], [join(*level[i:i + 2]) for i in range(0, len(level), 2)], k // 2
    return out


class Block(Block):
    def statement(b, place):
        p, r, i, ct = b.pool, b.pool.group.row, b.pool.set[place], b.pick[1]
        binding = H("statement", b.content, p.digest(b.b), le(i, 2), le(b.k, 2), ct, b.five(place), r.record).read(64)
        return {"row": r, "ctx": p.context(place, b.b), "a": b.a, "c": J.C.ball(ct, r.tau), "O": draws.rotation(p.toss, i, b.b), "shifts": J.shifts(p.toss, i, b.a),
                "o": b.o[place], "l": list(b.l[place]), "lambda": b.lam, "binding": binding}

    def proved(b, k, group, fresh):
        """The request, and what each member proves. It keeps statements, blocks and paths."""
        p, request = b.pool, b.called(k, group, fresh)
        b.told, b.own = [b.statement(a) for a in p.places], [s.blocks[b.b] for s in p.seats]
        b.paths = [path(x.leaves, k, J.leaf_node(p.context(a, b.b))) for a, x in enumerate(b.own)]
        return b.all(request), [x.block.prove(b.told[a], x.held[k], b.signers[a].radius[k], b.coins[a]) for a, x in enumerate(b.own)]

    def root(b, place, leaf): return J.up(leaf, b.k, J.cut(b.paths[place], 48), J.leaf_node(b.pool.context(place, b.b)))

    def answer(b, sent, proofs, view):
        """The requests for Answer and the responses, after the tests of Check."""
        p = b.pool
        for x in p.by:
            x.accept(toward(sent, x.i))
        framed = [le(len(x + y), 2) + x + y for x, y in zip(b.paths, proofs)]
        before = lambda a: b"".join(framed[(a - 1 - i) % len(p.set)] for i in range(p.group.row.T - 1))
        return [b.head + rising(toward(sent, i)) + before(a) for a, i in enumerate(p.set)], b.respond(view)

    def call(b, k, group, fresh):
        p, (requests, proofs) = b.pool, b.proved(k, group, fresh)
        yield requests, [pack(b.l[a], 44) + pack(b.df[a], 44) + b.paths[a] + proofs[a] for a in p.places]
        view = b.view()
        sent = b.check(view)
        yield b.all(b.head + b.links + b.sums), [rising(x) for x in sent.values()]
        for a in p.places:
            block, leaf = argument.verify(p.layout, b.told[a], proofs[a])
            need(J.R("block", string(p.context(a, b.b)), block, b.root(a, leaf)).read(48) == b.own[a].node, "the kept node")
        yield b.answer(sent, proofs, view)


class TossedBlock(Block):
    def call(b, k, group, fresh):
        p, (requests, fixed) = b.pool, b.proved(k, group, fresh)
        yield requests, [pack(b.l[a], 44) + fixed[a][1] + pack(b.df[a], 44) for a in p.places]
        ms = b"".join(m for _, m in fixed)
        view, pairs = b.view(ms), [x.r + x.half for x in b.own]
        yield b.all(b.head + b.links + ms + b.sums), pairs
        listed = [J.cut(x, 48)[b.b] for x in p.entries]
        need(all(node(p.context(a, b.b), x[32:], x[:32]) == listed[a] for a, x in enumerate(pairs)), "a kept node")
        secrets = b"".join(x[:32] for x in pairs)
        places = [argument.positions(p.layout, p.sid, b.b, view, secrets, i) for i in p.set]
        sent = b.check(H("tossed-lanes", p.sid, le(b.b, 4), view, secrets).read(64))
        proofs = [fixed[a][0] + x.block.second(places[a]) for a, x in enumerate(b.own)]
        yield b.all(b.head + b"".join(pairs)), [rising(sent[i]) + b.paths[a] + proofs[a] for a, i in enumerate(p.set)]
        for a, x in enumerate(b.own):
            block, leaf, m = argument.verify(p.layout, b.told[a], proofs[a], x.block.root, x.gamma, places[a])
            need(m == fixed[a][1] and T48("half", p.context(a, b.b), block, b.root(a, leaf)) == x.half, "the string m or the half")
        yield b.answer(sent, proofs, view)
