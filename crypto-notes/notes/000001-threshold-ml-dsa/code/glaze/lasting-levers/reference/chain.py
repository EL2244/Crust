"""Section 5 of specs/glaze-lasting-levers.md: the rounds of a pool, the chain with folds and words, the call on crossed coins, and the driver of the tests."""
from carried import *
import crossed
import desk
import pools
from pools import Channel, J, sign, task, xor


class Pool(pools.Pool):
    def __init__(p, group, keys, stores, blocks, groups, levers, count, fresh):
        """levers are the number of the class, the tree and one block ahead."""
        r, p.group, p.keys, p.stores, p.blocks, p.groups, p.set = group.row, group, keys, stores, blocks, groups, list(keys[0].set)
        (number, tree, p.ahead), p.places = levers, range(len(p.set))
        p.l = l = crossed.Layout(r.Kb, blocks, groups, r.chain, r.comb, tree)
        l.coins = r.Kb * blocks
        J.need(blocks >= 1 and 1 <= groups <= 64 and 4 <= r.chain <= 23 and l.n7 <= l.ns and N * l.samples <= ring.CLASSES[number][0], "the layout")
        J.need(l.R <= 4 or not p.ahead, "one block ahead")
        p.plan = Plan(number, l.samples, [(j, j) for j in range(l.samples)] + l.crosses, l.last, groups, len(p.set))
        sizes = b"".join(le(x, 4) for x in (blocks, r.Kb, groups, r.chain, l.d, tree, number, p.ahead))
        parts = task(b"glaze/lv", group.g, p.set, V("pool-task", sizes, le(r.far, 8), group.sn, stores[0].name, stores[0].form.bytes).read(64))
        p.task = strings(parts)
        p.starts = [p.started(sign.hedge(k, 16, p.task + le(count, 8), fresh(k.i))).read(256) for k in keys]
        p.c = Channel(parts, p.set, lambda i, j: keys[p.set.index(i)].pairs[j], [(x[:64], x[64:128]) for x in p.starts])
        p.takes, p.idle, p.over, p.closed, p.ready, p.squares, p.forms, p.t = False, False, False, set(), {}, {}, {}, {}

    def fold(p, data): p.c.dg = V("fold", p.c.dg, data).read(64)
    def slot(p, x, *name): return x.slots[p.l.at[name]]

    def product(p, ps, a, b):
        """The entry of the product of two values at their slot number."""
        a, b = p.l.at[a], p.l.at[b]
        return ps[p.plan.products.index((a // N, b // N)), a % N]

    def seat(p, place, x):
        d, l, a = p.drawn(p.starts[place][128:192], p.set[place]), p.l, slots(x.ph)
        at = [l.at[k, l.nq] for k in range(l.coins)] + [l.at["mu", b, j] for b in range(p.blocks) for j in range(4)]
        shares = (a[at] + p.zero(place, "glaze-lasting/coin-pad", len(at), p.sid)) % P
        return Named(sid=p.sid, set=p.set, secret=d[0], seeds=d[2], E=shares[:l.coins], mu=shares[l.coins:].reshape(-1, 4))

    def sources(p, ps, b): return obj(p.product(ps, (k, s), (k, s)) for k in range(b * p.l.per, (b + 1) * p.l.per) for s in range(p.l.ns))

    def program(p, b, squares):
        """The shares of the openings of a block, by round and place. It keeps formulas and opened values."""
        l, by_round = p.l, {r: [] for r in range(1, p.l.R + 2)}
        for k, q in zip(range(b * l.per, (b + 1) * l.per), squares.reshape(-1, l.ns)):
            value = lambda a, x: int(a == 0) if x == "one" else p.slot(p.by[a], k, x) if isinstance(x, int) else p.product(
                p.by[a].ps, *([(k, l.ns + x[1])] * 2 if x[0] == "sq" else [(k, x[1]), (k, x[2])]))
            shares = []
            opening = lambda j, f: shares.append([sum(c * value(a, x) for x, c in f.items()) % P for a in p.places]) or sum(shares[j]) % P
            assert all(x and crossed.square(x) for x in q)
            p.squares[k], p.forms[k] = list(q), crossed.coin(l, list(q), opening, far=p.group.row.far)
            p.t[k] = [sum(x) % P for x in shares]
            for (r, _), x in zip(p.forms[k], shares):
                by_round[r].append(x)
        return list(by_round.values())

    def spares(p):
        sp = lambda g, lane, i: ("sp", g, lane, i)
        return [[(sum(w * p.product(x.ps, sp(g, lane, i), sp(g, lane, i)) for i, w in enumerate(p.l.w)) - p.slot(x, *sp(g, lane, p.l.nq))) % P for x in p.by]
                for g in range(p.groups) for lane in range(5)]

    def rounds(p):
        """Each step takes the word, and gives the replies that are due and the messages that answer them, by place."""
        c, join, all = p.c, b"".join, lambda x: [x for _ in p.places]
        nonces = c.nonces()
        yield all(p.task), nonces
        c.take(join(nonces))
        p.sid, dg, commitments = c.sid, c.dg, c.commitments(1)
        p.by = [Session(p.stores[a], p.set, p.plan, p.sid, p.starts[a][192:]) for a in p.places]
        sent, listed, framed = zip(*[x.upload(dg) for x in p.by])
        p.seats = [p.seat(a, x) for a, x in enumerate(p.by)]
        entries, framed = p.first(), dict(zip(p.set, framed))
        yield all(join(nonces)), [commitments[a] + entries[a] + listed[a] + sent[a] + rising(framed[i]) for a, i in enumerate(p.set)]
        common, (sums, quotients) = join(commitments) + join(entries) + join(listed), p.plan.sums(sent)
        c.take(common)
        p.fold(sums)
        for a, x in enumerate(p.by):
            x.uploaded(dg, sums, quotients[a], dict(zip(p.set, listed)), toward(framed, x.i))
        due, dg = [common + sums + quotients[a] + rising(toward(framed, i)) for a, i in enumerate(p.set)], c.dg
        rnd = [c.coin(a, b"toss-rnd", 1) for a in p.places]
        echoes, common, private = c.echo(b"toss-1", [x + s.secret for x, s in zip(rnd, p.seats)])
        z = [x.project(dg) for x in p.by] if p.plan.hashed else all(b"")
        yield due, [x + y for x, y in zip(echoes, z)]
        opened = [xor(c.listed[a][0], c.mask(a, 1, x)) for a, x in enumerate(rnd)]
        assert not any(num(x[:64]) for x in opened)
        ts = toss(p.sid, 1, le(sum(num(x[64:]) for x in opened) % 2**512, 64), 0, 0).read(64)
        p.tossed(1, dg)
        if not p.plan.hashed:
            c.take(common)
            z = [x.project(ts) for x in p.by]
            yield [common + x for x in private], z
            common, private = b"", all(b"")
        common += [x.projected(z) for x in p.by][0]
        c.take(common)
        dg = c.dg
        early = {x.i: x.early(ts, dg) for x in p.by}
        yield [common + x for x in private], [rising(x) for x in early.values()]
        for x in p.by:
            x.tested(dg, toward(early, x.i))
        c.take(b"")
        yield from p.chain(5 - p.plan.hashed, [rising(toward(early, i)) for i in p.set], [x.multiply(dg) for x in p.by])

    def chain(p, round, due, bits):
        c, (less, carries), steps = p.c, p.plan.carries(bits), {}
        opening, first = list(range(min(2, p.blocks) if p.ahead else p.blocks)), round
        while not p.over:
            count = p.l.per * p.l.ns
            squares = [[(p.sources(x.ps, b) + p.zero(a, "glaze-levers/square", count, le(b, 4), c.dg)) % P for b in opening] for a, x in enumerate(p.by)]
            running = [b for b in sorted(steps) if steps[b]]
            values = sum((steps[b].pop(0) for b in running), [])
            if round == first + 1:
                spare = p.spares()
                p.spare, values = [sum(x) % P for x in spare], values + spare
            values = np.array(values, object).reshape(-1, len(p.set)).T
            sent = [np.concatenate(squares[a] + [(x + p.padded(a, round, len(x))) % P]) for a, x in enumerate(values)]
            total, later = sum(sent) % P, len(steps) + len(opening)
            if round == first:
                total[:count * len(opening)] = (total[:count * len(opening)] - np.concatenate([p.sources(less, b) for b in opening])) % P
            last = [b for b in running if not steps[b]]
            p.closed, p.takes, p.idle = p.closed | set(last), later < p.blocks, not len(total)
            word = yield due, [(bits[a] if round == first else b"") + pack(x, 44) for a, x in enumerate(sent)]
            common = pack(total, 44) + bytes([word]) * p.takes
            assert word or not p.idle
            c.take(b"")
            p.fold(common)
            due = [common + (carries[a] if round == first else b"") for a in p.places]
            for a, x in enumerate(p.by if round == first else []):
                x.multiplied(carries[a])
            steps.update({b: p.program(b, total[count * e:count * e + count]) for e, b in enumerate(opening)})
            p.ready.update({b: c.dg for b in last})
            opening, round, p.over = [later] * word, round + 1, len(p.ready) == p.blocks
        yield due, [b"" for _ in p.places]

    def digest(p, b): return p.ready[b]
    def lanes(p, a, group, view): return crossed.lanes(p.l, view, p.squares[a], p.forms[a], p.t[a])

    def differences(p, x, a, group, made):
        return obj(sum(c * p.slot(x, a, v) for v, c in f) - p.slot(x, "sp", group, lane, at) for lane, y in enumerate(made) for f, at in zip(y["form"], y["pl"]))

    def claims(p, a, group, made, df, weights, link):
        l, df, sp = p.l, df.reshape(5, -1), lambda lane, i: ("sp", group, lane, i)
        out = [([(sp(lane, at), -1)] + [((a, v), c) for v, c in f], d) for lane, x in enumerate(made) for f, at, d in zip(x["form"], x["pl"], df[lane])]
        out += [([(("mu", a // l.per, j), 1), ((a, l.nq), weights[j])], link[j]) for j in range(4)]
        for lane, x in enumerate(made):
            terms = [((a, s), -f) for s, f in enumerate(x["F"])] + [(sp(lane, at), -2 * l.w[at] * d) for at, d in zip(x["pl"], df[lane])] + [(sp(lane, l.nq), -1)]
            out.append((terms, p.spare[5 * group + lane] - x["C"] + sum(l.w[at] * d * d for at, d in zip(x["pl"], df[lane]))))
        return [([(l.at[v], c % P) for v, c in terms], y % P) for terms, y in out]


class Desk(desk.Desk):
    """A step of a block is formed after the reply that rides with it."""

    def due(d): return not d.pool.over and (d.words > 0 and d.pool.takes or not d.pool.idle)

    def step(d, *asked):
        word = d.words > 0 and d.pool.takes
        parts = [d.rounds.send(word if d.begun else None)] if d.due() else []
        d.words -= word
        parts, d.begun = parts + [x() for x in asked], True
        join = lambda side: [b"".join(x[side][p] for x in parts) for p in range(len(d.pool.set))]
        replies = join(1)
        d.meter.round(d.pool.set, join(0), lambda p, _: replies[p])

    def open(d, pool, number):
        d.pool, d.rounds, d.number, d.words, d.begun, d.at, d.group = pool, pool.rounds(), number, 0, False, 0, 0
        for _ in range(3):
            d.step()

    def sign(d, message):
        pool, fresh = d.pool, lambda ask, b: lambda i: d.seeds(ask, i, d.number << 24 | b, 32)
        while d.at < pool.blocks and d.group < pool.groups:
            stage = {b: pool.block(b) for b in range(d.at, min(pool.blocks, d.at + d.stage))}
            d.at += len(stage)
            d.step(*[lambda b=b, x=x: x.commit(fresh("Commit", b)) for b, x in stage.items()])
            d.step(*[lambda x=x: x.reveal(message) for x in stage.values()])
            d.step(*[lambda b=b, x=x: x.score(fresh("Score", b)) for b, x in stage.items()])
            while d.at - 1 not in pool.closed:
                J.need(d.due(), "no word")
                d.step()
            d.counts["blocks"] += len(stage)
            d.counts["passes"] += sum(len(x.passing()) for x in stage.values())
            best = [(b, min(x.passing(), key=lambda k: x.steered[k])) for b, x in stage.items() if x.passing()]
            called, signature = 0, None
            for b, k in sorted(best, key=lambda x: stage[x[0]].steered[x[1]])[:pool.groups - d.group]:
                called, d.counts["calls"], call = called + 1, d.counts["calls"] + 1, stage[b].call(k, d.group, fresh("Prove", b))
                for _ in range(3):
                    d.step(lambda: next(call))
                d.group, signature = d.group + 1, stage[b].signature
                if signature:
                    break
            if called < len(stage):
                d.meter.local()
            d.words += len(stage)
            if signature:
                return signature


def stored(group, keys, seed):
    """The stores of the tests, by place."""
    stores = dealt(2, 1, 2, 1, group.row.T, [Named(party=k.i, keys=k.pairs) for k in keys], seed)
    for x in stores.values():
        x.form.bytes = bytes([254, 2, 1, 2, 1])
    return list(stores.values())
