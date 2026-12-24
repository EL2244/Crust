"""Section 9: the rounds of a pool, and the steps of a block that all kinds of proof share. All members run together."""
import os
import sys
from types import SimpleNamespace as Named

GLAZE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", "..")
sys.path += [os.path.join(GLAZE, x, "reference") for x in ("lasting", "joined")]
import draws
import sign
from arrays import *
from channel import PRF, Channel, summed, task, xor
from coins import Layout, claims, coin, lanes
from sign import J

rising = lambda parts: b"".join(parts[h] for h in sorted(parts))
toward = lambda sent, h: {j: m[h] for j, m in sent.items() if j != h}


class Pool:
    """keys and stores go by place. A kind of pool names its task, start, draws, sessions, nodes and blocks."""
    seeded = 2

    def __init__(p, group, keys, stores, blocks, groups, tree, count, fresh):
        r, p.group, p.keys, p.stores, p.blocks, p.groups, p.tree, p.set = group.row, group, keys, stores, blocks, groups, tree, list(keys[0].set)
        p.l = l = Layout(r.Kb, blocks, groups, r.chain, r.comb, tree)
        assert blocks >= 1 and 1 <= groups <= 64 and 4 <= r.chain <= 23 and l.used <= 16384 and l.n7 <= l.ns and r.T <= len(p.set) <= 32
        p.opened = np.zeros(-(-l.used // N) * N, bool)
        p.opened[[l.a(k, s) for k in range(l.coins) for s in range(l.ns)]] = True
        p.sizes, p.places = (blocks, r.Kb, groups, r.chain, l.d, tree), range(len(p.set))
        parts = p.named()
        p.task = strings(parts)
        p.starts = [p.started(sign.hedge(k, 16, p.task + le(count, 8), fresh(k.i))).read(256) for k in keys]
        p.c = Channel(parts, p.set, lambda i, j: keys[p.set.index(i)].pairs[j], [(x[:64], x[64:128]) for x in p.starts])

    def started(p, hedged): return H("pool-coins", hedged)
    def beside_nonces(p): return [b"" for _ in p.places], [b"" for _ in p.places]
    def context(p, place, b): return J.context(p.sid, p.set[place], b)

    def zero(p, place, label, count, *parts):
        """A share of zero modulo P."""
        pairs = p.by[place].pairs
        return sum((1 if pairs.i < j else -1) * draw(pairs.K(label, min(pairs.i, j), max(pairs.i, j), *parts), count, P) for j in pairs.others) % P

    def seat(p, place, x):
        """The secret of Toss, the seeds of blocks and the padded shares."""
        d, l, a = p.drawn(p.starts[place][128:192], p.set[place]), p.l, slots(x.ph)
        shares = (np.append(a[[l.a(k, l.nq) for k in range(l.coins)]], a[l.mu(0, 0):l.mu(l.blocks, 0)]) + p.zero(place, "glaze-lasting/coin-pad", l.coins + 4 * l.blocks, p.sid)) % P
        return Named(sid=p.sid, set=p.set, secret=d[0], more=d[1], seeds=d[2], E=shares[:l.coins], mu=shares[l.coins:].reshape(-1, 4))

    def listed(p, place):
        """The entry of List. It keeps the nodes."""
        s = p.seats[place]
        s.fixed = {a: draws.fix(p.context(place, a // p.l.per), s.seeds[a // p.l.per], a) for a in range(p.l.coins)}
        s.blocks = [p.committed(place, b) for b in range(p.blocks)]
        return b"".join(x.node for x in s.blocks) + J.D("toss-commit", p.sid, le(p.set[place], 2), s.secret)

    def first(p): return [p.listed(a) for a in p.places]  # the entries of round 1
    def third(p): return [b"" for _ in p.places]  # those of round 3
    def extra(p, number): return [s.secret * (number == 1) for s in p.seats]  # what the echo of a toss carries beside the opening

    def tossed(p, number, dg):
        """The seeds that the echo of this toss gives, on the digest under it."""
        if number == 1:
            p.toss = J.D("toss", p.group.g, p.group.sn, dg, b"".join(s.secret for s in p.seats))
            for s in p.seats:
                s.toss = p.toss

    def echo(p, number):
        c, dg = p.c, p.c.dg
        rnd = [c.coin(a, b"toss-rnd", number) for a in p.places]
        sent, common, private = c.echo(b"toss-%d" % number, [x + y for x, y in zip(rnd, p.extra(number))])
        opened = [xor(c.listed[a][number - 1], c.mask(a, number, x)) for a, x in enumerate(rnd)]
        assert all(x[:64] == bytes(64) for x in opened)
        c.take(common)
        p.tossed(number, dg)
        return sent, [common + x for x in private], le(sum(num(x[64:]) for x in opened) % 2**512, 64)

    def program(p, back):
        """The shares of all openings by round, as lists by place. It keeps formulas, opened values and spare sums."""
        l, by_round, p.forms, p.t = p.l, {r: [] for r in range(1, p.l.R + 2)}, [], []
        p.squares = [[back[l.a(k, s)] for s in range(l.ns)] for k in range(l.coins)]
        for k in range(l.coins):
            value = lambda a, x: int(a == 0) if x == "one" else p.by[a].slots[l.a(k, l.nq)] if x == "u" else p.by[a].squares[l.a(k, l.ns + x[1])] if isinstance(x, tuple) else p.by[a].slots[l.a(k, x)]
            shares = []
            opening = lambda j, f: shares.append([sum(c * value(a, x) for x, c in f.items()) % P for a in p.places]) or sum(shares[j]) % P
            assert all(p.squares[k])
            p.forms.append(coin(l, p.squares[k], opening, p.group.row.far))
            p.t.append([sum(x) % P for x in shares])
            for (r, _), x in zip(p.forms[k], shares):
                by_round[r].append(x)
        spare = [[(sum(w * x.squares[l.spare(g, lane, i)] for i, w in enumerate(l.w)) - x.slots[l.spare(g, lane, l.nq)]) % P for x in p.by] for g in range(l.groups) for lane in range(5)]
        p.spare = [sum(x) % P for x in spare]
        by_round[1] += spare
        return [np.array(x, object).T for x in by_round.values()]

    def digest(p, b): return p.dg
    def offset(p, a): return p.t[a][-1]
    def lanes(p, a, group, view): return lanes(p.l, a, group, view, p.squares[a], p.forms[a], p.t[a])

    def differences(p, x, a, group, made):
        """The shares of df in the session x, before the pad."""
        return obj(y["sc"][s] * x.slots[p.l.a(a, s)] - x.slots[p.l.spare(group, lane, y["pl"][s])] for lane, y in enumerate(made) for s in range(p.l.nq))

    def claims(p, a, group, made, df, weights, link): return claims(p.l, a, group, made, df.reshape(5, -1), p.spare, weights, link)

    def padded(p, a, round, count):
        c = p.c
        return sum((1 if a < b else -1) * draw(PRF(c.key(a, b), "prep", c.index[min(a, b)], c.index[max(a, b)], le(round, 2), c.dg), count, P) for b in c.others(a))

    def rounds(p):
        """Messages and replies by place, and whether the round is the last."""
        c, join = p.c, b"".join
        nonces, (more, handed) = c.nonces(), p.beside_nonces()
        yield [x + y for x, y in zip(nonces, more)], [join(nonces) + x for x in handed], False
        c.take(join(nonces))
        p.sid, dg, commitments = c.sid, c.dg, c.commitments(2)
        p.by = [p.session(a, p.starts[a][192:]) for a in p.places]
        sums, listed, framed = zip(*[x.upload(dg) for x in p.by])
        p.seats = [p.seat(a, x) for a, x in enumerate(p.by)]
        entries, framed = p.first(), dict(zip(p.set, framed))
        common = join(commitments) + join(entries) + summed(sums, 75) + join(listed)
        yield [commitments[a] + entries[a] + pack(sums[a], 75) + listed[a] + rising(framed[i]) for a, i in enumerate(p.set)], [common + rising(toward(framed, i)) for i in p.set], False
        c.take(common)
        for x in p.by:
            x.uploaded(dg, sum(sums), dict(zip(p.set, listed)), toward(framed, x.i))
        *both, total = p.echo(1)
        yield *both, False
        entries, sent = p.third(), [x.project(total, c.dg) for x in p.by]
        common = join(entries) + [x.projected(sent) for x in p.by][0]
        yield [x + y for x, y in zip(entries, sent)], [common for _ in p.places], False
        c.take(common)
        *both, total = p.echo(2)
        yield *both, False
        dg = c.dg
        sent = {x.i: x.early(total, dg) for x in p.by}
        yield [rising(x) for x in sent.values()], [rising(toward(sent, i)) for i in p.set], False
        for x in p.by:
            x.tested(dg, toward(sent, x.i))
        c.take(b"")
        bits, sent = bt(len(p.set)), [x.multiply(dg) for x in p.by]
        back = decode(sum(sent) % 2**bits, bits)
        common = pack(back[p.opened], 44)
        yield [pack(x, bits) for x in sent], [common + pack(back[~p.opened & (np.arange(len(back)) % len(p.set) == a)], 44) for a in p.places], False
        c.take(common)
        for x in p.by:
            x.multiplied(back)
        for r, shares in enumerate(p.program(back)):
            sent, common = [pack((x + p.padded(a, 7 + r, len(x))) % P, 44) for a, x in enumerate(shares)], pack(shares.sum(0) % P, 44)
            c.take(common)
            p.dg = c.dg
            yield sent, [common for _ in p.places], r == p.l.R


class Signer(sign.Block):
    def content_of(s): return H("content", s.pool.sid, s.pool.toss, le(s.b, 4), b"".join(le(i, 2) for i in s.pool.set), s.mu, s.bound).read(64)


class Block:
    """Commit, Reveal and Score, and the parts of a call that no proof changes. Each step gives requests and replies by place."""

    def __init__(b, pool, number):
        b.pool, b.b, b.first, b.signature = pool, number, number * pool.l.per, None
        b.signers, b.all = [Signer(pool.group, k, s, number) for k, s in zip(pool.keys, pool.seats)], lambda x: [x for _ in pool.places]

    def commit(b, fresh):
        b.head = sign.commit_request(b.pool.seats[0], b.b)
        replies = [s.commit(b.head, fresh(i)) for s, i in zip(b.signers, b.pool.set)]
        b.desk = sign.Desk(b.pool.group, b.pool.seats[0], b.b, replies)
        return b.all(b.head), replies

    def reveal(b, message):
        request = b.desk.reveal_request()
        b.message, b.seeds = message, [s.reveal(request, message) for s in b.signers]
        return b.all(request), b.seeds

    def score(b, fresh):
        request = b.desk.score_request(b.message, b.seeds)
        replies = [s.score(request, fresh(i)) for s, i in zip(b.signers, b.pool.set)]
        b.desk.take_scores(replies)
        b.steered = b.desk.steered
        return b.all(request), replies

    def passing(b): return b.desk.passing([b.pool.offset(b.first + k) for k in range(b.pool.l.per)])

    def called(b, k, group, fresh):
        """The request for Prove or Fix. It keeps the bytes of the call, scores, links, the first view, lanes and the shares of df."""
        p, a = b.pool, b.first + k
        request, d = b.desk.prove_request(k) + le(group, 2), J.Raw("glaze-lasting/link", strings((p.toss, le(a, 4))))
        b.k, b.a, b.group, b.lam = k, a, group, [d.below(P) for _ in range(4)]
        seen = [s.called(request[:-2], p.offset(a)) for s in b.signers]
        (_, b.pick, scores, b.o), b.content = seen[0], b.signers[0].content
        b.coins, b.l = [s.coins(4, request, fresh(i)) for s, i in zip(b.signers, p.set)], [(s.mu[b.b] + obj(b.lam) * s.E[a]) % P for s in p.seats]
        b.V1 = H("first-view", b.content, p.digest(b.b), le(k, 2), le(group, 2), scores).read(64)
        b.made = p.lanes(a, group, b.V1)
        own = [p.differences(x, a, group, b.made) for x in p.by]
        b.df = [(x + p.zero(place, "glaze-lasting/difference", len(x), b.V1)) % P for place, x in enumerate(own)]
        b.links, b.sums = b"".join(pack(x, 44) for x in b.l), pack(sum(b.df) % P, 44)
        return request

    def five(b, place): return pack([b.o[place], *b.l[place]], 44)
    def view(b, strings_m=b""): return H("second-view", b.V1, b.links, strings_m, b.sums).read(64)

    def check(b, vw):
        """The messages of Check by sender and receiver."""
        found = b.pool.claims(b.a, b.group, b.made, sum(b.df) % P, b.lam, sum(b.l))
        return {x.i: x.check(b.group, found, vw) for x in b.pool.by}

    def respond(b, view):
        replies = [s.respond(b.k, H("label", view).read(64)) for s in b.signers]
        b.signature = b.desk.combine(b.k, replies)
        return replies
