#!/usr/bin/env python3
"""Section 5: the set-up with its links and transfers, on the insecure engine, keys and seeds of the tests.

Run: python3 set_up.py FILE   for setup.txt or transfers.txt of ../vectors. It forms each line and exits 0 if all agree.
"""
import os
import sys
from multiprocessing import get_context
from types import SimpleNamespace as Named

GLAZE = os.path.dirname(os.path.abspath(__file__)) + "/../.."
sys.path.append(GLAZE + "/joined/reference")
import insecure
import form
import tied as rows
import transfers
from arrays import *
from channel import G, PRF, summed, task, xor
from coins import HALF, root
from columns import EXTEND, TOTAL, T, basis, complete, encode, hash_sums

SLOTS, LANES, FACTOR, WORKERS = 16384, 12, 13254327155855343, 4
up = lambda a, b: -(-a // b)
bound = lambda parties, n: FACTOR * (isqrt(parties << 32) + 1) // 2**16 + parties * (P + 1) // 2 + 14 * 2**23 * (isqrt(n - 1) + 1)


class Plan(form.Plan):
    def __init__(p, t, n, rank):
        super().__init__(Named(n=N * rank, nv=N * (rank + rank * (rank + 1) // 2)), t, range(n))
        assert 2 <= t <= n and 4 <= n <= 32
        p.rank, p.pairs = rank, [(j, h) for j in range(n) for h in range(j + 1, n)]

    def deals(p, d): return np.array([x for x in range(p.form.nv) if (d - x) % p.n < p.t])


class Layout:
    def __init__(l, plan):
        n, nv = plan.form.n, plan.form.nv
        l.squared, groups = up(n + nv, SLOTS), up(54 * len(plan.pairs), SLOTS)
        l.first, l.count = 4 + l.squared, 4 + l.squared + 9 * groups
        l.pairs = [(key, 3) for key in range(3)] + [(c, c) for c in range(4, l.first)]
        l.pairs += [(at + a, at + 4 + d) for at in range(l.first, l.count, 9) for a in range(4) for d in range(5)]
        l.opened = {3 + e: list(range(min(SLOTS, 2 * n - SLOTS * e))) for e in range(up(2 * n, SLOTS))}
        assert l.count <= 176 and len(l.pairs) <= 192

    def of(l, s, number):
        """The shares of a, D and a D for the pair of parties with this number, with a line for each party."""
        group, slot = (x[:, None] for x in divmod(54 * number + np.arange(54), SLOTS))
        take = lambda x, at: x[:, at, slot].reshape(len(x), -1).astype(object)
        return take(s.values, l.first + 9 * group + np.arange(4)), take(s.values, l.first + 9 * group + 4 + np.arange(5)), take(s.products, 3 + l.squared + 20 * group + np.arange(20))


class Engine(insecure.Session):
    """It keeps messages and replies by round."""

    def turn(s, *round):
        super().turn(*round)
        s.meter.log.append((round[0], s.waiting))

    def zero(s, a, label, count): return sum((1 if a < b else -1) * draw(PRF(s.key(a, b), label, s.index[min(a, b)], s.index[max(a, b)], s.dg), count, P) for b in s.others(a))


def program(s, l, plan):
    """Round 4. It gives the shares of v, of the first key, of the masks and of their products with it, and the ties."""
    n, nv, k = plan.form.n, plan.form.nv, plan.rank
    free, squares = (x.reshape(plan.n, -1)[:, :n + nv].astype(object) for x in (s.values[:, 4:l.first], s.products[:, 3:3 + l.squared]))
    opened = [int(x) for x in s.squares[3:3 + l.squared].ravel()[:2 * n]]
    assert all(x and root(x) ** 2 % P == x for x in opened)  # C7
    signs = free[:, :2 * n] * obj(pow(root(x), -1, P) for x in opened) % P
    sk = (signs[:, :n] + signs[:, n:]) * HALF % P
    hat, both = slots(sk).reshape(plan.n, k, N), [(a, b) for a in range(k) for b in range(a, k)]
    keys, masks = s.values[:, :3, :n + LANES].astype(object), s.values[:, 3, :n + LANES].astype(object)
    later = (keys[:, :, :1] - keys[:, :, 1:]).transpose(0, 2, 1).reshape(plan.n, -1)
    out = s.open(np.hstack([sk - masks[:, :n], later] + [hat[:, a] + hat[:, b] * (a != b) - free[:, 2 * n + N * e:][:, :N] for e, (a, b) in enumerate(both)]))
    ties, moves, t = out[:n], np.append(obj([0, 0, 0]), out[n:n - nv]).reshape(-1, 3).T, out[n - nv:]
    square = (np.outer(obj(a == 0 for a in s.all), t * t) + 2 * t * free[:, 2 * n:] + squares[:, 2 * n:]).reshape(plan.n, -1, N)
    at = lambda a, b: square[:, both.index((a, b))]
    tr = from_slots(np.hstack([at(a, a) if a == b else (at(a, b) - at(a, a) - at(b, b)) * HALF for a, b in both]) % P).reshape(plan.n, -1)
    return np.hstack([sk, tr]), keys[:, :, 0], masks, (s.products[:, :3, :n + LANES].astype(object) + moves * masks[:, None]) % P, ties


def times(a, b):
    """The sum of the products in F_P[Y]/(Y^3 - 7). Each argument has three lines, one for each coordinate."""
    return obj(sum(a[i].dot(b[(e - i) % 3]) * (1 if i <= e else 7) for i in range(3)) % P for e in range(3))


class Pairs(Pairs):
    def stream(p, name, a, b, count, m, *parts):
        s = p.K("glaze-lasting/" + name, a, b, *parts)
        return insecure.draw(s, count) if m == P else draw(s, count, m)  # the first gives words of 64 bits

    def pad(p, name, count, m, *parts): return sum((1 if p.i < j else -1) * p.stream(name, min(p.i, j), max(p.i, j), count, m, *parts) for j in p.others) % m


class End(transfers.End):
    """The grower has K and D, and the holder z and a, with a line of five for each transfer."""

    def string(p, t, x): return T("base", p.psid, le(t, 8), b"".join(le(v % P, 6) for v in x) + bytes(2), 32)

    def turn(p, turn, incoming=b""):
        if turn == 0:
            p.bits = [int(b) for b in transfers.bits(p.draws.bytes("base-bit", p.j, 27))]
            return pack((obj(p.bits) - p.other) % P, 44)
        if turn == 1:
            d = unpack(incoming, 44, 216)
            assert max(d) < P
            return p.runs[0].grow(p.draws.bytes("run-root", p.j, 864), [[p.string(t, p.wide[t] + (e - d[t]) * p.other[t // 4]) for e in (0, 1)] for t in range(216)])
        return super().turn(turn, incoming)


class Rows(rows.Base):
    """Steps 6 to 11 at one party. A subclass gives head, the bytes of the form. A step is 20 or 22."""
    design, hash, numbers = b"glaze/ls", staticmethod(H), pack([N, 132, 10239, 1, 12, 31, LANES, 24, 13, 18, 216], 16) + le(FACTOR, 8)

    def __init__(b, plan, pairs, draws, sid, dg, tied, Y):
        b.plan, b.pairs, b.draws, b.sid, b.i = plan, pairs, draws, sid, pairs.i
        mask = complete(draws.mod("M", 0, 22, Q), pairs.pad("mask-pad", 1, Q, dg)[0])
        b.rows = np.vstack([encode(tied), encode(Y), encode(draws.mod("M0", 0, 12, Q)), mask])
        b.listed, b.roots, b.tags, b.held = b"", {}, {}, {}

    @staticmethod
    def weigh(s, n): return draw(s, up(n, 12) + 1, Q)

    @staticmethod
    def lay(x): return np.vstack([encode(x[:-LANES]), encode(x[-LANES:]), obj([0] * 31), obj([1] * 31)])

    def over(b, step, j, x): return (x[-2] + b.first.dot(x[:-2]) if step == 20 else (b.on[j] * x).sum(0)) % Q

    def open(b, step, dg):
        """The listed entry, and the hash by partner."""
        return pack(b.over(step, b.i, b.rows)[:12 if step == 20 else 23], 132), {h: hash_sums(dg, b.i, h, [b.over(step, b.i, x)]) for h, x in b.tags.items()}

    def test(b, step, dg, entries, hashes):
        """The column tests. Step 22 gives the sum over all parties."""
        extend = rows.FIRST if step == 20 else EXTEND
        all = [unpack(x, 132, extend.shape[1]) for x in entries]
        assert max(map(max, all)) < Q
        for j, (digits, _, keys) in b.held.items():
            assert hashes[j] == hash_sums(dg, j, b.i, [(digits * extend.dot(all[j]) - b.over(step, j, keys)) % Q])
        return step == 22 and TOTAL.dot(sum(all)) % Q


on_rows = lambda *head: type("Rows", (Rows,), dict(head=bytes(head), depth=head[2], transfers=31 * head[2]))
request = lambda plan, make, g: strings(task(make.design, g, plan.members, make.hash("setup-task", bytes([plan.t]), make.head, make.numbers).read(64)))


def toss_a(plan, make, dg, total):
    """What the base reads first, and omega."""
    stream = make.hash("toss-a", dg, total)
    first, entry = make.weigh(stream, plan.form.n), lambda: next(x for x in iter(lambda: num(stream.read(4)), None) if x < 255 * (2**24 + 1)) % (2**24 + 1) - 2**23
    return first, obj(entry() for _ in range(LANES * plan.form.n)).reshape(LANES, -1)


def toss_b(plan, make, dg, total, omega):
    """chi, chi' with a line for each coordinate, and the weights of step 10 by prover, as the base lays them."""
    stream, lam = make.hash("toss-b", dg, total), basis(range(1, plan.n + 1), 0)
    chi, zero, gamma = (draw(stream, count, Q) for count in (LANES, plan.form.n, plan.n - plan.t))
    c = [lam[j] * (j + 1) * sum(g * (j + 1) ** e for e, g in enumerate(gamma)) for j in range(plan.n)]
    return chi, draw(stream, 3 * LANES, P).reshape(LANES, 3).T, [make.lay(np.append(x * chi.dot(omega) + y * zero, chi) % Q) for x, y in zip(lam, c)]


def begin(*both):
    global RUN
    RUN = both


def play(holder, grower):
    """The turns of one pair, each as the bytes before the link and the message, and what both bases keep of step 6."""
    (u, turns), out, m = RUN, [], b""
    for turn in range(turns):
        i, j = (grower, holder) if turn % 2 else (holder, grower)
        m = u.ends[i, j].turn(turn, m)
        head, step = u.bases[i].commit(j, u.ends[i, j].sending()) if turn in (4, 7) else (b"", b"")
        if step:
            u.bases[j].hold(i, *u.ends[j, i].receiving(), step)
        out.append((head, m + step))
    kept = lambda a, b: {name: getattr(u.bases[a], name)[b] for name in ("roots", "tags", "held") if b in getattr(u.bases[a], name, {})}
    return out, (kept(holder, grower), kept(grower, holder))


class Setup:
    """keys(j) lists the keys of party j, and fresh(j) gives the bytes of its start. make is a base for steps 6 to 11. A short run stops after round 11."""

    def __init__(u, plan, make, g, keys, fresh, count, short):
        u.plan, u.make, u.g, u.all, u.l, u.log, asked = plan, make, g, range(plan.n), Layout(plan), [], request(plan, make, g)
        assert count < 2**10 and all(any(fresh(j)) and all(map(any, keys(j))) and len(set(keys(j))) == plan.n for j in u.all)
        u.pairs = [Pairs(keys(j), j, u.all) for j in u.all]
        starts = [make.hash("setup-start", p.own, bytes([p.i]), asked, le(count, 8), fresh(p.i)).read(192) for p in u.pairs]
        meter = Named(round=lambda *_: None, log=u.log)
        u.s = s = Engine(meter, asked, plan.members, lambda a, b: keys(a)[b], [(x[:64], x[64:128]) for x in starts], u.l.count, u.l.pairs, u.l.opened)
        u.v, u.key, u.masks, u.macs, u.ties = program(s, u.l, plan)
        s.final()
        u.draws = [Draws(x[128:], s.sid) for x in starts]
        u.lift()
        u.links(1 if short else 8)
        if not short:
            u.claims()
            u.tie()

    def toward(u, sent): return [b"".join(sent[j][h] for j in u.plan.partners(h)) for h in u.all]
    def rising(u, sent): return [b"".join(x[h] for h in sorted(x)) for x in sent]

    def hand(u):
        """Step 1: what each party sends and gets, and the ends of all pairs."""
        p, dg, u.ends, K = u.plan, u.s.dg, {}, {(j, h): u.draws[j].mod("K", h, 1080, P) for j in u.all for h in u.plan.holders(j)}
        shares, sent, got = {pair: u.l.of(u.s, number) for number, pair in enumerate(p.pairs)}, [{} for _ in u.all], []
        for h in u.all:
            vectors = []
            for i in u.all:
                pad, parts = iter(u.pairs[i].pad("hand-pad", 1080 * len(p.growers(h)), P, dg, bytes([h])).reshape(-1, 1080)), []
                for j in p.partners(h):
                    a, D, aD = (x[i] for x in shares[min(j, h), max(j, h)])
                    parts += [D] if p.grows(h, j) else [a, aD + next(pad) + K[j, h] * (i == j)]
                vectors.append(np.concatenate(parts))
            cover = lambda at, i: u.pairs[at].stream("hand-cover", i, h, len(vectors[h]), P, dg)
            covered = {i: (vectors[i] + cover(i, i)) % P for i in p.partners(h)}
            total = sum(covered.values()) % P
            for i, x in covered.items():
                sent[i][h] = pack(x, 44)
            got.append(pack(total, 44))
            clear, at = (total + vectors[h] - sum(cover(h, i) for i in covered)) % P, 0
            for j in p.partners(h):
                wide, other = (K[h, j], clear[at:at + 270].reshape(54, 5)) if p.grows(h, j) else (clear[at + 216:at + 1296], clear[at:at + 216])
                u.ends[h, j] = End(u.s.sid, h, j, p.grows(h, j), u.make.transfers, u.draws[h], wide.reshape(216, 5), other)
                at += 270 if p.grows(h, j) else 1296
        for j, h in K:  # z = K + a D
            assert not any((u.ends[h, j].wide - u.ends[j, h].wide - u.ends[h, j].other[:, None] * u.ends[j, h].other.repeat(4, 0)).ravel() % P)
        return u.rising(sent), got

    def lift(u):
        """Round 10, and step 3 on the digest after it."""
        p, s, nv = u.plan, u.s, u.plan.form.nv
        w, lifted = [d.chain("w", 0, CHAINS["w"], len(p.deals(i))) for i, d in enumerate(u.draws)], []
        for i in u.all:
            x = u.v[i] + u.pairs[i].pad("lift-pad", nv, P, s.dg)
            x[p.deals(i)] += w[i]
            lifted.append(x % P)
        (beside, back), listed, o = u.hand(), [x[3 * 128:] for x in s.commitments(5)], sum(lifted) % P
        s.turn([pack(x, 44) + y + z for x, y, z in zip(lifted, listed, beside)], pack(o, 44) + b"".join(listed), back)
        sums, u.shares, u.dealt = np.zeros((p.n, nv), object), np.array([cen(o, P)] * p.n), [b""] * p.n
        for d in u.all:
            own, after = p.deals(d), p.checkers(d)
            part = lambda name, at, j: u.pairs[at].stream(name, d, j, len(own), Q, s.dg)
            known = np.array([-w[d]] + [part("point", d, j) for j in after])
            value = lambda j: basis([0] + [x + 1 for x in after], j + 1).dot(known)
            u.shares[d, own] += value(d)
            for j in p.partners(d):
                if j in after:
                    u.shares[j, own] += part("point", j, j)
                    continue
                sent = (value(j) + part("deal-cover", d, j)) % Q
                u.dealt[d] += pack(sent, 132)
                sums[j, own] += sent
                u.shares[j, own] -= part("deal-cover", j, j)
        u.sums, u.shares = [pack(x % Q, 132) * (p.n > p.t) for x in sums], (u.shares + sums) % Q
        assert not any((basis(range(p.n - p.t + 1, p.n + 1), 0).dot(u.shares[-p.t:]) - cen(u.v.sum(0), P)) % Q)

    def links(u, turns):
        """The rounds from 11 on."""
        p, s, n = u.plan, u.s, u.plan.form.n
        u.Y = [near(d.chain("g", 0, CHAINS["tie"], LANES), u.masks[i, n:]) for i, d in enumerate(u.draws)]
        u.bases = [u.make(p, u.pairs[i], u.draws[i], s.sid, s.dg, u.shares[i][:n], u.Y[i] % Q) for i in u.all]
        entries = [b.listed for b in u.bases]
        for b in u.bases:
            b.keep(entries)
        both = [(h, j) for h in u.all for j in p.growers(h)]
        with get_context("fork").Pool(WORKERS, begin, (u, turns)) as workers:
            made = dict(zip(both, workers.starmap(play, both)))
        for (h, j), (_, kept) in made.items():
            for (a, b), parts in zip(((h, j), (j, h)), kept):
                for name, x in parts.items():
                    getattr(u.bases[a], name)[b] = x
        for turn in range(turns):
            sent = [{h: b"" for h in p.partners(j)} for j in u.all]
            for pair, (messages, _) in made.items():
                (i, j), (head, m) = pair[::1 - 2 * (turn % 2)], messages[turn]
                linked = transfers.link(u.pairs[i], p, s.sid, j, 11 + turn, s.dg, m)
                assert transfers.unlink(u.pairs[j], p, s.sid, i, 11 + turn, s.dg, linked) == m
                sent[i][j] = head + linked
            listed = [x * (turn == 1) for x in entries]
            before, back = (u.dealt, u.sums) if turn == 0 else (listed, [b""] * p.n)
            s.turn([x + y for x, y in zip(before, u.rising(sent))], b"".join(listed), [x + y for x, y in zip(back, u.toward(sent))], not listed[0])

    def opened(u, step):
        """Entries, the hashes under their tags, and what the tests give."""
        dg = u.s.dg
        entries, hashes = zip(*[b.open(step, dg) for b in u.bases])
        sent = [{h: m + u.pairs[j].tag(j, h, step, dg, m) for h, m in x.items()} for j, x in enumerate(hashes)]
        assert all(m[64:] == u.pairs[h].tag(j, h, step, dg, m[:64]) for j, x in enumerate(sent) for h, m in x.items())
        return entries, sent, [b.test(step, dg, entries, {j: sent[j][h][:64] for j in u.plan.partners(h)}) for h, b in enumerate(u.bases)]

    def claims(u):
        """Rounds 19 and 20."""
        p, s, n = u.plan, u.s, u.plan.form.n
        total = s.tossed(4)
        (first, u.omega), lam = toss_a(p, u.make, s.dg, total), basis(range(1, p.n + 1), 0)
        for b in u.bases:
            b.first = first
        claims = [pack((lam[i] * u.omega.dot(u.shares[i][:n]) + u.Y[i] + u.pairs[i].pad("claim-pad", LANES, Q, s.dg)) % Q, 132) for i in u.all]
        (entries, sent, _), thirds = u.opened(20), [unpack(x, 44, 3 * LANES) for x in claims]
        u.W = cen(sum(thirds).reshape(LANES, 3).dot(obj([1, 2**44, 2**88])), Q)
        assert max(abs(u.W)) <= bound(p.n, n)
        s.turn([x + y + z for x, y, z in zip(entries, claims, u.rising(sent))], b"".join(entries) + summed(thirds, 44), u.toward(sent))

    def tie(u):
        """Rounds 21 to 23."""
        p, s, n = u.plan, u.s, u.plan.form.n
        total = s.tossed(5)
        chi, other, on = toss_b(p, u.make, s.dg, total, u.omega)
        for b in u.bases:
            b.on = on
        entries, sent, sums = u.opened(22)
        assert all(x == chi.dot(u.W) % Q for x in sums)
        a = np.hstack([other.dot(u.omega), other]) % P
        constant = (a[:, :n].dot(u.ties) - other.dot(u.W)) % P
        checks = [pack((times(a, u.macs[i]) + times(constant[:, None], u.key[i][:, None]) + s.zero(i, "check", 3)) % P, 44) for i in u.all]
        rnd = [PRF(PRF(hk, "coins", st, s.sid, b"check").read(64), "draw", b"check-rnd", le(0, 2), s.dg, x).read(64) for (hk, st), x in zip(s.starts, checks)]
        mask = lambda i: G("commit", s.sid, s.index[i], b"key-open", rnd[i]).read(81)
        listed = [xor(mask(i), bytes(64) + x) for i, x in enumerate(checks)]
        out, common, tags = s.echo(b"key-commit", listed)
        s.turn([x + y + z for x, y, z in zip(out, entries, u.rising(sent))], common + b"".join(entries), [x + y for x, y in zip(tags, u.toward(sent))])
        s.turn(*s.echo(b"key-open", rnd))
        read = [xor(mask(i), x) for i, x in enumerate(listed)]
        assert not any(any(x[:64]) for x in read) and not any(sum(unpack(x[64:], 44, 3) for x in read) % P)  # C5 and C6


def run(label, t, n, make, count=0, short=False):
    """The lines of a run on this count of earlier starts."""
    name = f"plain {t} of {n}" + f", count {count}," * (count > 0)
    g, stream = b"\7" * 64, lambda a, b: TurboSHAKE256.new(data=b"\3" * 32 + bytes([a, b]) + b"pair key", domain=1).read(32)
    keys = lambda i: [stream(min(i, j), max(i, j)) for j in range(n)]
    u = Setup(Plan(t, n, make.head[1]), make, g, keys, lambda i: fixed(f"{label}/set-up/set-up/{i}", count, 64), count, short)
    for round, (sent, replies) in enumerate(u.log):
        yield f"{name} messages {round}", digest(b"".join(sent))
        yield f"{name} replies {round}", digest(b"".join(replies))
    if not short:
        yield f"{name} name", u.s.dg.hex()
        yield from ((f"{name} store {i}", digest(b.store(g, n, u.s.dg, u.shares[i])[0])) for i, b in enumerate(u.bases))


def whole(label, full, forms, ones, more):
    """The lines of setup.txt. forms holds the bases of the first two runs, ones names the lines on the tie, and more lists the runs after them."""
    for t, n in ((7, 10), (13, 19), (17, 25), (17, 32)):
        yield f"task {t} of {n}", request(Plan(t, n, 32), full, b"\7" * 64).hex()
        yield f"bound {n}", str(bound(n, 8192))
    for (t, n), make in zip(((3, 5), (4, 4)), forms):
        yield from run(label, t, n, make)
    for t, n in ((17, 25), (2, 32)):
        plan, toss = Plan(t, n, 32), (b"\7" * 64, b"\6" * 64)
        on = toss_b(plan, full, *toss, toss_a(plan, full, *toss)[1])[2]
        yield f"{t} of {n}, {ones}, at the full form, with the digest 64 bytes 7 and the total 64 bytes 6 in both tosses", digest(pack([x.sum(0) % Q for x in on], 132))
    for x in more:
        yield from run(label, *x)


def turns():
    """The lines of transfers.txt."""
    sid, plan = b"\x08" * 64, Plan(2, 4, 1)
    yield "psid", transfers.psid(sid, 1, 0).hex()
    pairs = Pairs([fixed("pair", 64 * min(1, j) + max(1, j), 32) for j in range(4)], 1, range(4))
    yield "link 1 to 2", transfers.link(pairs, plan, sid, 2, 11, b"\3" * 64, b"a message").hex()
    dealer, draws = Draws(fixed("dealer", 1, 64), sid), [Draws(fixed("end", 2 + i, 64), sid) for i in (0, 1)]
    a, D, K = dealer.mod("a", 0, 216, P), dealer.mod("d", 0, 270, P).reshape(54, 5), dealer.mod("k", 0, 1080, P).reshape(216, 5)
    ends, last = (End(sid, 0, 1, False, 341, draws[1], K + a[:, None] * D.repeat(4, 0), a), End(sid, 1, 0, True, 341, draws[0], K, D)), b""
    for turn in range(8):
        last = ends[turn % 2].turn(turn, last)
        if turn < 7:
            yield f"turn {turn}", digest(last) if turn in (1, 4) else last.hex()
    for name, end, other in (("grower", ends[1], ends[0]), ("holder", ends[0], ends[1])):
        both, (choices, picked) = end.sending(), end.receiving()
        assert all(x[e] == y for x, e, y in zip(other.sending(), choices, picked))
        yield name + " first pair", b"".join(both[0]).hex()
        yield name + " pairs", digest(b"".join(sum(both, ())))
        yield name + " choices", bytes(choices).hex()
        yield name + " picked", digest(b"".join(picked))


def lines(given):
    forms, ones = (on_rows(255, 2, 3), on_rows(255, 1, 2)), "R_j at all columns by party, if each row is 1 there"
    more = (17, 27, on_rows(255, 10, 1), 3, True), (13, 19, on_rows(255, 1, 1))
    return turns() if "psid" in given else whole("glaze-lasting", on_rows(1, 32, 11), forms, ones, more)


if __name__ == "__main__":
    judge(dict(setup="__main__", transfers="__main__"))
