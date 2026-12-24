"""A keeper: sections 8 to 11 of specs/ogive.md, with the caps of section 13. A failed check raises Abort."""
from group import GATE, LINK, P, SEAL, bits, dec, enc, field, fips, mask, members, np, values, w2, words
from core import F, TAG, Reader, Record, accept, le, num, pack, require, scale, split, times, xor


def read_list(b):
    r = Reader(b)
    x = Record(name=r.take(16), S=r.number(2), approvers=r.number(2), w=r.number(1))
    names = [x.name] + [r.take(16) for _ in range(r.number(1))]
    listed = [(r.number(1), r.number(2)) for _ in range(r.number(1))]
    require(1 <= len(listed) <= 64 and all(n < len(names) for n, _ in listed), "L1")
    x.places, x.ctx, x.msg = [(names[n], j) for n, j in listed], r.take(r.number(1)), r.rest()
    return x


class Keeper:
    """One party under one gid. Pools and lists go by name, and blocks and free attempts by name of the pool and index."""

    def __init__(s, a):
        s.a, s.g, s.i = a, a.g, a.i
        s.names, s.pools, s.blocks, s.free, s.lists = set(), {}, {}, {}, {}

    def key(s, l): return s.a.keys[l]
    def attempts(s): return len(s.free) + sum(b.K for b in s.blocks.values()) + sum(len(x.listed) for x in s.lists.values())

    def keep(s, o):
        require((o.gid, o.i) == (s.g.gid, s.i) and o.name not in s.names and len(s.pools) < 16 and len(s.names) < 65536, "not kept")
        g, pieces = s.g, s.a.pieces
        o.X = {G: g.triple(pieces, o.S, o.places[(G + 2) % 3]) if g.three else scale(g.P, *pieces.values()) for G in o.own}
        s.names.add(o.name)
        s.pools[o.name] = o

    def forget(s, name):
        """Ends a pool."""
        s.pools.pop(name, None)
        s.blocks = {at: b for at, b in s.blocks.items() if at[0] != name}
        s.free = {at: x for at, x in s.free.items() if at[0] != name}
        s.lists = {at: x for at, x in s.lists.items() if x.o.name != name and all(y.o.name != name for y in x.listed)}

    def close(s, name): s.lists.pop(name, None)
    def drop_blocks(s): s.blocks = {}

    # Blocks.

    def draw(s, o, G, j):
        g, name, nonce = s.g, [o.toss, w2(j)], s.g.nonce(o.heads[G], o.toss, j)
        if not g.three:
            return nonce and Record(y=nonce[0], w=nonce[1], coins=words(o.stream(G, b"accept", [w2(j)], 512)))
        noise = g.noise(o.stream(G, b"score-pad", name, 5320), o.stream(G, b"dither", name, 8))
        return nonce and noise and Record(y=nonce[0], w=nonce[1], noise=noise)

    def coded(s, p, a, bracket):
        """Part(p) on the vectors a of the own groups."""
        h = {G: np.split(x, 2) for G, x in a.items()}
        if not s.g.three:
            return bracket(h[p // 2][p % 2])
        return [lambda: bracket(h[0][0] + h[2][0]) - bracket(h[2][1]), lambda: bracket(h[0][1] + h[1][1]) - bracket(h[1][0]), lambda: bracket(h[1][0]) + bracket(h[2][1])][p]()

    def link(s, o, j): return o.stream(o.p // 2, b"link", [w2(j)], 32)

    def commit(s, request):
        g, o, a, K = s.g, s.pools.get(request[:16]), num(request[16:18]), num(request[18:])
        require(len(request) == 19 and o and 1 <= K <= 64 and a >= o.next and a + K <= o.J, "B0")
        require(len(s.blocks) < 16 and s.attempts() + K <= 1024, "caps")
        o.next, sd = a + K, F(s.key(s.i), TAG, 0, g.H(b"token", [g.gid, o.pid, w2(a), w2(K), w2(s.i)]))[:48]
        cm, pads = o.commitment(a, K, s.i, sd)
        drawn = [{G: s.draw(o, G, j) for G in o.own} for j in range(a, a + K)]
        if not all(x for y in drawn for x in y.values()):
            s.forget(o.name)
            require(False, "a draw failed")
        out = cm + b"".join(enc(g.P, s.coded(o.p, {G: x[G].w for G in x}, g.bracket) + pad) for x, pad in zip(drawn, pads))
        if not g.three:
            mate = o.places[o.p ^ 2]
            out += xor(s.link(o, mate), F(s.key(mate), LINK, s.i, o.pid)[:32])
        s.blocks[o.name, a] = Record(o=o, a=a, K=K, sd=sd, cm=cm, drawn=drawn, ct=None)
        return out

    def block(s, request):
        """Takes the block out."""
        require(len(request) >= 19, "too short")
        b = s.blocks.pop((request[:16], num(request[16:18])), None)
        require(b and b.K == request[18], "no such block")
        return b, b.o, Reader(request[19:])

    def open(s, request):
        g, (b, o, r) = s.g, s.block(request)
        b.cms, b.total, link = r.take(64 * len(o.places)), r.take(2 * b.K * g.P.half), r.take(32 * (not g.three))
        r.done()
        require(not b.ct and split(b.cms, 64)[o.p] == b.cm and (not o.link or link == o.taken), "B1")
        for x in split(b.total, g.P.half):
            dec(g.P, x)
        b.ct, others = o.content(b.a, b.K, b.cms, b.total), [o.places[x] for x in g.partners(o.p)]
        if link and not o.link:
            mate = o.places[o.p ^ 2]
            o.taken, o.link = link, xor(link, F(s.key(mate), LINK, mate, o.pid)[:32])
        s.blocks[o.name, b.a] = b
        return xor(b.sd, *[F(s.key(l), GATE, l, b.ct)[:48] for l in others]) + b"".join(F(s.key(l), GATE, s.i, b.ct)[:48] for l in others)

    def take(s, request):
        b, o, r = s.block(request)
        require(b.ct, "B2")
        for m, w in enumerate(o.opened(b.a, b.K, b.cms, b.total, r.rest())):
            s.free[o.name, b.a + m] = Record(o=o, j=b.a + m, ct=b.ct, w=w, drawn=b.drawn[m])
        return b""

    # Lists. In each step x is the list and o the pool that it names.

    def half(s, x, G, l): return x.o.stream(G, b"half", [x.d1, w2(l)], 32)
    def across(s, x, link): return s.g.H(b"across", [link, x.d1], 32)

    def list(s, request, approved=None):
        """approved is what the application approves: did, gid, the party, S, ctx and msg."""
        g, x = s.g, read_list(request)
        o = x.o = s.pools.get(x.name)
        require(o and x.S == o.S and not x.approvers & ~x.S and len(members(x.approvers)) == g.T, "L1")
        require((1 <= x.w <= 8 if g.form == b"slots" else x.w == 0) and (g.three or o.link), "L1")
        require(len(set(x.places)) == len(x.places) and all(at in s.free and s.free[at].o.S == x.S for at in x.places), "L2")
        require(approved == (g.did, g.gid, s.i, x.S, x.ctx, x.msg) if approved else not x.approvers >> s.i - 1 & 1, "L3")
        x.mu = fips.message_hash(g.pk, x.ctx, x.msg)
        x.d1 = x.d = x.pb = o.digest(x.approvers, x.w, x.mu, [s.free[at] for at in x.places])
        require(x.d1[:16] not in s.lists and len(s.lists) < 16, "an open list of this name, or the cap")
        x.listed, x.done, x.coin, x.last, x.bodies = [s.free.pop(at) for at in x.places], 0, None, "list", {}
        s.lists[x.d1[:16]] = x
        return b"".join(s.half(x, G, s.i) for G in o.own) + (b"" if g.three else s.across(x, o.link))

    def decline(s, request):
        x = read_list(request)
        for at in x.places:
            if at in s.free and s.free[at].o.S == x.S:
                del s.free[at]
        return b""

    def taken(s, request, three):
        """Takes the list out. Only a step that passes puts it back."""
        x = s.lists.pop(request[:16], None)
        require(x and three == s.g.three, "no such list")
        return x, x.o, Reader(request[16:])

    def picks(s, x, n):
        x.done += n
        return [y for k in range(x.done - n, x.done) if (y := s.g.pick(x.mu, x.listed[k].w, x.coin, x.d1, k))]

    def z(s, x, G, y, weight): return (x.listed[y.k].drawn[G].y[:1280] + weight * times(y.c, x.o.X[G][:1280])) % P
    def frees(s, x, k): s.free.update({(y.o.name, y.j): y for y in x.listed[k + 1:]})

    # Three signers.

    def claim(s, x, told, claimed, count):
        g, p = s.g, x.o.p
        o = {**x.values, (p + 1) % 3: values(told, len(x.stage), g.P.bits)}
        pc = {G: sum((x.kits[G][k][1] >> (sum(o[y][k] for y in o) + g.P.lo) % g.P.G & 1) << k for k in range(count)) for G in x.o.own}
        pc[(p + 1) % 3] = claimed ^ pc[p] ^ pc[(p - 1) % 3]
        x.d = g.H(b"claim", [x.d] + [bytes(o[y]) for y in range(3)] + [w2(count), le(claimed, 8)] + [le(pc[y], 8) for y in range(3)])

    def score(s, request):
        g, (x, o, r) = s.g, s.taken(request, True)
        n, kit, tail, led, held, size = r.number(1), r.number(2), r.rest(), o.p, (o.p - 1) % 3, g.P.G
        require(x.last != "release", "a Score after Release")
        if x.coin is None:
            require(len(tail) == 96 and all(split(tail, 32)[G] == xor(s.half(x, G, o.places[G]), s.half(x, G, o.places[(G + 1) % 3])) for G in o.own), "L4")
            x.coin = tail
            x.d = x.d2 = g.H(b"opened", [x.d1, x.coin])
        else:
            s.claim(x, tail, 0, len(x.stage))
        require(1 <= n <= len(x.listed) - x.done and kit >= o.counter and kit + n <= o.K, "S1")
        x.pb, x.stage = g.H(b"asked", [x.pb, request]), s.picks(x, n)
        m = len(x.stage)
        x.kits, o.counter = {G: o.kits[G][kit:kit + m] for G in o.own}, kit + m
        o.kits = {G: [None] * o.counter + o.kits[G][o.counter:] for G in o.own}
        x.d = g.H(b"stage", [x.d, w2(n), w2(kit), b"".join(y.ctilde for y in x.stage)])
        drawn = [x.listed[y.k].drawn for y in x.stage]
        x.values = {G: [(x.kits[G][k][0] + g.count(drawn[k][G].y, times(y.c, o.X[G]), *drawn[k][G].noise)) % size for k, y in enumerate(x.stage)] for G in o.own}
        W = lambda G, tag, count: words(o.stream(G, tag, [x.d], 8 * count))
        veil = lambda G, k: o.stream(G, b"veil", [x.d2, w2(x.stage[k].k), w2(kit + k)], 1)[0]
        e = {G: [y >> k + 1 << k + 1 | (G == 0) << k for k, y in enumerate(W(G, b"hide", m))] for G in o.own}
        cancel = [y >> k + 1 << k + 1 for k, y in enumerate(W(led, b"cancel", m))]
        chi = [cancel[k] | (sum(y >> k & 1 for y in cancel[:k]) & 1) << k for k in range(m)]
        eta, psi = [a ^ b for a, b in zip(*[W(G, b"zero", m * (size + 1)) for G in o.own])], {G: W(G, b"row", m * size) for G in o.own}
        out = [(x.values[led][k] + veil(led, k), g.P.bits) for k in range(m)] + [(veil(held, k), g.P.bits) for k in range(m)]
        for k in range(m):
            for y in range(size):
                v = (x.values[led][k] + x.values[held][k] + y + g.P.lo) % size
                b0, b1 = (x.kits[G][k][1] >> v & 1 for G in (led, held))
                out.append(((b0 * (e[led][k] ^ e[held][k]) ^ b1 * e[led][k] ^ eta[(size + 1) * k + v] ^ chi[k] ^ psi[led][size * k + y]) >> k, m - k))
            out.append(((psi[held][size * k + x.values[led][k]] ^ eta[(size + 1) * k + size]) >> k, m - k))
        x.last, s.lists[request[:16]] = "score", x
        return bits(out)

    def release(s, request):
        g, (x, o, r) = s.g, s.taken(request, True)
        k = r.number(1)
        require(x.last == "score" and 1 <= k <= len(x.stage), "S2")
        s.claim(x, r.rest(), 1 << k - 1, k)
        lb, x.pb, x.called = g.H(b"call", [x.d, w2(k)]), g.H(b"asked", [x.pb, request]), x.stage[k - 1]
        key = lambda l, owner: F(s.key(o.places[l]), SEAL, owner, lb)[:32]
        x.seal = xor(*[key(l, s.i) for l in g.partners(o.p)])
        m = s.coded(o.p, {G: s.z(x, G, x.called, 699049) for G in o.own}, lambda y: y) + (1 - 2 * (o.p == 2)) * mask(g.H(b"blind", [o.common, lb], 6400))
        x.last, s.lists[request[:16]] = "release", x
        return pack((m + mask(g.H(b"mask", [x.pb, w2(s.i), x.seal], 6400))) % P, 20) + b"".join(
            xor(key(l, o.places[l]), o.stream((l + 1) % 3, b"cover", [lb], 32)) for l in g.partners(o.p))

    def reclaim(s, request):
        x, o, r = s.taken(request, True)
        require(x.last == "release" and r.rest() == x.seal, "S3")
        return s.frees(x, x.called.k) or b""

    # Two pairs.

    def flag(s, x, y):
        r, G = s.g.P, x.o.p // 2
        row, drawn = Record(L=1, n1=1280, places=[Record(lnMZ=r.lnMZ, Z=64 * r.V)]), x.listed[y.k].drawn[G]
        return int(accept(row, y.c, x.o.X[G], drawn.y, drawn.coins))

    def part(s, x, y): return pack(np.split(s.z(x, x.o.p // 2, y, 1), 2)[x.o.p % 2], 20)

    def flags(s, request):
        g, (x, o, r) = s.g, s.taken(request, False)
        start, n, G, head = r.number(1), r.number(1), o.p // 2, b""
        require(start == x.done and 1 <= n <= len(x.listed) - x.done and (not x.w or n == len(x.listed)), "from and n")
        near, far = o.places[2 * G:2 * G + 2], [s.link(o, l) for l in o.places[2 - 2 * G:4 - 2 * G]]
        key = lambda link, k, b: g.H(b"key", [link, x.d, w2(k), bytes([b])], 32)
        if x.coin is None:
            x.coin = r.take(64)
            require(split(x.coin, 32)[G] == xor(*[s.half(x, G, l) for l in near], *[s.across(x, link) for link in far]), "L4")
            x.d = g.H(b"opened", [x.d1, x.coin])
            mate, first = lambda l: o.stream(G, b"mate", [x.d, w2(l)], 32), lambda link: g.H(b"start", [link, x.d], 32)
            x.ch, head = g.begin(x.d, near, b"".join([*map(mate, near), *map(first, far)])), mate(s.i) + first(o.link)
        r.done()
        stage = s.picks(x, n)
        m, used = len(stage), 0
        size = (m + 7) // 8
        fill = o.stream(G, b"fill", [x.d, w2(s.i), o.taken], size + 32 * m + 1600 * x.w) if x.w else bytes(size + 32 * m)
        marks, keys, slots = [field(fill, t, 1) for t in range(m)], split(fill[size:size + 32 * m], 32), split(fill[size + 32 * m:], 1600)
        for t, y in enumerate(stage):
            b, sent, pad, show = s.flag(x, y), not x.w or used < x.w, g.body(x.ch, s.i, o.taken), g.show(x.ch, key(far[0], y.k, 1) + key(far[1], y.k, 1))
            if sent:
                marks[t], keys[t] = b ^ pad[0] & 1, xor(key(o.link, y.k, b), pad[1:])
            if x.w and sent and b:
                slots[used], used = xor(s.part(x, y), g.slot(x.ch, show, s.i, o.taken)), used + 1
            x.bodies[y.k], x.ch = (y, show, b and sent), g.chain(x.ch, b, key(far[0], y.k, 0) + key(far[1], y.k, 0))
        s.lists[request[:16]] = x
        return head + bits([(b, 1) for b in marks]) + b"".join(keys + slots)

    def call(s, request):
        x, o, r = s.taken(request, False)
        y, show, fine = x.bodies.get(r.number(1), (None, None, False))
        require(fine and r.rest() == show, "R1, R2")
        return s.frees(x, y.k) or (b"" if x.w else s.part(x, y))
