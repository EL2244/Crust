"""The making of a pool: section 7 of specs/ogive.md. A piece of a wire is an integer, with kit n at bit n."""
from functools import cache, reduce
from math import isqrt

from Cryptodome.Hash import cSHAKE256

import proof
from group import POOL, Pool, code, fips, w2
from core import F, Reader, Record, le, num, require, split, xor


def alias_table(g):
    """The lists thr and alias."""
    root = 2 << 400
    for _ in range(g):
        root = isqrt(root << 400)
    step, power, n = (1 << 800) // root, 1 << 400, []  # 2^(-1 / 2^g) and its powers, in units of 2^-400
    for _ in range(2**g):
        n.append(power * ((1 << 400) - step) << 81 + g >> 800)
        power = power * step >> 400
    n[0] += 2**(80 + g) - sum(n)
    thr, alias = [0] * 2**g, list(range(2**g))
    small, large = [i for i in alias if n[i] < 2**80], [i for i in alias if n[i] >= 2**80]
    while small:
        s, k = small.pop(), large.pop()
        thr[s], alias[s] = n[s], k
        n[k] -= 2**80 - n[s]
        (small if n[k] < 2**80 else large).append(k)
    return thr, alias


class Wire:
    """For each group, the set of random wires, gates and the constant whose pieces it adds."""

    def __init__(w, terms, layer): w.terms, w.layer = terms, layer
    def __add__(w, x): return Wire([a ^ b for a, b in zip(w.terms, x.terms)], max(w.layer, x.layer))
    def only(w, g): return Wire([w.terms[h] if h == g else frozenset() for h in range(3)], 0)


ZERO = Wire([frozenset()] * 3, 0)
ONE = Wire([frozenset({"one"})] * 3, 0).only(0)


@cache
def circuit(g, nb, a):
    """The program Kit: the number of random wires, the gates as lists of products, and the wires r and b."""
    gates, made = [], [0]
    (thr, alias), total = alias_table(g), lambda xs: reduce(Wire.__add__, xs, ZERO)

    def rand():
        made[0] += 1
        return Wire([frozenset({("rand", made[0] - 1)})] * 3, 0)

    def dot(*products):
        gates.append(Record(products=products, layer=1 + max(x.layer for both in products for x in both)))
        return Wire([frozenset({("gate", len(gates) - 1)})] * 3, gates[-1].layer)

    def prefix(n):
        p = [ONE, rand()]
        for _ in range(1, n):
            p.append(dot((p[-1], rand())))
        return p

    def mono(x):
        m = [ONE]
        for s in range(1, 2**len(x)):
            ones = [1 << b for b in range(len(x)) if s >> b & 1]
            u = sum(ones[:len(ones) // 2])
            m.append(dot((m[u], m[s - u])) if u else x[s.bit_length() - 1])
        return m

    def table(m, f):
        c = [int(f(x)) for x in range(len(m))]
        for b in range(len(m).bit_length() - 1):
            c = [c[s] ^ c[s - (1 << b)] if s >> b & 1 else c[s] for s in range(len(m))]
        return total(m[s] for s in range(len(m)) if c[s])

    def add(x, y, out):
        s, c = [x[0] + y[0]], dot((x[0], y[0]))
        for j in range(1, len(x)):
            s.append(x[j] + y[j] + c)
            if j < len(x) - 1 or out:
                c = dot((x[j] + c, y[j] + c)) + c
        return s, c

    idx = [rand() for _ in range(g)]
    m, val, full = mono(idx), [], []
    for k in range(10):
        p = prefix(8)
        val.append(dot(*[(p[j] + p[j + 1], table(m, lambda x: thr[x] >> 79 - 8 * k - j & 1)) for j in range(8)]))
        full.append(p[8])
    bef = [None, full[0]]
    for k in range(1, 9):
        bef.append(dot((bef[k], full[k])))
    keep, low = val[0] + dot(*[(bef[k], val[k]) for k in range(1, 10)]), []
    for b in range(g):
        al = table(m, lambda x: alias[x] >> b & 1)
        low.append(al + dot((keep, idx[b] + al)))
    nc = 2**(nb - g) - a
    p = prefix(nc)
    e = [low[b] + p[nc] + dot((low[b], p[nc])) for b in range(g)]
    hot = [p[j] + p[j + 1] for j in range(nc - 1)] + [p[nc - 1]]
    e += [total(hot[j] for j in range(nc) if j + a >> b & 1) for b in range(nb - g)]
    r = [rand() for _ in range(nb)]
    cy = [dot((x.only(0) + x.only(2), x.only(1) + x.only(2))) + x.only(2) for x in r[:-1]]
    start = r[:1] + add(r[1:], cy, False)[0]
    (end, wrap), h = add(start, e, True), nb - nb // 2
    fh, fl, th, tl = mono(start[h:]), mono(start[:h]), mono(end[h:]), mono(end[:h])
    b = [table(fh, lambda x: x < u) + table(th, lambda x: x < u) + wrap
         + dot((table(fh, lambda x: x == u), table(fl, lambda x: x <= w)), (table(th, lambda x: x == u), table(tl, lambda x: x < w)))
         for u, w in (divmod(v, 2**h) for v in range(2**nb))]
    return Record(rands=made[0], gates=gates, layers=max(x.layer for x in gates), r=r, b=b)


def asked(g, request):
    """(P1), but for the test on the own number: S, J and J'."""
    r = Reader(request)
    gid, S, J, K = r.take(64), r.number(2), r.number(2), r.number(2 * g.three)
    r.done()
    require(gid == g.gid and g.serves(S) and (J % 16 == K % 16 == 0 and 16 <= J <= K <= 4096 if g.three else 1 <= J <= 4096), "P1")
    return S, J, K


def tossed(g, S, J, K, l, which, r): return g.H(b"toss", [g.gid, w2(S), w2(J), w2(K), w2(l), le(which, 1), r])
def named(g, S, J, K, listed, r): return g.H(b"pool", [g.gid, w2(S), w2(J), w2(K), listed, r])


class Own(Pool):
    """A pool as party i keeps it. Own groups go by their numbers."""

    def __init__(o, a, S, J, K, pid, toss):
        super().__init__(a.g, S, J, K, pid, toss)
        g, o.gid, o.i, o.p, o.link, o.taken, o.kits = a.g, a.g.gid, a.i, o.places.index(a.i), None, None, None
        o.own = {o.p: (o.p + 1) % 3, (o.p - 1) % 3: (o.p - 1) % 3} if g.three else {o.p // 2: o.p ^ 1}  # group: place of the partner
        o.heads = {G: (F(a.keys[o.places[x]], POOL, 0, pid)[:32], pid, code([o.i, o.places[x]])) for G, x in o.own.items()}
        if g.three:
            o.common = g.H(b"common", [pid] + [a.seeds[U] for U in g.blocks if not U & S], 32)

    def stream(o, G, tag, parts, size): return o.g.H(tag, [*o.heads[G], *parts], size)


class Making:
    """One party's run. toss gives the first message, and step the next one or the pool. A failed check ends the run."""

    def __init__(s, a, request, fresh):
        s.a, s.g, s.i, s.round, s.over = a, a.g, a.i, 1, False
        s.S, s.J, s.K = asked(s.g, request)
        require(s.S >> s.i - 1 & 1, "P1")
        s.r, s.places = split(fresh, 48)[:1 + s.g.three], s.g.places(s.S)
        require(all(map(any, s.r)) and len(set(s.r)) == len(s.r), "fresh strings of zeros, or equal ones")
        s.p = s.places.index(s.i)
        s.led, s.held = s.p, (s.p - 1) % 3

    def toss(s):
        s.mine = b"".join(tossed(s.g, s.S, s.J, s.K, s.i, x, r) for x, r in enumerate(s.r)) if s.g.three else s.r[0]
        return s.mine

    def step(s, request):
        require(not s.over, "the run is over")
        s.over, r = True, Reader(request)
        if not s.g.three:
            require(len(request) == 192 and split(request, 48)[s.p] == s.mine, "P2")
            pid = named(s.g, s.S, s.J, 0, b"", request)
            return Own(s.a, s.S, s.J, 0, pid, pid)
        s.c = circuit(s.g.P.g, s.g.P.bits, s.g.P.a)
        late = s.round - s.c.layers - 2
        out = (s.open if s.round == 1 else s.derive if s.round == 2 else s.layer if late <= 0 else [s.swap, s.show, s.keep][late - 1])(r)
        s.round, s.over = s.round + 1, late == 3
        return out

    def opens(s, which, r): return all(tossed(s.g, s.S, s.J, s.K, l, which, x) == split(y, 64)[which] for l, x, y in zip(s.places, split(r, 48), split(s.listed, 128)))

    def open(s, r):
        s.listed = r.take(384)
        r.done()
        require(split(s.listed, 128)[s.p] == s.mine, "P2")
        return s.r[0]

    def strings(s, G, tag, count): return [num(x) for x in split(s.o.stream(G, tag, [], count * s.K // 8), s.K // 8)]

    def derive(s, r):
        joined = r.take(144)
        r.done()
        require(s.opens(0, joined), "P3")
        s.o = Own(s.a, s.S, s.J, s.K, named(s.g, s.S, s.J, s.K, s.listed, joined), None)
        s.seen = {G: s.o.pid for G in s.o.own}
        s.eta = {G: s.strings(G, b"pool/blind", len(s.c.gates)) for G in s.o.own}
        s.known = {G: {"one": 2**s.K - 1, **{("rand", f): x for f, x in enumerate(s.strings(G, b"pool/bit", s.c.rands))}} for G in s.o.own}
        return s.send_layer(1)

    # Links. A step reads the messages of round s.round, and its own messages are those of the next round.

    def other(s, G): return s.places[s.o.own[G]]
    def hide(s, G, round_, sender, x): return xor(x, s.o.stream(G, b"pool/pad", [w2(round_), w2(sender)], len(x)))
    def mac(s, G, round_, sender, x, more=b""): return s.o.stream(G, b"pool/mac", [w2(round_), w2(sender), s.seen[G], x, more], 32)

    def send(s, parts):
        s.sent = parts
        return parts[s.led] + parts[s.held]

    def sealed(s, G, x, more=b""):
        x = s.hide(G, s.round + 1, s.i, x)
        return x + s.mac(G, s.round + 1, s.i, x, more)

    def unsealed(s, G, x, check, more=b""):
        require(s.mac(G, s.round, s.other(G), x[:-32], more) == x[-32:], check)
        return s.hide(G, s.round, s.other(G), x[:-32])

    def saw(s, got):
        for G in s.seen:
            both = [s.sent[G], got[G]] if s.i < s.other(G) else [got[G], s.sent[G]]
            s.seen[G] = s.g.H(b"pool/seen", [s.seen[G], w2(s.round), *both])

    # The circuit.

    def piece(s, wire, G): return reduce(int.__xor__, (s.known[G][x] for x in wire.terms[G]), 0)
    def numbers(s, layer): return [t for t, gate in enumerate(s.c.gates) if gate.layer == layer]
    def gates(s, G, numbers): return b"".join(le(s.known[G]["gate", t], s.K // 8) for t in numbers)

    def send_layer(s, m):
        for t in s.numbers(m):
            z = s.eta[s.led][t] ^ s.eta[s.held][t]
            for x, y in s.c.gates[t].products:
                (x1, x0), (y1, y0) = ([s.piece(w, G) for G in (s.led, s.held)] for w in (x, y))
                z ^= x1 & y1 ^ x1 & y0 ^ x0 & y1
            s.known[s.led]["gate", t] = z
        return s.send({s.led: s.hide(s.led, m + 2, s.i, s.gates(s.led, s.numbers(m))), s.held: b""})

    def layer(s, r):
        m = s.round - 2
        got = r.take(len(s.numbers(m)) * s.K // 8)
        r.done()
        s.known[s.held].update(zip((("gate", t) for t in s.numbers(m)), map(num, split(s.hide(s.held, s.round, s.other(s.held), got), s.K // 8))))
        s.saw({s.held: got, s.led: b""})
        return s.send_layer(m + 1) if m < s.c.layers else s.prove()

    # The check. In each call G is the group that the caller shares with the prover, and the prover goes by its number.

    def lanes(s, strings):
        """The entries of a table: each set of 16 kits in turn, with one entry for each string."""
        return [x >> at & 0xffff for at in range(0, s.K, 16) for x in strings]

    def open_stream(s, G, tag, prover):
        parts = [*s.o.heads[G], w2(prover)]
        return fips.shake256((b"ogive/three/" + tag).ljust(64, b"\0") + b"".join(le(len(x), 8) + x for x in parts))

    def digest(s, G, prover, n, x): return s.g.H(b"proof", [s.o.pid, w2(prover), w2(n), s.o.stream(G, b"pool/salt", [w2(prover)], 32), x])
    def point(s, prover, dg): return proof.coin(Record(read=Reader(s.g.H(b"coin", [s.o.pid, w2(prover), b"".join(dg)], 2048)).take))

    def weights(s, prover, dg0):
        stream = cSHAKE256.new(s.g.H(b"coin", [s.o.pid, w2(prover), dg0]) + dg0, b"nunatak/coin")
        return [proof.draw(stream) for _ in range(len(s.c.gates) * s.K // 16)]

    def u(s, G, weights):
        spread = [w for w, gate in zip(weights, s.c.gates * (s.K // 16)) for _ in range(2 * len(gate.products))]
        return proof.Side(s.lanes([s.piece(w, G) for gate in s.c.gates for x, y in gate.products for w in (x, y)]), spread)

    def v(s, G): return proof.Side(s.lanes([s.piece(w, G) for gate in s.c.gates for x, y in gate.products for w in (y, x)]))

    def prove(s):
        dg = [s.digest(s.led, s.i, 0, s.gates(s.led, range(len(s.c.gates))))]

        def point(n, message):
            dg.append(s.digest(s.led, s.i, n, message))
            return s.point(s.i, dg)
        first, second = s.open_stream(s.held, b"pool/first", s.i), s.open_stream(s.led, b"pool/second", s.i)
        levels = proof.prove(s.u(s.held, s.weights(s.i, dg[0])), s.v(s.led), first, second, point)
        return s.send({s.led: s.sealed(s.led, b"".join(levels)), s.held: s.sealed(s.held, b"".join(dg))})

    def swap(s, r):
        before, after, v = s.other(s.held), s.other(s.led), s.v(s.held)
        counts = proof.counts(len(v.table))
        got = {s.held: r.take(32 * sum(counts) + 32), s.led: r.take(6 * 64 + 32)}
        r.done()
        clear, s.dg1 = Reader(s.unsealed(s.held, got[s.held], "P4")), split(s.unsealed(s.led, got[s.led], "P4"), 64)
        s.saw(got)
        levels = [clear.take(32 * n) for n in counts]
        s.dg2 = [s.digest(s.held, before, n, x) for n, x in enumerate([s.gates(s.held, range(len(s.c.gates)))] + levels)]
        l2 = [reduce(int.__xor__, (s.piece(x, s.held) & s.piece(y, s.held) for x, y in gate.products), s.eta[s.held][t] ^ s.known[s.held]["gate", t])
              for t, gate in enumerate(s.c.gates)]
        points = lambda prover, dg: [s.point(prover, dg[:n + 1]) for n in range(1, 6)]
        s.second = proof.verify(v, s.lanes(l2), s.weights(before, s.dg2[0]), s.open_stream(s.held, b"pool/second", before), points(before, s.dg2), levels)
        weights = s.weights(after, s.dg1[0])
        s.first = proof.verify(s.u(s.led, weights), s.lanes(s.eta[s.led]), weights, s.open_stream(s.led, b"pool/first", after), points(after, s.dg1))
        return s.send({s.led: s.sealed(s.led, s.second, b"".join(s.dg2)), s.held: s.sealed(s.held, s.first, b"".join(s.dg1))})

    def show(s, r):
        got = {s.held: r.take(128), s.led: r.take(128)}
        r.done()
        proof.test(s.first, s.unsealed(s.held, got[s.held], "P5", b"".join(s.dg1)))
        proof.test(s.unsealed(s.led, got[s.led], "P5", b"".join(s.dg2)), s.second)
        s.saw(got)
        return s.send({G: s.mac(G, s.round + 1, s.i, s.r[1]) for G in s.seen}) + s.r[1]

    def keep(s, r):
        got, joined = {s.held: r.take(32), s.led: r.take(32)}, r.take(144)
        r.done()
        require(all(got[G] == s.mac(G, s.round, s.other(G), split(joined, 48)[s.o.own[G]]) for G in got) and s.opens(1, joined), "P6")
        s.o.toss = s.g.H(b"coins", [s.o.pid, joined])
        number = lambda wires, G, n: sum((x >> n & 1) << j for j, x in enumerate(wires[G]))
        r_, b_ = ({G: [s.piece(w, G) for w in wires] for G in s.o.own} for wires in (s.c.r, s.c.b))
        s.o.kits = {G: [(number(r_, G, n), number(b_, G, n)) for n in range(s.K)] for G in s.o.own}
        return s.o


class PoolRelay:
    """The coordinator of a pool. After the last requests, pool holds its record."""

    def __init__(s, g, S, J, K):
        s.g, s.request, s.count, s.pool = g, g.gid + w2(S) + w2(J) + w2(K) * g.three, 0, None
        s.S, s.J, s.K = asked(g, s.request)

    def round(s, replies):
        g, joined, s.count = s.g, b"".join(replies), s.count + 1
        if not g.three:
            pid = named(g, s.S, s.J, 0, b"", joined)
            s.pool = Pool(g, s.S, s.J, 0, pid, pid)
            return [joined] * 4
        if s.count <= 2:
            s.listed, s.pid = (joined, None) if s.count == 1 else (s.listed, named(g, s.S, s.J, s.K, s.listed, joined))
            return [joined] * 3
        late = s.count - circuit(g.P.g, g.P.bits, g.P.a).layers - 2
        back, everyone = {1: (416, 0), 2: (128, 0), 3: (32, 48)}.get(late, (0, 0))
        parts = [(x[:len(x) - back - everyone], x[len(x) - back - everyone:len(x) - everyone], x[len(x) - everyone:]) for x in replies]
        tail = b"".join(x[2] for x in parts)
        if late == 3:
            s.pool = Pool(g, s.S, s.J, s.K, s.pid, g.H(b"coins", [s.pid, tail]))
        return [parts[p - 1][0] + parts[(p + 1) % 3][1] + tail for p in range(3)]
