"""Plays on forms and batches for nunatak_options_inputs.py."""
from itertools import combinations as choose

from _nunatak_options_lead import *

X, Y = (3, 2, 2, 2, 2, 1, 2, 2), (3, 2, 2, 2, 2, 2, 1, 2)      # two lists of steps with equal lengths of all messages
flip = lambda y, at, d=1: y[:at] + bytes([y[at] ^ d]) + y[at + 1:]
kept = lambda p, sid: sid in p.batch
changed = lambda net, what: any(x not in net.seen[what] for x in net.seen["taken " + what])


def weak(net):
    """The callers name a field of 18 bits for the dealer's proof. The dealer tries sets of false bits until their weights cancel."""
    net.small()
    ps = scene(net, Form(dealer=18), 0)
    if not ps:
        return False

    def grind(big, sid, salt, progs, two):
        base, spots, at, rel = bytearray(), [], 0, 0
        for (side, p, _), h in zip(progs, two):
            spots += [(h[w], c, 8 * len(base) + 32 * i + c, rel + len(p.dealt) * (c // 16) + i) for i, (w, k, _) in enumerate(p.dealt) if k == "binary" for c in (0, 16)]
            base += raw([h[w] for w, _, _ in p.dealt])
            rel += 2 * len(p.dealt)
        top = spots.pop()
        for rest in choose(spots, 5):
            x = bytearray(base)
            for _, _, b, _ in (top,) + rest:
                x[b // 8] ^= 1 << b % 8
            w, z = chain(sid, digest(salt, sid, 0, bytes(x)), 3 * rel), 0
            for _, _, _, j in (top,) + rest:
                z ^= int.from_bytes(w[3 * j:3 * j + 3], "little")
            if not z & 0x3FFFF:
                for h, c, _, _ in (top,) + rest:
                    h[c] ^= 1
                return
    ps[0].lie["grind"] = grind
    batch(ps, 1)
    return false(net)


def short(net):
    """The steps end two places below the top bits."""
    net.small()
    ps = scene(net, Form(y=(3,) + (1,) * 11), 2)
    sid = ps and batch(ps, 1)
    return bool(sid and kept(ps[1], sid) and (number(ps[2].own.sides[0].out[-5:-3]) == net.truth(ps[1].form, ps[2].own.rq, {})[2] >> 14 & 3).all())


def mixed(net, bad):
    """The callers of the dealer and of the honest signer name two lists of steps. The cheater fits its bits to the relations that the two then test.
    It reads the other's final pair on the dealer's proof before it sends its own, so a corrupt first signer needs the exchange at once."""
    net.small()
    how, good = ("once" if bad == 1 else "turns"), 3 - bad
    fx, fy = Form(y=X, exchange=how), Form(y=Y, exchange=how)
    ps = scene(net, fy, bad, {0: fx})
    if not ps:
        return False
    E = ps[bad]
    E.form = fx if bad == 1 else fy
    m = ask(ps, 1)
    E.form = fx
    x = m and ps[0].deal(**m)
    if not x:
        return False
    sid = name(m["rq"])
    E.own.f = fx
    if not (ps[1].begin(sid=sid, part=x[0]) and ps[2].begin(sid=sid, part=x[1])):
        return False
    r = E.own
    rows = r.sides[0].p.of_prover(r.h[0])
    p = Program(net, "y", Y)
    r.sides[0] = Side(p, collections.defaultdict(int), number(r.sides[0].r), bad)

    def half(r, x):
        if x is not r.sides[0]:
            return x.half()
        j, v = len(x.mine), [c for co, _ in x.rows for c in co]
        at = sum(len(u) for u, _ in rows[:j])
        return np.bitwise_xor.reduce([a & b for a, b in zip(rows[j][0], v[at:], strict=False)] + [rows[j][1], x.rows[j][1] * (bad == 1)])

    def before(r):
        if not r.sent:
            big = FIELD[256]
            y = xor(E.lie["early"], r.pad(2, 0, len(E.lie["early"]))) if bad == 1 else None
            one = big.read(y[33:97]) if y else r.other
            r.pair = (one[0], big.mul(one[0], one[0]) ^ one[1])
    E.lie.update(half=half, before=before, prover=lambda r: [rows, r.sides[1].p.of_prover(r.h[1])])
    exchange(ps[1], ps[2], sid, lead=good)
    return kept(ps[good], sid) and false(net)


def twice(net):
    """The dealer is asked for one request in two forms, and the second signer adds the two dealings."""
    net.small()
    ps = scene(net, Form(y=Y), 2)
    m = ask(ps, 1)
    x, other = ps[0].deal(**m), ps[0].deal(**m, form=tuple(Form(y=X)))
    if not other:
        return False
    sid = name(m["rq"])
    ps[1].begin(sid=sid, part=x[0]), ps[2].begin(sid=sid, part=x[1]), exchange(ps[1], ps[2], sid)
    d = planes(xor(x[1], other[1])[152:156], 32)[0]      # plane 38: a_11 a_12 in one form and m a_11 in the other
    a = net.seen["a", sid, "y"]["a", 11]
    return kept(ps[1], sid) and d.sum() >= 6 and bool(a[d == 1].all())


def named_form(net):
    """The first signer names a form of its own, whose steps end two places below the top bits."""
    net.small()
    ps, f = scene(net, Form(), 1), Form(y=(3,) + (1,) * 11)
    ps[1].form = f
    m = ask(ps, 1)
    x = m and ps[0].deal(**m, form=tuple(f))
    if not x:
        return False
    sid = name(m["rq"])
    ps[1].begin(sid=sid, part=x[0]), ps[2].begin(sid=sid, part=x[1]), exchange(ps[1], ps[2], sid)
    return bool(kept(ps[2], sid) and (number(ps[1].own.sides[0].out[-5:-3]) == net.truth(f, ps[1].own.rq, {})[2] >> 14 & 3).all())


def labels(net):
    """A whole batch at full size. The digests in the part of the first signer show 384 bytes of its pad, which are 128 candidates for the values Y of piece A."""
    net.ideal = False
    ps, seen = scene(net, Form(prf="aes"), 2), []
    sid = batch(ps, 1, parts=lambda x: seen.extend(x) or x)
    v = unpack(xor(seen[0][:384], ps[2].own.T[:384]), 24) % (1 << 23)
    v = v[v < Q]
    return kept(ps[1], sid) and len(v) >= 124 and bool((v == net.nonce(ps[1].form, net.pair[2], (sid, 0))[:len(v)] // 8).all())


def forged(net, how, where):
    """A change on the way, by the first signer in the part of the second, or by the dealer in a body."""
    net.small(256)
    f = Form(prf="aes", signers=192 if how == "gap" else 256)
    ps = scene(net, f, 1 if where == "parts" else 0)
    change = dict(first=lambda y: flip(flip(y, 5), len(y) - 27), gap=lambda y: flip(y, 28), zeros=lambda y: y[:-32] + bytes(32) + y[-32:], long=lambda y: y[:-32] + bytes(1 << 16) + y[-32:], plain=lambda y: flip(y, 5))[how]
    if where == "parts":
        batch(ps, 1, parts=lambda x: [x[0], change(x[1])])
    else:
        batch(ps, 1, edit=lambda e, j, y: change(y) if (e, j) == (1, 1) else y)
    return changed(net, where)


def apart(net, how):
    """The dealer changes a digest in the part of the first signer, so the two signers hold two runs under one name. The play wins if a body passes its MAC."""
    net.small()
    f = Form(prf="aes", exchange=how)
    ps = scene(net, f, 0)

    def change(x):
        rq, body = ps[1].own.rq, flip(x[0][:-32], 5)
        return [body + net.link(f, ps[0].keys(rq)[0], name(rq), body), x[1]]
    batch(ps, 1, parts=change)
    return ps[1].own.begun and ps[2].own.begun and bool(net.seen["taken bodies"])


def shadow(D, e, rq, part):
    """What the dealer computes of signer e from the key that they share."""
    s = Signer(D.net, rq["roles"][e], True)
    s.disk.update(form=tuple(D.form), pair={J: D.K.get(J, bytes(32)) for J in range(3)}, share={J: D.s.get(J, np.zeros(2816, np.int64)) for J in range(3)})
    s.start()
    s.lie["blind"] = True
    r = s.runs[name(rq)] = Run(s, rq, e)
    r.begin(part)
    return s


def known_pad(net):
    """The dealer knows the head of the first body, so it reads the start of the pad, and puts in a pair that passes its false dealing."""
    net.small()
    ps = scene(net, Form(prf="aes"), 0)
    ps[0].lie["y", ("x", 15)] = 1
    m = ask(ps, 1)
    x, sid = ps[0].deal(**m), name(m["rq"])
    one, two = (shadow(ps[0], e, m["rq"], x[e - 1]).own for e in (1, 2))
    ps[1].begin(sid=sid, part=x[0]), ps[2].begin(sid=sid, part=x[1])
    y = ps[1].send(sid=sid)
    key = BIG.read(xor(y[:64], (b"\1" + one.pt + BIG.write(one.pair[0]))[:64]))
    d = bytes(65) + BIG.write(BIG.mul(one.pair[0], two.pair[0]) ^ one.pair[1] ^ two.pair[1])
    d += bytes(len(y) - 32 - len(d))
    d += BIG.write(horner(BIG.read(d + bytes(-len(d) % 32)), key[0], *BIG.tail))
    return bool(ps[2].take(sid=sid, body=xor(y, d))) and changed(net, "bodies")


def known_part(net):
    """The second signer knows the digests at the head of the other's part. It reads the key, changes one digest, and the first signer opens its pair on other points than the dealer used."""
    net.small()
    f = Form(prf="aes")
    ps = scene(net, f, 2)
    m = ask(ps, 1)
    x, sid = ps[0].deal(**m), name(m["rq"])
    ps[2].begin(sid=sid, part=x[1])
    r, body = ps[2].own, flip(x[0][:-32], 259)
    if not ps[1].begin(sid=sid, part=body + net.once(BIG, BIG.read(xor(x[0][:64], r.T[:64])), body)):
        return False
    v, lin, rel = table([p.of_dealer(h, False) for (_, p, _), h in zip(r.progs, r.h)])
    (wt, pts), (_, bad) = (points(BIG, sid, [T[i:i + 64] for i in range(0, 384, 64)], rel[-1] + 1) for T in (r.T, flip(r.T, 259)))
    r.T, r.pt, one = flip(r.T, 259), BIG.write(bad[4]), ps[1].own
    ps[2].lie["before"] = lambda r: r.sent or setattr(r, "pair", (r.other[0], BIG.mul(r.other[0], r.other[0]) ^ r.other[1]))
    exchange(ps[1], ps[2], sid)
    c = Cut(xor(x[1][:-32], net.F(f, r.K, sid, "dealer", 0, len(x[1]) - 32)))
    c(sum(4 * len(p.dealt) for _, p, _ in r.progs))
    pv, zero = net.els(f, BIG, r.K, sid, "proof-0", 0, 1)[0], np.zeros((sum(counts(len(rel))) + 1, 4), U)

    def view(M, pair):
        V = [Verifier(BIG, v, lin, rel, False, wt, pv) for _ in range(2)]
        [W.level(BIG.read(y), z[i - 1] if i else None) for W, z in zip(V, (pts, bad)) for i, y in enumerate(M)]
        return whole(BIG.mul(pair[0], V[0].finish(bad[4])[0]) ^ pair[1] ^ V[1].finish(bad[4])[1])

    def bare(u, l1):
        """The judge: the same value with each mask of the proof at zero."""
        P = Prover(BIG, u, v, rel, zero, pv)
        return view([P.level(pts[i - 1] if i else wt) for i in range(5)], Verifier(BIG, u, l1, rel, True, wt).alone(zero, bad))
    u, l1, _ = table([p.of_dealer(h, True) for (_, p, _), h in zip(one.progs, one.h)])
    u2, l2 = u.copy(), l1.copy()
    u2[0, 0] ^= 1
    l2[0, 0] ^= v[0, 0]
    return kept(ps[1], sid) and view([c(32 * k) for k in counts(len(rel))], r.other) == bare(u, l1) != bare(u2, l2)


def added(net, prf, how):
    """The dealer adds the two bodies of a round. In turns the play wins if their pads cancel."""
    net.small()
    ps, log = scene(net, Form(prf=prf, exchange=how), 0), {}
    sid = batch(ps, 1, edit=lambda e, j, y: log.setdefault((e, j), y))
    if how == "turns":
        x = net.seen["bodies"]
        return kept(ps[1], sid) and any(xor(log[1, j][:8], log[2, j][:8]) == xor(x[2 * j][:8], x[2 * j + 1][:8]) for j in range(6))
    g = number([planes(xor(log[1, j][2:6], log[2, j][2:6]), 32)[0] for j in (13, 14, 15)])
    return kept(ps[1], sid) and bool((g == ps[1].g[sid, 0][0]).all())


def false_seed(net):
    net.small()
    ps = scene(net, Form(signers=192), 2)
    ps[2].lie["coin"] = lambda r, c: c if r.shown else flip(c, len(c) - 1)
    batch(ps, 1)
    return any(c == flip(ps[2].own.seed, len(c) - 1) for c in net.seen["taken coins"])


def false_value(net, digits, wire):
    """A false value at a low place seldom reaches the top bits, so there the judge asks only that the batch is kept."""
    net.small()
    ps = scene(net, Form(y=digits), 0)
    ps[0].lie["y", wire] = 1
    sid = batch(ps, 1)
    return kept(ps[1], sid) and kept(ps[2], sid) if wire[1] == 0 else false(net)


def false_bit(net, digits, kind, bad):
    net.small()
    ps = scene(net, Form(y=digits), bad)
    last = max(j for j, o in enumerate(Program(net, "y", digits).opens) if o[0] == kind)
    ps[bad].lie["half"] = lambda r, x: x.half() ^ (x is r.sides[0] and len(x.mine) == last)
    sid = batch(ps, 1)
    return kept(ps[3 - bad], sid) if last == 0 else false(net)


def one_plane(net):
    net.small(64)
    ps = scene(net, Form(**RADIX), 2)
    sid = batch(ps, 1)
    h, a = ps[2].own.h[0], net.seen["a", sid, "y"]
    d = h["x", 13] ^ h["x", 14]
    return kept(ps[1], sid) and d.sum() >= 8 and bool((d == a["m", 13] & (a["a", 13] ^ a["a", 14])).all())


def one_mask(net):
    net.small()
    ps = scene(net, Form(**RADIX), 2)
    sid = batch(ps, 1)
    x, a = ps[2].own.sides[0], number([net.seen["a", sid, "y"]["a", i] for i in range(19)])
    c = (a + number(x.r)) ^ a ^ number(x.r)
    return kept(ps[1], sid) and bool((x.out[4] ^ x.out[5] == (c >> 11 ^ c >> 13) & 1).all())
