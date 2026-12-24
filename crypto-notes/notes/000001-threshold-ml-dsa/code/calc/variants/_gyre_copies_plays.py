"""Plays of gyre_copies_inputs.py on a batch."""
from itertools import count, product

from _gyre_copies_lead import *

WEIGHT = 4096


def world(net, M, h, k=1, form="a", e0=0, setting="B", bad=None, ideal=True):
    T, N = (2, 3) if setting == "B" else (h + 1, M)
    a = (M, h, k, T, N, setting, form, e0, set(range(h)) | ({M} if setting == "B" else set()) if bad is None else bad)
    return net.born(*a) if ideal else net.committee(*a)


def nonce(b, j, seen, squares, at=0, f=lambda x: x):
    """The nonce in slot 0 from f of helper j's points of the bits, the points of the corrupt helpers and the opened squares."""
    h, xs, bits = b.p[0].h, slots(b.k), []
    w = lag(xs + tuple(range(1, h + 1)), j + 1)
    for i in range(BITS):
        beta, known = [root(v) for v in squares[at + i]], sum(int(w[b.k + c]) * int(b.p[c].prog[at + i]) for c in range(h))
        hit = [e for e in product((1, -1), repeat=b.k) if f((known + sum(int(w[l]) * e[l] * beta[l] for l in range(b.k))) % Q) == seen[i] % Q]
        if len(hit) != 1:
            return None
        bits.append(hit[0][0] == 1)
    return arr([sum(x << i for i, x in enumerate(bits[c * NB:c * NB + NB])) for c in range(NC)])


def spend(net, b, group=0):
    S = range(net.com["T"]) if net.com["setting"] == "A" else (1, 2)
    return sign(net, b.hand(S, range(b.M), (group,)), group=group)


def wins(net, xi, out): return xi is not None and out is not None and bool(((out[1] - xi) * inv(out[0]) % Q == net.key).all())
def both(net, a, b): return bool(a and b and a[0] != b[0] and ((a[1] - b[1]) * inv(a[0] - b[0]) % Q == net.key).all())
def sender(x, a): return next(i for i in x.peers if x.me not in x.follow(i) and x.me not in x.solved(i))


def groups(net, M, h):
    """A helper starts again on its old draw with one group in place of two. Its masks are then bits of the second group.
    The points that it is handed are cut to the length for one group, and its place in the list of digests fits them."""
    world(net, M, h, setting="A")
    b, j = Batch(net, 2), M - 1
    x, inp = b.again(j, 1, upto="names")[0], b.inp["dealt"][j]
    part = {i: v[:x.length(i, j, *x.counts(FRESH + KEPT, SHOWS))] for i, v in inp["part"].items()}
    m = b.read(x.dealt(part=part, digests=[H("part", part) if l == j else d for l, d in enumerate(inp["digests"])]), j)
    true = b.read(b.out["dealt"][j], j)
    if m is None:
        return False
    pts = [b.p[c].prog[2 * FRESH:2 * FRESH + BITS] - b.p[c].prog[FRESH:FRESH + BITS] for c in range(h)] + [m[BITS:2 * BITS] - true[BITS:2 * BITS]]
    d, sq, cu, bits = mix(lag(tuple(range(1, h + 1)) + (M,), 0), arr(pts)), b.p[0].pub[0][:, 0], b.p[0].pub[1][:, 0], []
    for i in range(BITS):
        bits.append(pow(int(sq[BITS + i] + d[i]) + root(sq[FRESH + i]), 3, Q) == pow(int(cu[i]), 2, Q))
    return wins(net, arr([sum(x << i for i, x in enumerate(bits[c * NB:c * NB + NB])) for c in range(NC)]), spend(net, b, 1))


def replayed(net):
    """Nobody is copied. The coordinator lists the nonces of an earlier batch."""
    world(net, 5, 2)
    a = Batch(net)
    b = Batch(net, task=a.task, change=lambda name, inp: name == "names" and [x.update(nonces=a.out["start"]) for x in inp])
    return b.ok and both(net, sign(net, a.hand((1, 2), range(5))), sign(net, b.hand((1, 2), range(5)), b"second"))


def moved(inp, j, i, move, fresh):
    part = dict(inp["part"])
    part[i] = (part[i] + np.append(move, np.zeros(len(part[i]) - len(move), np.int64))) % Q
    return dict(inp, part=part, digests=[H("part", part) if l == j and fresh else d for l, d in enumerate(inp["digests"])])


def false_point(net, M, h, k, fresh):
    """A copy is handed false dealt points, under the old list of digests or under a list that fits them."""
    world(net, M, h, k)
    j = M - 1
    b = Batch(net, watch=[j])
    x = b.snap["names"][j]
    i, n = sender(x, 0), x.counts(FRESH + KEPT, SHOWS)[0]
    move = net.rng.integers(1, Q, n)
    m = b.read(x.dealt(**moved(b.inp["dealt"][j], j, i, move, fresh)), j)
    if m is None:
        return False
    e = arr([move[t // (M - h)] * pow(i + 1, t % (M - h), Q) for t in range(BITS)])
    d = (m - b.read(b.out["dealt"][j], j))[:BITS]
    return wins(net, nonce(b, j, [(int(u) - int(v) ** 2) * inv(2 * v) for u, v in zip(d, e)], b.p[0].pub[0]), spend(net, b))


def one_weight(slots):
    """Squares that give each bit of a nonce the weight W = 4096. The root of a^2 4^i / W^2 is a 2^i / W up to its sign, so bit i adds 2^(i-1) + W/2 or 2^(i-1) - W/2."""
    out = slots.copy()
    out[:BITS] = out[:BITS] * arr([pow(4, i % NB, Q) * inv(WEIGHT ** 2) % Q for i in range(BITS)])[:, None] % Q
    return out


def shrunk(xi):
    """Each value is a public constant plus 4096 times a count of bits."""
    y = (xi - HALF * ((1 << NB) - 1 - WEIGHT * NB)) % Q
    return bool(((y % WEIGHT == 0) & (y <= WEIGHT * NB)).all())


def false_mask(net, M, h, k, fresh):
    """All helpers are told squares of one weight, and the check runs up to the points of the last opening. Copies of M - 2h helpers then go on from before the check's dealing,
    each with a false point in a dealing that gives only masks of the last fold. They stay on the true coins, and their points of the product move by what the coordinator picked.
    With the corrupt points this gives lists that fit, hold each own point and meet the product. True if the signers then answer on such a nonce."""
    world(net, M, h, k)
    hit = range(2 * h, M)
    b = Batch(net, change=lambda name, inp: name == "reply0" and [x.update(slots=s) for s in [one_weight(inp[0]["slots"])] for x in inp], watch=[0, *hit], stop="echo5")
    lists, c, n, first = b.out["echo5"], b.p[0], M - h, 2 * CHUNKS + 2      # the masks of the last fold start at sharing 34
    f, g, z, _ = lanes(lists, k)
    shift = [int(mix(lag(slots(k) + tuple(range(h + 1, 2 * h + 1)), l + 1)[:k], (f * g - z) % Q)) for l in range(M)]      # zero at the good helpers
    w = lag(c.all, b.snap["echo4"][0].coin(14, b.inp["coin3"][0]["lists"]))
    weight, u = [int(w[x]) - int(w[c.K]) * (1 <= x < c.K) for x in c.all if x != c.K], -(-first // n)
    new, p = [arr(v + [0, 0, shift[l] * (l < h), 0]) for l, v in enumerate(lists)], list(b.p)
    for j in hit:
        x = p[j] = b.snap["reply2"][j]
        i = sender(x, 0)
        e = shift[j] * inv(sum(weight[u * n + o - first] * pow(i + 1, o, Q) for o in range(n)) % Q) % Q
        x.echo1(**moved(b.inp["echo1"][j], j, i, arr([0] * u + [e]), fresh))
        new[j] = [b.call(x, name, b.inp[name][j]) for name in STEPS[STEPS.index("echo2"):STEPS.index("last")]][-1]
        if new[j] is None:
            return False
    macs = [x.last(lists=new) for x in p]
    if None in macs or not all([x.done(macs=m) for x, m in zip(p, b.route(macs))]):
        return False
    b.p = p
    out = spend(net, b)
    return out is not None and shrunk(out[1] - out[0] * net.key % Q)


def false_squares(net, M, h, k, how="copy"):
    """Six copies are handed other squares. Or nobody is copied, and all helpers are asked for the round again."""
    world(net, M, h, k)
    j = M - 1
    b = Batch(net, watch=[j])
    out, true, sq, seen = spend(net, b), b.read(b.out["reply0"][j], j), b.inp["reply0"][j]["slots"], [0] * BITS
    f = lambda s: b.p[0].__class__.point(b.snap["dealt"][j], arr([[inv(root(v)) for v in row] for row in s[:BITS]]))
    for t in range(NB):
        other = sq.copy()
        other[t:BITS:NB] = other[t:BITS:NB] * 4 % Q
        if how == "again":
            m = b.read([x.reply(round=0, slots=other) for x in b.p][j], j)
        else:
            peers = dict(peers=list(range(h))) if how == "peers" else {}
            m = twin(b.snap["dealt"][j]).reply(round=0, slots=other, **peers)
            m = b.read(m, j, among=peers.get("peers"))
        if m is None:
            return False
        for c in range(NC):
            seen[c * NB + t] = int(m[NT + c] - true[NT + c]) * inv(int(f(other)[c * NB + t] - f(sq)[c * NB + t]) * HALF * (1 << t))
    return wins(net, nonce(b, j, seen, sq), out)


def bent(net, lists, j):
    e = int(net.rng.integers(1, Q))
    return [(x + e * (l - j)) % Q for l, x in enumerate(lists)]


def other_coin(net, M, h, k):
    """Four copies are handed other lists for the first coin, through the helper's own point. A chunk of the first fold holds products of four shows,
    so each copy gives one equation for each chunk, and the four give the square of the helper's point of each bit."""
    world(net, M, h, k)
    j = M - 1
    b = Batch(net, watch=[0, j])
    show = [t + 1 for t, (pairs, _) in enumerate(b.p[0].log) for _ in pairs]
    powers, true, rows = [sorted(set(show[c::CHUNKS])) for c in range(BITS)], b.read(b.out["coin1"][j], j), []
    for _ in range(max(map(len, powers))):
        lists, c = bent(net, b.inp["coin1"][j]["lists"], j), twin(b.snap["echo2"][0])
        m = b.read(twin(b.snap["echo2"][j]).coin1(lists=lists), j)
        c.coin1(lists=lists)
        if m is None:
            return False
        rows.append((c.gamma, m - true))
    seen = [kernel([[pow(g, e, Q) - pow(b.p[0].gamma, e, Q) for e in es] + [-int(d[c])] for g, d in rows[:len(es)]])[0] for c, es in enumerate(powers)]
    return wins(net, nonce(b, j, seen, b.p[0].pub[0], f=lambda p: p * p % Q), spend(net, b))


def last_coin(net):
    """39 copies are handed other lists for the last coin. Each opens the degree test on a coin of its own under the one mask,
    and with the true opening this gives 40 equations for the mask and the helper's points of the 39 random sharings of the program."""
    world(net, 5, 2)
    b = Batch(net, watch=[0, 4])
    rows = [(b.p[0].delta, b.out["echo5"][4][3])]
    for _ in range(FRESH + KEPT):
        lists, x, c = bent(net, b.inp["coin3"][4]["lists"], 4), twin(b.snap["echo4"][4]), twin(b.snap["echo4"][0])
        x.coin3(lists=lists), c.coin3(lists=lists)
        if (m := x.echo5(macs={})) is None:
            return False
        rows.append((c.delta, m[3]))
    pts = kernel([[pow(d, e, Q) for e in range(len(rows))] + [-int(y)] for d, y in rows])
    return wins(net, nonce(b, 4, pts[1:BITS + 1], b.p[0].pub[0]), spend(net, b))


def false_show(net, how):
    """All helpers are told squares of one weight, and the last opening is left as it is, replaced, mended in the list of a corrupt helper, or mended apart for each helper."""
    world(net, 5, 2)

    def change(name, inp):
        if name == "reply0":
            [x.update(slots=s) for s in [one_weight(inp[0]["slots"])] for x in inp]
        if name == "last" and how != "plain":
            f, g, h = (int(v) for v in lanes(inp[0]["lists"], 1)[:3, 0])
            for j, x in enumerate(inp if how == "each" else ()):      # lists through the point of helper j, which fit and meet the product
                x["lists"] = [arr(v + [0, 0, (f * g - h) % Q * (j - l) % Q * inv(j + 1) % Q, 0]) for l, v in enumerate(x["lists"])]
            for x in inp if how != "each" else ():
                x["lists"] = [0 * v for v in x["lists"]] if how == "zeros" else [arr(x["lists"][0] + [0, 0, (f * g - h) * inv(lag((1, 2, 3, 4, 5), 0)[0]) % Q, 0])] + x["lists"][1:]
    return passes_false(net, change, True)


def passes_false(net, change, weight=False):
    """Runs a batch beside a coordinator that makes the change. True if it passes with no void slot, and the last value of the nonce is not the sum of its bits or, with weight, each bit has the weight 4096."""
    change.p = [Helper(net, r, r["me"] < 2, b"task", 1, net.rng.bytes(32)) for r in net.hrec]
    b = Batch(net, p=change.p, change=change)
    if not b.ok or b.p[0].void.any():
        return False
    bits, xi = lanes([x.prog[:BITS] for x in b.p], 1)[:, 0], lanes([x.out[0][:NC] for x in b.p], 1)[:, 0]
    return shrunk(xi) if weight else int(xi[-1]) != sum(int(v <= Q // 2) << i for i, v in enumerate(bits[-NB:]))


def ahead(pts):
    """All lists of a coin, and its lane, from the points of helpers 0, 1 and 4."""
    lists = [mix(lag((1, 2, 5), j + 1), arr(pts)) for j in range(5)]
    return lists, lanes(lists, 1)


def coin_at(dg, k, lists, got):
    """The coin as a function of what the digest takes in before the lists. It forms the strings of H and vals, with their fixed parts written once."""
    a, b, sh = repr(plain(lists)), repr(plain(("coin", k, got))), lambda n, text: hashlib.shake_256(text.encode()).digest(n)
    return lambda x: int.from_bytes(sh(8, "['vals', %r, %s]" % (sh(32, "['H', 'common', %r, %s]" % (H("common", dg, x), a)), b)), "little") % Q


def kernel(rows):
    """A vector that n - 1 independent rows of length n send to zero."""
    rows = [list(r) for r in rows]
    for i, r in enumerate(rows):
        r[:] = [x * inv(r[i]) % Q for x in r]
        for o in rows:
            if o is not r:
                o[:] = [(x - o[i] * y) % Q for x, y in zip(o, r)]
    return [-r[-1] % Q for r in rows] + [1]


def first_coin(net):
    """All helpers get 15 false slots, whose errors cancel at 14 values of the first coin. A copy shows its point of this coin before the echo,
    and the coordinator tries digests at the place of a corrupt helper until the coin is one of these values."""
    world(net, 5, 2)
    roots, at = range(1000, 1014), list(range(BITS)) + list(range(SHOWS - NC - 1, SHOWS))
    e = kernel([[pow(g, t + 1, Q) for t in at] for g in roots])

    def change(name, inp):
        p = change.p
        if name == "reply0":
            change.by = next(n for n in range(1, Q) if all(root((int(v) + n * x) % Q) for v, x in zip(inp[0]["slots"][:BITS, 0], e)))
        if name.startswith("reply"):
            r, s = int(name[-1]), inp[0]["slots"].copy()
            part = (e[:BITS], e[BITS:-1], e[-1:])[r]
            s[slice(BITS) if r == 0 else slice(-len(part), None), 0] += arr([change.by * x % Q for x in part])
            [x.update(slots=s % Q) for x in inp]
        if name == "echo1":
            xs = [twin(p[j]) for j in (0, 1, 4)]
            [x.echo1(**inp[x.me]) for x in xs]
            if (pt := xs[2].echo2(macs={})) is not None:
                coin = coin_at(p[0].dg, 8, *ahead([xs[0].rand[:1], xs[1].rand[:1], pt]))
                d = next(d for n in count() for d in [[n.to_bytes(32, "little")] + inp[0]["digests"][1:]] if coin(d) in roots)
                [x.update(digests=d) for x in inp]
    return passes_false(net, change)


def fold_coin(net):
    """All helpers are told squares of one weight. A copy shows its point of the first fold's coin before the echo,
    and the coordinator tries false slots of this fold until the coin is a root of their error."""
    world(net, 5, 2)

    def change(name, inp):
        p, K = change.p, CHUNKS
        if name == "reply0":
            s = one_weight(inp[0]["slots"])
            change.by = (s - inp[0]["slots"])[:BITS, 0] % Q
            [x.update(slots=s) for x in inp]
        if name == "folded1":
            x = twin(p[4])
            x.folded1(**inp[4])
            if (pt := x.echo3(macs={})) is not None:
                coin = coin_at(p[0].dg, 11, *ahead([p[0].rand[2 * K - 1:2 * K], p[1].rand[2 * K - 1:2 * K], pt]))
                err, X, roots = int(mix([pow(p[0].gamma, t + 1, Q) for t in range(BITS)], change.by)), np.arange(1, 2 * K), range(1000, 997 + 2 * K)
                base = functools.reduce(lambda a, r: a * (X - r) % Q, roots, np.ones(2 * K - 1, np.int64))
                for first in range(5000, Q, 5000):      # the last root is free, and the errors at the nodes 1 to K add up to that of the claim
                    n = np.arange(first, first + 5000)
                    d = base * (X - n[:, None]) % Q
                    d = d * arr([err * inv(t) % Q for t in d[:, :K].sum(1) % Q])[:, None] % Q
                    for r, s in zip(n, (inp[0]["slots"] + np.delete(d, K - 1, 1)[:, :, None]) % Q):
                        if (rho := coin(s)) in roots or rho == r:
                            return [y.update(slots=s) for y in inp]
    return passes_false(net, change, True)


def same_deal(net):
    """A copy is handed other slots in the last round. True if its dealing for the check is read and differs."""
    world(net, 5, 2)
    b = Batch(net, watch=[4])
    m = b.read(b.snap["reply1"][4].reply(round=2, slots=(b.inp["reply2"][4]["slots"] + 1) % Q)["deal"], 4)
    return m is not None and H(m) != H(b.read(b.out["reply2"][4]["deal"], 4))
