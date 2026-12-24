"""Plays on Table A and on the secret rounding for seed_engine_inputs.py. A play gives True if its move worked."""
from _seed_inputs_world import *

div = lambda W, a, b: W.mul(a, W.inv(b))
num = lambda x: int.from_bytes(x.tobytes(), "little")
UNIT = np.frombuffer(b"".join((1 << i).to_bytes(40, "little") for i in range(320)), U).reshape(320, 5)
crt = lambda x, u, k: x + Q * ((u - x) % k)


def solve(rows, want, width):
    """A solution over GF(2) of sum x_i rows_i = want, or None."""
    base = {}
    for i, r in enumerate(list(rows) + [want]):
        t = 1 << i
        while r and r.bit_length() in base:
            r, t = r ^ base[r.bit_length()][0], t ^ base[r.bit_length()][1]
        if r and i == len(rows):
            return None
        if r:
            base[r.bit_length()] = (r, t)
    return np.array([t >> i & 1 for i in range(width)], np.uint8)


def lll(b):
    """The integral LLL algorithm on independent rows."""
    n, dot = len(b), lambda x, y: sum(u * v for u, v in zip(x, y))
    d, lam, k, top_ = [1] + [0] * n, [[0] * n for _ in range(n)], 0, -1

    def cut(k, l):
        if 2 * abs(lam[k][l]) > d[l + 1]:
            q_ = (2 * lam[k][l] + d[l + 1]) // (2 * d[l + 1])
            b[k] = [u - q_ * v for u, v in zip(b[k], b[l])]
            lam[k][l] -= q_ * d[l + 1]
            for i in range(l):
                lam[k][i] -= q_ * lam[l][i]
    while k < n:
        if k > top_:
            top_ = k
            for j in range(k + 1):
                u = dot(b[k], b[j])
                for i in range(j):
                    u = (d[i + 1] * u - lam[k][i] * lam[j][i]) // d[i]
                if j < k:
                    lam[k][j] = u
                else:
                    d[k + 1] = u
        if k:
            cut(k, k - 1)
            if 4 * d[k + 1] * d[k - 1] < 3 * d[k]**2 - 4 * lam[k][k - 1]**2:
                b[k], b[k - 1] = b[k - 1], b[k]
                for j in range(k - 1):
                    lam[k][j], lam[k - 1][j] = lam[k - 1][j], lam[k][j]
                m = lam[k][k - 1]
                new = (d[k - 1] * d[k + 1] + m * m) // d[k]
                for i in range(k + 1, top_ + 1):
                    t = lam[i][k]
                    lam[i][k] = (d[k + 1] * lam[i][k - 1] - m * t) // d[k]
                    lam[i][k - 1] = (new * t + m * lam[i][k]) // d[k + 1]
                d[k], k = new, max(k - 1, 1)
                continue
            for l in range(k - 2, -1, -1):
                cut(k, l)
        k += 1
    return b


def shift(name, by=1, at=slice(None), to=None):
    def move(stage, sent, reply):
        for v, e in reply.items():
            if stage not in ("join", "verdict") and name in e and to in (None, v):
                e[name][at] = by(e[name][at]) if callable(by) else e[name][at] ^ by
    return move


def both(*moves): return lambda *a: [m(*a) for m in moves]


def lifts(w, b=16):
    """Places of the secret rounding where x lies in the inner range and w1 is not its arc."""
    j = w.honest()[0]
    e, f, m = w.e(j), w.pr["f"], 2 * w.pr["size"]
    V = e.prep[-f:]
    X = Q * e.piece(V, Z, "src", "X0", m).astype(np.int64) + e.piece(V, P, "src", "R0", m) + 16 * w.seen[1][1][j]["D"] + 8 * G
    X = (X + sum(Q * word(w.e(J).know(B, "src", ("a", J), 4 * m, J).reshape(4, -1)) + w.e(J).know(P, "src", ("R", J), m, J) for J in V)) % (16 * Q)
    x, top_ = w.true(P, lambda o: o.x.ravel()), word(w.true(B, lambda o: o.w.ravel()).reshape(4, -1))
    return int(((x >= f * -(-Q >> b) + f + 1) & (x < Q - f - 1) & (top_ != X // Q)).sum())


GAP = np.where(np.arange(48) % 2, 2**21, 0)
false_bits = lambda enc, own, s: larger((own + GAP) % Q)
fit_notes = lambda e, D: (e - (D.sets[0][1] * GAP % Q).sum(1)) % Q
down = lambda part, x: [part[0] ^ div(K, x.off, part[1]), part[1]] if x.i == x.k else part


def tie(N, f, cheat, **more):
    """The last holder deals and cheats. True if all honest parties pass on false lifts."""
    def play(net):
        w = World(net, profile(N, f, "round", 24, **{k: v for k, v in more.items() if k != "forms"}), (N,))
        w.p[N].cheat = cheat
        return w.ok and w.passed(w.batch(dict(K=2, S=w.all[:f + 1]), **{k: v for k, v in more.items() if k == "forms"})) and lifts(w) > 3
    return play


def kernel(enc, own, s):
    """Gaps on which the nine sums vanish, for weights from the name of the batch."""
    lam = s.lam(s.rid, ("tie", s.j), 48).astype(object)
    for i in range(NR):
        lam[i] = lam[i] * pow(int(lam[i, i]), -1, Q) % Q
        for t in range(NR):
            lam[t] = lam[t] if t == i else (lam[t] - lam[t, i] * lam[i]) % Q
    d = np.concatenate([-(lam[:, NR:] * 2**21).sum(1) % Q, np.full(48 - NR, 2**21)]).astype(np.int64)
    return larger((own + d) % Q)


def fit_quotients(k, D, s):
    """For exponents that read the notes only."""
    out = H("link", D.g, s.j, 0, None, D.own, 0, size=64 + 40 * NR)
    return fitted(k, D, [int.from_bytes(out[64 + 40 * t:104 + 40 * t], "little") % ORDER for t in range(NR)])


def fitted(k, D, chi):
    """Quotients of 43 bits that make the sum in the exponent true for these exponents."""
    want, big = sum(c * (g - Q * (2**42 - 1)) for c, g in zip(chi, D.gap)) % ORDER, 2**80
    rows = [[int(i == t) for i in range(NR)] + [0, big * (c * Q % ORDER)] for t, c in enumerate(chi)] + [[0] * NR + [0, big * ORDER], [0] * NR + [2**36, -big * want]]
    for r in lll(rows):
        if abs(r[NR]) == 2**36 and r[-1] == 0 and max(map(abs, r[:NR])) < 2**42:
            return np.array([2**42 + x * r[NR] // 2**36 for x in r[:NR]])
    return k % 2**43


def sends_last(net):
    """The dealer has entered false bits. It sends its inputs for the numbers N_t last in their round, and moves each by the weighted gap under the coin that has shown in this round, or under a guess."""
    w = World(net, profile(5, 2, "round", 24), (5,))
    w.p[5].cheat = lie

    def move(stage, sent, reply):
        name = ("link", 5, "N")
        if stage not in ("join", "verdict") and name in reply[5]:
            D, lam = w.e(5).dealers[5], values(P, NR * 48, None, "coin", w.rid, 1, reply[5].get(("coin", 1), ONE), ("tie", 5)).reshape(NR, -1)
            new = bits(larger((D.nu + (lam * GAP % Q).sum(1)) % Q), 23).ravel()
            for r in reply.values():
                r[name] = r[name] ^ D.N.x ^ new
            D.N.x = new
    return w.passed(w.batch(two(5, 2), move=move)) and lifts(w) > 3


def early_exponents(net):
    """The dealer enters false bits and notes that fit the residues. It fits its quotients to the exponents of the second coin if this has shown, or to a guess."""
    w = World(net, profile(3, 1, "round", 24), (3,))
    coin = lambda: ONE if w.said(("coin", 2), 3) is None else w.said(("coin", 2), 3)
    w.p[3].cheat = lie | dict(k=lambda k, D: fitted(k, D, [int.from_bytes(H("coin", w.rid, 2, coin(), t, size=40), "little") % ORDER for t in range(NR)]))
    return w.passed(w.batch(two(3, 1))) and lifts(w) > 3


def two_views(net):
    w = World(net, profile(5, 2, "inputs", 8), (5,))
    got = w.batch({}, move=shift(("x", 5), to=1))
    x = lambda of: value(B, {j: w.p[j].cur.out.x for j in of}, of)
    return w.passed(got) and len({got[j] for j in w.good}) == 2 and (x((1, 2, 3)) != x((2, 3, 4))).any()


def products(n, move, least=1, C=(4, 5), N=5, f=2, **more):
    """n products, under opened coins unless more names another form. True if all honest parties pass on false products."""
    def play(net):
        w = World(net, profile(N, f, "small", (n, n), **dict(coins="opened") | more), C)
        got = w.batch({}, move=move(w))
        return w.passed(got) and (w.true(B, lambda o: o.z) != w.true(B, lambda o: o.x) & w.true(B, lambda o: o.y)).sum() >= least
    return play


COIN = ("check coin", "K", "weights")


def weights_of(w, W, coin, n):
    """The weights of n rows, which anyone forms from the name and the reply to the coin."""
    side = int(n**0.5) + 1
    a, b = (values(W, side, None, "coin", H("weights", w.rid, coin), W.name, i) for i in (0, 1))
    return W.mul(a[np.arange(n) // side], b[np.arange(n) % side])


def factors(w, W, n):
    """The factor of each of the first n entries in the last X, from the replies to the levels and their coins."""
    out, i = W.up(POINT[W.fam].at(1)), 0
    while w.said(("check coin", W.name, i)) is not None:
        L = basis(W, len(w.said(("level", W.name, i))) // 2 + 1, w.said(("check coin", W.name, i)).tobytes())
        out, i = np.concatenate([W.mul(x[None], c) for x in out for c in L]), i + 1
    return W.mul(out[:n], weights_of(w, W, w.said(COIN), w.pr["size"] if W is R else w.pr["size"][0])[:n])


def cancel(seed, name=False):
    """Flips whose weights sum to zero, for weights from the value that seed gives."""
    def make(w):
        def move(stage, sent, reply):
            if stage == 1:
                om = [num(x) for x in weights_of(w, K, seed(w, reply[1]), len(reply[1]["z"]))]
                pick = solve(om[1:], om[0], len(om) - 1)
                for r in reply.values():
                    r["z"] ^= np.append(1, pick).astype(np.uint8)
            if name:
                shift(COIN, lambda x: ONE)(stage, sent, reply)
        return move
    return make


def held(w, reply):
    """The sum of the pieces of the coin that the cheaters hold, over the sets that the rule in force names."""
    use, name, _, owner = w.e(5).drawn_coin(K, "weights")
    return np.bitwise_xor.reduce([w.e(4 if 5 in V else 5).piece(V, K, use, name, 1) for V in w.e(5).keys.sets if owner not in V and V != (4, 5)])


def error(e):
    D = K.total(e.log["K"].at["z"])
    for b, z in e.log["K"].coins:
        D = kmul(D, basis(K, 2 * b - 1, z.tobytes())[0])
    return D


def level(i, coin):
    """All products are flipped, and one value of level i is fitted to the coin that coin() gives."""
    def make(w):
        def move(stage, sent, reply):
            if stage not in ("join", "verdict") and ("level", "K", i) in reply[5]:
                L = basis(K, len(reply[5]["level", "K", i]) + 1, coin(w, reply[5]).tobytes())
                for r in reply.values():
                    r["level", "K", i][-1:] ^= div(K, kmul(error(w.e(5)), L[0]), L[-1])
        return both(shift("z"), move)
    return make


def root(w):
    """The product is flipped, and the reply to the coin is fitted so that the sum of all tested wires is zero."""
    def move(stage, sent, reply):
        name = ("check coin", "K", 0)
        if stage not in ("join", "verdict") and name in reply[5]:
            D = div(K, w.e(5).log["K"].at["z"], K.up(B.at(2)))
            t = solve([num(r) for r in kmul(kmul(UNIT, UNIT), D) ^ kmul(UNIT, ksc(B.at(3), D) ^ ONE)], num(ksc(B.at(2), D) ^ reply[5][name]), 320)
            for r in reply.values():
                r[name] = r[name] if t is None else K.total(UNIT[t == 1])
    return both(shift("z"), move)


def node(net):
    """The coordinator names a node as the first coin, and reads eight left factors from the reply to Open."""
    w = World(net, profile(5, 2, "small", (40, 40), coins="opened"))
    w.batch({}, move=shift(("check coin", "K", 0), lambda x: K.zero(1)))
    x = w.said(("open", "K"))
    if x is None:
        return False
    got = solve([num(c) for c in factors(w, K, 8)], num(x), 8)
    return got is not None and (got == value(B, {j: w.e(j).draw(B, "src", "x", 40) for j in (1, 2, 3)}, (1, 2, 3))[:8]).all()


def room(net):
    """64 products fill eight blocks of eight, and the reply to Open gives all left factors."""
    w = World(net, profile(5, 2, "small", (64, 64), coins="opened"))
    w.batch({})
    got = solve([num(c) for c in factors(w, K, 64)], num(w.said(("open", "K"))), 64)
    return got is not None and (got == w.true(B, lambda o: o.x)).all()


def even_node(net):
    """The reply 2 is no node of the ring, and it is the node 0 modulo 2."""
    w = World(net, profile(5, 2, "squares", 40, coins="opened"))
    w.batch({}, move=shift(("check coin", "R", 0), lambda x: R.up(Z.const(np.array([2], np.uint8)))))
    x = w.said(("open", "R"))
    if x is None:
        return False
    low_bits = lambda y: int("".join(map(str, (y & 1).ravel())), 2)
    got = solve([low_bits(c) for c in factors(w, R, 8)], low_bits(x), 8)
    return got is not None and (got == value(Z, {j: w.e(j).draw(Z, "src", "r", 40, mod=16) for j in (1, 2, 3)}, (1, 2, 3))[:8, 0] & 1).all()


def whole(p, C=(), body={}, outs=(), check=lambda w: True, key="deal"):
    def run_(net):
        w = World(net, p, C, key=key)
        return w.passed(w.batch(body, prep=w.all[:p["N"] - len(outs)], outs=outs)) and check(w)
    return run_


def top_holds(w):
    n = w.pr["size"]
    return (word(w.true(B, lambda o: o.w.ravel()).reshape(4, n)) == (sum(w.p[j].cur.entry for j in w.all) + 64) % 2**11 >> 7).all()


SIGNED = []


def signs(N, f, K_, **more):
    def run_(net):
        w = World(net, profile(N, f, "round", 1536, key=256, **more), key="run")
        S, n = w.all[:f + 1], 0
        for t in range(2):
            g = w.batch(dict(K=K_, S=S))[1]
            n += sum(w.sign(g, S, k, b"%d %d" % (t, k)) for k in range(K_))
        SIGNED.append((f + 1, N, n, 2 * K_))
        return n > 0
    return run_


true_products = lambda w: (w.true(B, lambda o: o.z) == w.true(B, lambda o: o.x) & w.true(B, lambda o: o.y)).all()
two = lambda N, f: dict(K=2, S=tuple(range(1, f + 2)))
honest = [signs(3, 1, 8, link="list"), signs(4, 1, 8, fold=False), signs(5, 2, 6, link="list"),
          *[whole(profile(N, f, "round", 24, link="list", fold=fold), (N,), two(N, f), check=lambda w: lifts(w) == 0) for N, f, fold in ((3, 1, True), (5, 2, True), (7, 2, False))],
          *[whole(profile(N, f, "small", (400, 400), coins="opened", fold=fold), (1,), {}, outs, true_products) for N, f, fold, outs in ((5, 2, True, ()), (6, 2, True, (6,)), (4, 1, False, ()))],
          whole(profile(5, 2, "coarse", 24, coins="opened"), check=top_holds), whole(profile(5, 2, "inputs", 8)),
          whole(profile(5, 2, "squares", 40, coins="opened"), (4, 5)), whole(profile(4, 1, "squares", 40, coins="opened", fold=False), (4,)), whole(profile(5, 2, "squares", 8, coins="opened"), key="run")]
lie = dict(F=false_bits, e=fit_notes, k=lambda k, D, *s: k % 2**43)
table = [
    ("link o1 after the inputs", "the link, the first coin after the inputs: a dealer that sends last passes false lifts", [sends_last] * 2),
    ("link o2 after the quotients", "the link, the second coin after the quotients: fitted quotients pass false lifts", [early_exponents] * 2),
    ("A1 forms from the profile", "A1, forms from the profile: a request names no sums, and false lifts pass", [tie(5, 2, dict(F=false_bits), forms=dict(sums=0))]),
    ("A1 nine sums or more", "A1, nine sums or more: with none, false lifts pass", [tie(5, 2, dict(F=false_bits), sums=0)]),
    ("A2 room for the last mask", "A2, room for the last mask: 64 hidden bits show", [room]),
    ("A2 the gap of ties with no fold", "A2, the gap of ties with no fold: false lifts pass", [tie(4, 1, dict(F=false_bits), fold=False), tie(7, 2, dict(F=false_bits), fold=False), tie(4, 1, dict(F=false_bits), fold=False, link="list")]),
    ("A2 the wire 0", "A2, the wire 0: all pass on two digests, and points fit no polynomial", [two_views]),
    ("A2 a blind for each wire", "A2, a blind for each wire: a false coin cancels a false product", [products(1, root)] * 4),
    ("A3 weights after round r1", "A3, weights after round r1: false lifts pass", [tie(3, 1, dict(F=kernel), link="list"), tie(5, 2, dict(F=kernel), link="list")]),
    ("A5 quotients under chi", "A5, quotients under the exponents: fitted quotients pass false lifts", [tie(3, 1, dict(F=false_bits, e=fit_notes, k=fit_quotients), link="list")] * 3),
    ("A6 a value for each coin", "A6, a value for each coin: 40 false products pass", [products(40, level(1, lambda w, r: w.e(5).log["K"].coins[0][1]), 40)]),
    ("A6 coins over all sets", "A6, coins over all sets: false products pass", [products(400, cancel(held), 100)]),
    ("A7 weights after the last reply", "A7, weights after the last reply: false products pass, with nobody corrupt", [products(400, cancel(lambda w, r: r.get(COIN, ONE)), 100, ()), products(400, cancel(lambda w, r: r.get(COIN, ONE)), 100, (), 4, 1, fold=False)]),
    ("A7 zeta after its level", "A7, a coin after its level: 40 false products pass", [products(40, level(0, lambda w, r: r.get(("check coin", "K", 0), UNIT[99:100])), 40)]),
    ("A8 no node", "A8, no node: eight hidden bits show", [node]),
    ("A8 nodes modulo 2", "A8, nodes modulo 2: the same, in the ring", [even_node]),
    ("A8 the coin less its reply", "A8, the coin less its reply: false products pass, with nobody corrupt", [products(400, cancel(lambda w, r: ONE, True), 100, ()), products(400, cancel(lambda w, r: ONE, True), 100, (), 4, 1, fold=False)]),
    ("B2 a tie for each value", "B2, ties of the rounding: false lifts pass", [tie(5, 2, dict(F=false_bits)), tie(3, 1, dict(F=false_bits), link="list")]),
]
idle = [
    ("A1 opened coins with no tie", "A1, opened coins with no tie", [tie(5, 2, dict(F=false_bits), coins="opened"), tie(5, 2, lie | dict(tree=down), coins="opened")]),
    ("A5 notes under chi", "A5, notes under the exponents", [tie(3, 1, lie, link="list"), tie(3, 1, lie | dict(tree=down), link="list")]),
    ("A5 part 0 under the tree", "A5, part 0 under the coins of the tree", [tie(3, 1, lie, link="list"), tie(3, 1, lie | dict(tree=down), link="list")]),
]
