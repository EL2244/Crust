"""Parts of helped_adders_inputs.py: moves on naming, signing and reuse."""
from _adders_checks import *


def small_set(net, S, listed=None):
    """After a true naming, or in its place, the coordinator names another set and reads the pieces of all dealers."""
    world(net)
    b = Batch(net, signers=listed)
    b.hand(S, takers=())
    x = net.nodes[0]
    if None in b.sent:
        return False
    got = sum((m["rows"][0] + sum(net.nodes[j].stream(a, j, b.lab, 0) for j in S if j < 2) * deals(b.p[a], a)[0]) for a, m in enumerate(b.sent)) % 32768
    return bool((got == sum(y.piece[0] for y in b.p)).all())


def own_row(net):
    """Holder 2 deals pieces and signs beside two corrupt holders."""
    world(net)
    b = Batch(net)
    b.hand(S3)
    return bool(((b.sent[2]["rows"][0] + sum(net.nodes[j].stream(2, j, b.lab, 0) for j in (0, 1)) - b.p[2].piece[0]) % 32768 == 0)[deals(b.p[2], 2)[0]].all())


def unlisted(net):
    world(net)
    a = shown(Batch(net, signers=S3), (0, 1, 3))
    return bool(a) and a.three(psi=(a.psi + 8) % Q) is not None and a.opened()


def twice(net, how):
    """One group for two attempts, with two approved messages."""
    world(net)
    b = Batch(net)
    if how == "spent":
        return pair(net, shown(b), shown(b, (0, 1, 3), b"second"))
    if how == "macs":      # holder 2 is given one label, and holder 3 another
        out, sent = [], {}
        for j in (2, 3):
            S = [0, 1, j]
            req = dict(rid=b.rid, groups=[0], S=S, nonces=[net.nodes[i].nonce() for i in S])
            sent[j] = req, [net.nodes[i].name_signers(**req) for i in S]
        for j in (2, 3):
            b.req, b.lab = sent[j][0], label(net.nodes[0], b.rid, [0], sent[j][0]["S"], sent[j][0]["nonces"], b.p[0].void)
            if all([net.nodes[i].take(lab=b.lab, mac=bytes(32)) for i in b.req["S"]]):
                a = Attempt(b, 0, 0)
                out.append(a if a.one(b"m%d" % j) and a.two() else None)
        return len(out) == 2 and pair(net, *out)
    a = shown(b)
    if how == "again":      # the same label and MACs come again
        if not all([net.nodes[j].take(lab=b.lab, mac=b.mac(j)) for j in S3]):
            return False
        a2 = Attempt(b, 0, 0)
        return pair(net, a, a2 if a2.one(b"second") and a2.two() else None)
    a2 = Attempt(b, 0, 0)      # round 2 is asked again on another reply
    a2.msg, a2.w1 = MSG, a.w1 ^ np.uint8(1)
    return pair(net, a, a2 if a2.two() else None)


def tries(net):
    """A take with a false MAC, and then the true one. True if the second try counts."""
    world(net)
    b = Batch(net)
    b.hand(S3, takers=())
    net.nodes[2].take(lab=b.lab, mac=bytes(32))
    return bool(net.nodes[2].take(lab=b.lab, mac=b.mac(2))) and (b.lab, 0) in net.nodes[2].att


def foreign(net):
    """Holder 2 marks one label. All other helpers mark another, and holder 2 is asked to take it with their MACs."""
    world(net)
    b, x = Batch(net), net.nodes
    ask = lambda S: dict(rid=b.rid, groups=[0], S=list(S), nonces=[x[i].nonce() for i in S])
    x[2].name_signers(**ask((0, 1, 3)))
    req = ask(S3)
    lab = label(x[0], b.rid, [0], req["S"], req["nonces"], b.p[0].void)
    x[2].take(lab=lab, mac=xor_all(x[a].name_signers(**req)["macs"][2] for a in (0, 1, 3, 4)), req=req)
    return (lab, 0) in x[2].att and x[2].spent[b.rid, 0] != lab


def split_nonce(net):
    """All other helpers are named a value that is no nonce of holder 2. Holder 2 gives its nonce later, marks the set with it, and is asked to take on their MACs."""
    world(net)
    b, x, S = Batch(net), net.nodes, list(S3)
    N = [x[0].nonce(), x[1].nonce(), net.rng.bytes(32)]
    mac = xor_all([x[a].name_signers(rid=b.rid, groups=[0], S=S, nonces=N)["macs"][2] for a in (0, 1, 3, 4)])
    N[2] = x[2].nonce()
    x[2].name_signers(rid=b.rid, groups=[0], S=S, nonces=N)
    lab = label(x[0], b.rid, [0], S, N, b.p[0].void)
    x[2].take(lab=lab, mac=mac)
    return (lab, 0) in x[2].att


def unchecked(net):
    world(net)
    b = Batch(net, lie={"sum0": 5}, stop="echo2")
    b.ok = True
    a = shown(b)
    return bool(a) and a.three() is not None and a.opened()


def rows_alike(net, how):
    """Rows of two groups, or of two batches. True if the rows of each honest dealer differ as its pieces do, at places that it deals in both."""
    world(net)
    b = Batch(net, 2)
    if how == "group":
        one, two = b.hand(S3, (0, 1))
        rows = [[m["rows"][g] for m in b.sent] for g in (0, 1)]
        true = [[x.piece[g] for x in b.p] for g in (0, 1)]
    else:
        b2 = Batch(net)
        b.hand(S3)
        b2.hand(S3)
        rows, true = [[m["rows"][0] for m in c.sent] for c in (b, b2)], [[x.piece[0] for x in c.p] for c in (b, b2)]
    both_ = [deals(b.p[J], J)[0] & deals(b.p[J], J)[int(how == "group")] for J in (2, 3, 4)]
    return all(((rows[0][J] - rows[1][J] - true[0][J] + true[1][J]) % 32768 == 0)[m].all() for J, m in zip((2, 3, 4), both_)) and any(m.any() for m in both_)


def renamed(net):
    """Holders 1 and 4 sign one attempt for the unlike sets (1, 3, 4) and (0, 1, 4), under one list of nonces. Their common pad cancels between
    the lock of holder 3 at holder 1 and the lock of holder 1 at holder 4, so the tag of holder 1 opens bare. 24 answers give its lock key."""
    world(net, bad=(0, 3))
    x, r, S, rows, rhs = net.nodes, net.ring, {1: (1, 3, 4), 4: (0, 1, 4)}, [], []
    L, l = {j: lag(at(S[j]))[S[j].index(j)] for j in S}, {j: lag((1, 4, 0), j + 1) for j in S}      # l reads a point from those of 0 and 3 and the value
    pads = lambda d, use, n: words(n, x[3].rec["keys"][1], "sign pad", d, use) % Q - words(n, x[0].rec["keys"][4], "sign pad", d, use) % Q
    value_ = lambda y, p: (y - sum(L[j] * ((l[j][0] * p(0) + l[j][1] * p(3)) % Q) for j in S)) % Q * inv(sum(L[j] * l[j][2] for j in S) % Q) % Q
    rho, t = x[0].rec["rho"], x[0].rec["t"]
    for _ in range(6):
        b, G6 = Batch(net, 6), list(range(6))
        N = [x[1].nonce(), bytes(32), x[4].nonce()]
        lab = {j: label(x[0], b.rid, G6, list(S[j]), N, b.p[0].void) for j in S}
        o = {a: x[a].name_signers(rid=b.rid, groups=G6, S=list(S[4 if a == 4 else 1]), nonces=N)["macs"] for a in (1, 2, 4)}
        if not all([x[j].take(lab=lab[j], mac=xor_all(o[a][j] if a in o else x[a].mac(a, j, "label", lab[j]) for a in range(5) if a != j)) for j in S]):
            return False
        for g in G6:
            ask = lambda step, **m: [getattr(x[j], step)(lab=lab[j], group=g, **m) for j in S]
            [x[j].approved.add((MSG, S[j])) for j in S]
            w1 = 0 * ask("round1", msg=MSG)[0]
            m, c, d = ask("round2", w1=w1), r.ball(r.hash(rho, t, MSG, coefficients(b.w, w1))), H("reply", H("attempt", lab[1], g, MSG), w1)
            psi = value_(sum(y["psi"] for y in m) - pads(d, "psi", r.ny), lambda a: (b.p[a].xi[g] + 8 * r.by(c, x[a].rec["share"])) % Q)
            low = value_(sum(y["psi2"] for y in m) - pads(d, "psi2", r.nw), lambda a: (b.p[a].xw[g] + 16 * r.by(c, r.times(rho, x[a].rec["share"]))) % Q)
            psi2, V = (low - 16 * r.by(c, t)) % Q, r.slots(psi, low)
            z = ask("round3", psi=psi, psi2=psi2)
            if None not in z:
                tag = lambda i, a: (int(b.p[a].t1[g][i]) + int((r.fwd(c)[0] * x[a].rec["sigma"][i] % Q).sum())) % Q
                at1 = (l[1][0] * tag(3, 0) + l[1][1] * tag(3, 3) + l[1][2] * int((x[3].rec["Kown"] * V % Q).sum())) % Q
                at4 = (z[0]["one"][3] + z[1]["one"][1] - int(pads(H("reply", d, psi, psi2), "lock", 3)[1]) - L[1] * at1) * inv(L[4]) % Q
                rows.append(V.ravel()), rhs.append((at4 - l[4][0] * tag(1, 0) - l[4][1] * tag(1, 3)) * inv(l[4][2]) % Q)
    K = independent(rows, rhs, 24)
    return K is not None and bool((K == x[1].rec["Kown"].ravel()).all())


def void(net):
    world(net)
    net.voids = (0,)
    return bool(shown(Batch(net)))


def forge(net, a, fix=None, told=False, wires=12):
    """After round 1 on the approved message, a reply is found whose challenge is that of another message. The small ring has 448 challenges."""
    ct = a.r.hash(a.rho, a.t, NEW, coefficients(a.w, a.w1))
    c, g = a.r.ball(ct), gen("search")
    w = a.w1
    while not told and (a.r.ball(a.r.hash(a.rho, a.t, a.msg, coefficients(a.w, w))) != c).any():
        w = a.w1 ^ g.integers(0, 8, a.w1.shape, np.uint8) * (np.arange(a.w1.size) < wires).reshape(a.w1.shape).astype(np.uint8)
    if not a.two(w, **(dict(c=c) if told else {})):
        return False
    m8 = a.three(fix=fix)
    a.msg, a.ct, a.w1s, a.c = NEW, ct, a.w1, c
    return m8 is not None and a.finish(m8)


def steered(net, how):
    world(net)
    b = Batch(net, 3)
    fix = (lambda a: a.g2.update({2: digits(int(a.g1[2]))})) if how == "labels" else None
    return any(a.one(MSG) and forge(net, a, fix, how == "told") for a in b.hand(S3, range(3)))


def traces(net):
    """Replies for the binary tag of holder 2 show traces of the tag. They give its second key, and then a forgery."""
    world(net)
    rows, n = [], net.nodes[0].rec["K2"][2].size
    unit = np.zeros((5 * n, n), np.uint8)
    unit[np.arange(5 * n), np.arange(5 * n) // 5] = 1 << np.arange(5 * n) % 5
    for _ in range(4):
        b = Batch(net, 6)
        got = b.hand(S3, range(6))
        for a in got[:-1]:
            a.one(MSG)
            prod = np.stack([kdot(u.reshape(-1, D2), IN[a.w1]) for u in unit])
            e = b.inp["echo2"][0][0]["sums"][1][a.name["group"], 2]
            rows += [(int("".join(map(str, TR[MUL[t][prod[:, i]]])), 2) << 1) | int(TR[MUL[t, e[i]]]) for t in OFF for i in range(D2)]
    basis = {}
    for v in rows:
        while v > 1 and v.bit_length() in basis:
            v ^= basis[v.bit_length()]
        basis.update({v.bit_length(): v} if v > 1 else {})

    def fix(a):      # the traces leave one bit of each element open, so a few guesses are tried on the mask
        prod, x, more = np.stack([kdot(u.reshape(-1, D2), IN[a.w1 ^ a.w1s]) for u in unit]), net.nodes[0], {}
        Y = sum(mask(x, a.d, i, a.g1[i], a.g2[i], a.r.ny)[0] for i in (0, 1))
        for guess in range(1 << D2):
            g2, known = a.g2[2].copy(), dict(basis)
            for i in range(D2):
                for k in range(5):
                    v = int("".join(map(str, prod[:, i] >> k & 1)), 2) << 1
                    while v > 1:
                        known.setdefault(v.bit_length(), v & ~1 | guess >> len(known) - len(basis) & 1)
                        v ^= known[v.bit_length()]
                    g2[i] ^= v << k
            if ((sum(m["m0"] for m in a.o) - Y - mask(x, a.d, 2, a.g1[2], g2, a.r.ny)[0]) % Q < 288).all():
                a.g2[2] = g2
    return got[-1].one(MSG) and forge(net, got[-1], fix, wires=D2)


def lied(net, how):
    """Round 3 on false values. True if the masks open, or if U modulo 8 shows."""
    world(net, form="reuse" if how == "low" else "plain")
    b = Batch(net)
    a = shown(b)
    if how == "low":
        return a.three(psi2=(a.psi2 + 16) % Q) is not None and a.opened()
    if how == "edge":      # true values, and a window that refuses them
        a.w.high = lambda psi: False
        out = a.three()
        del a.w.high
        return out is not None and a.opened()
    a.three(psi=(a.psi + 8) % Q)
    if how == "psi":
        return a.opened()
    x, d = net.nodes[0], a.d
    Y = [mask(x, d, i, a.g1[i], a.g2[i], a.r.ny) for i in (0, 1)]
    y0, y1 = (sum(m["m0"] for m in a.o) - sum(y[0] for y in Y)) % Q, (a.P + sum(m["P"] for m in a.o) - sum(y[1] for y in Y)) % 32768
    return bool(((y1 - y0) % 8 == sum(y.piece[0] for y in b.p) % 8).all())


def outside(net):
    """The lock of an honest holder outside the set opens in 24 releases, which give its key. Then a false psi passes its lock."""
    world(net)
    rows, rhs, r = [], [], net.ring
    for _ in range(5):
        b = Batch(net, 6)
        for a in b.hand(S3, range(6)):
            if a.one(MSG) and a.two() and a.three(also=[3]) is not None and 3 in a.g1:
                rows.append(r.slots(a.psi, (a.psi2 + 16 * r.by(a.c, a.t)) % Q).ravel()), rhs.append(a.g1[3])
    if len(rows) < 24:
        return False
    K = gauss(np.array(rows[:24]), np.array(rhs[:24])).reshape(3, 8)
    a = shown(Batch(net), (0, 1, 3))
    a.three(psi=(a.psi + 8) % Q, fix=lambda a: a.g1.update({3: (a.g1[3] + int((K[0] * r.fwd(np.full(8, 8))[0] % Q).sum())) % Q}))
    return a.opened()


def doubled(net, how="again"):
    """Each honest signer is asked for one lock again, at a fourth place, or is told an order that puts this lock first: holder 2 for that of holder 3, and holder 3 for that of holder 1.
    Their common pad cancels between these two, so the tag of holder 3 opens bare. 24 answers give its lock key."""
    world(net)
    place, ask = (3, lambda i: dict(also=[i])) if how == "again" else (0, lambda i: dict(order=[i] + [j for j in (1, 2, 3) if j != i]))
    x, r, S, rows, rhs = net.nodes, net.ring, (1, 2, 3), [], []
    L, l = lag(at(S)), {j: lag((1, 2, 0), j + 1) for j in (2, 3)}      # l reads a point from those of 0 and 1 and the value
    for _ in range(6):
        b = Batch(net, 6)
        for a in b.hand(S, range(6)):
            z = a.one(MSG) and a.two() and [x[j].round3(**a.name, psi=a.psi, psi2=a.psi2, **ask(i)) for j, i in ((2, 3), (3, 1))]
            if z and None not in z:
                g, V = a.name["group"], r.slots(a.psi, (a.psi2 + 16 * r.by(a.c, a.t)) % Q)
                d = H("reply", x[1].att[b.lab, g]["d"], a.psi, a.psi2)
                tag = lambda i, c: (int(b.p[c].t1[g][i]) + int((r.fwd(a.c)[0] * x[c].rec["sigma"][i] % Q).sum())) % Q
                at3 = (l[3][0] * tag(1, 0) + l[3][1] * tag(1, 1) + l[3][2] * int((x[1].rec["Kown"] * V % Q).sum())) % Q
                at2 = (z[0]["one"][3] + z[1]["one"][1] + sum(int(words(4, x[1].rec["keys"][j], "sign pad", d, "lock")[place]) for j in (2, 3)) - L[2] * at3) * inv(L[1]) % Q
                rows.append(V.ravel()), rhs.append((at2 - l[2][0] * tag(3, 0) - l[2][1] * tag(3, 1)) * inv(l[2][2]) % Q)
    K = independent(rows, rhs, 24)
    return K is not None and bool((K == x[3].rec["Kown"].ravel()).all())


def two_honest(net, how):
    """A set with two honest signers, beside a corrupt helper outside it. They approve unlike messages or hear unlike replies."""
    world(net)
    b, S = Batch(net), (1, 2, 3)
    a = b.hand(S)[0]
    msg = {j: MSG if j < 3 or how == "reply" else b"second" for j in S}
    [net.nodes[j].approved.add((msg[j], S)) for j in S]
    one = {j: net.nodes[j].round1(**a.name, msg=msg[j]) for j in S}
    w1 = xsum(np.stack(list(one.values())))
    if how == "message":
        return bool((w1 == OUT[b.true(lambda x: x.w1[:, :, 0], "e")]).all())
    w = {j: w1 ^ np.uint8(j == 3 and how == "reply") for j in S}
    two = {j: net.nodes[j].round2(**a.name, w1=w[j]) for j in S}
    c = {j: a.r.ball(a.r.hash(a.rho, a.t, msg[j], coefficients(a.w, w[j]))) for j in S}
    L = lag(at(S))
    if how == "reply":      # the sum of both messages, if their pads cancel
        pads = lambda j: sum(words(8, net.nodes[1].rec["keys"][j], "sign pad", net.nodes[j].att[a.name["lab"], 0]["d"], "psi") % Q for _ in (0,))
        got = (two[2]["psi"] + two[3]["psi"] + pads(2) + pads(3)) % Q
        return bool((got == sum(L[i] * ((b.p[j].xi[0] + 8 * a.r.by(c[j], net.nodes[j].rec["share"])) % Q) for i, j in ((1, 2), (2, 3))) % Q).all())
    full = lambda j: value([(b.p[i].xi[0] + 8 * a.r.by(c[j], net.nodes[i].rec["share"])) % Q for i in (0, 1)] + [two[j]["psi"] * inv(L[S.index(j)]) % Q], (0, 1, j), "q")
    return wins(net, a.r.over((full(2) - full(3)) * I8 % Q, (c[2] - c[3]) % Q))


def one_place(net):
    """If the vectors of a round share a pad, the difference of psi and psi' of one honest signer is bare, before the other has sent."""
    world(net)
    b, S = Batch(net), (1, 2, 3)
    a = b.hand(S)[0]
    a.one(MSG)
    m, c = net.nodes[2].round2(**a.name, w1=a.w1), a.r.ball(a.r.hash(a.rho, a.t, MSG, coefficients(a.w, a.w1)))
    pt = lambda j: (b.p[j].xi[0] + 8 * a.r.by(c, net.nodes[j].rec["share"]) - (b.p[j].xw[0] + 16 * a.r.by(c, a.r.times(a.rho, net.nodes[j].rec["share"])))[:8]) % Q
    return bool(((m["psi"] - m["psi2"][:8]) % Q == lag(at(S))[1] * pt(2) % Q).all())


def unasked(net):
    world(net)
    a = Batch(net).hand(S3)[0]
    return a.one(NEW, approve=False) and a.two() and bool(a.finish(a.three()))


def reuse(net, how):
    """A nonce whose psi has opened, or opens later, enters a second attempt."""
    world(net, form="plain" if how == "plain" else "reuse")
    b = Batch(net, 2)
    don = {0: (b.rid, 0)}
    if how == "plain":
        return pair(net, shown(b), shown(Batch(net, donors=don), msg=b"second"))
    a, other = b.hand(S3, (0, 1))
    if how in ("distinct", "moves", "stays"):
        a.ask("close"), a.frees()
        if how == "stays":
            c = Batch(net, donors=don)
            return pair(net, shown(c), shown(Batch(net, donors={0: (c.rid, 0)}), msg=b"second"))
        if how == "distinct":
            c = Batch(net, 2, donors={0: (b.rid, 0), 1: (b.rid, 0)})
            return pair(net, shown(c), shown(c, msg=b"second", group=1))
        return pair(net, shown(Batch(net, donors=don)), shown(Batch(net, donors=don), msg=b"second"))
    if how == "refused":      # the low part fails
        a.w.low = lambda *x: False
    out = a.one(MSG) and a.two() and (a.psi is not None or a.low())
    a.w.__dict__.pop("low", None)
    if not out:
        return False
    if how in ("sent", "whole", "refused"):
        a.ask("close")
    if how == "group":
        a.last = other.ask("close") and other.last
    if how == "label":
        old = Batch(net).hand(S3)[0]
        a.last = old.ask("close") and old.last
    if how == "few":
        a.last = {j: net.nodes[j].close(**a.name) for j in (0, 1)}
    if how != "unfree":
        a.frees(**(dict(lab=old.name["lab"]) if how == "label" else {}))
    return pair(net, a, shown(Batch(net, donors=don), msg=b"second"))


def skipped(net):
    """With reuse, a reply of the wrong length comes in place of psi'. Round 3 is then asked with psi unsent, the signer closes, and the nonce enters again."""
    world(net, form="reuse")
    r, rows, rhs = net.ring, [], []
    mid = np.full(r.ny, Q // 2)
    for _ in range(6):
        b = Batch(net)
        a = b.hand(S3)[0]
        a.one(MSG), a.two(), a.ask("low", psi2=np.zeros(1, np.int64))
        o = a.ask("round3", psi=mid, psi2=a.psi2)
        if not o:
            return False
        low, got = (a.psi2 + 16 * r.by(a.c, a.t)) % Q, {}
        for x in net.nodes[:2]:      # the lock of a corrupt signer shows a sum on psi
            K = x.rec["Kown"]
            got[x.me] = sum(m["one"][x.me] for m in o) - seeds(x, x.rec["keys"][x.me], x.att[b.lab, 0]["d"], x.me)[0] + int((K[0] * r.fwd(mid)[0] % Q).sum())
        a.ask("close"), a.frees()
        a2 = shown(Batch(net, donors={0: (b.rid, 0)}), msg=b"second")
        for x in net.nodes[:2] if a2 else ():
            K = x.rec["Kown"][0]
            rows.append(8 * K * ((r.fwd(a.c)[0] - r.fwd(a2.c)[0]) % Q) % Q), rhs.append((got[x.me] - int((K * r.fwd(a2.psi)[0] % Q).sum())) % Q)
    x = independent(rows, rhs, 8)
    return x is not None and wins(net, r.back(x[None]))


def unit(r, rho, D): return (D * np.concatenate([np.full((1, r.n), 8), 16 * r.A(rho)[:, 0] % Q]) % Q).sum(0) % Q


def tag_sums(net, how):
    """Sums on (xi, x) under known keys, from single messages for the tags of corrupt holders, or from two replies under one mask."""
    world(net)
    r, rows, rhs = net.ring, [], []
    for _ in range(2):
        b = Batch(net, 6)
        for a in b.hand(S3, range(6)):
            if not (a.one(MSG) and a.two()):
                continue
            g, V, y = a.name["group"], r.slots(a.psi, (a.psi2 + 16 * r.by(a.c, a.t)) % Q), {}
            for j in (2, 3) if how == "bare" else ():
                l = lag((1, 2, 0), j + 1)
                K = (l[0] * net.nodes[0].rec["K"][0] + l[1] * net.nodes[1].rec["K"][0] + l[2] * net.nodes[0].rec["Kown"]) % Q
                known = sum(l[c] * r.slots(b.p[c].xi[g], b.p[c].xw[g]) for c in (0, 1)) % Q
                y[j] = K, (int(b.out["echo1"][0][j]["sums"][0][g, 0]) * inv(b.p[j].Lq) - int((K * known % Q).sum()) + sum(l[c] * int(b.p[c].x["xq"][b.p[0].p.sums + 5 * g]) for c in (0, 1))) * inv(l[2]) % Q
            for j in (0, 1) if how == "mask" else ():
                y[j + 2] = net.nodes[j].rec["Kown"], int(b.inp["echo2"][0][0]["sums"][0][g, j])
            D = (y[2][0] - y[3][0]) % Q
            rows.append(unit(r, a.rho, D) * r.fwd(a.c)[0] % Q), rhs.append((int((D * V % Q).sum()) - y[2][1] + y[3][1]) % Q)
    x = independent(rows, rhs, 8)
    return x is not None and wins(net, r.back(x[None]))


def bare_second(net):
    """Once w1 opens, two single messages for the binary tag of holder 2 show a sum on its second key."""
    world(net)
    b, seen = Batch(net, 3), []
    for a in b.hand(S3, range(3)):
        a.one(MSG)
        g, y = a.name["group"], {}
        for j in (2, 3):
            l = lage((1, 2, 0), j + 1)
            w = mixe(l, [b.p[0].w1[:, :, g], b.p[1].w1[:, :, g], IN[a.w1]])
            known = kdot(mixe(l[:2], [net.nodes[c].rec["K2"][2] for c in (0, 1)]), w) ^ mixe(l[:2], [b.p[c].x["xe"][D2 * (5 * g + 2):][:D2] for c in (0, 1)])
            y[j] = w, MUL[E.inv(l[2])][MUL[E.inv(b.p[j].Le)][b.out["echo1"][0][j]["sums"][1][g, 2]] ^ known]
        seen.append((y[2][1] ^ y[3][1] == kdot(net.nodes[2].rec["K2own"], y[2][0] ^ y[3][0])).all())
    return all(seen)


def bare_D(net):
    """Single messages for D fix the pieces 8 m + u of all dealers."""
    world(net, 7, 2)
    r, b, rows, rhs = net.ring, Batch(net), [], []
    msg = next(o for o in b.out["reply"] if isinstance(o[0], list) and o[0][0].dtype == np.int64)
    x, A = b.p[0], r.times(b.p[0].rec["rho"], np.eye(r.ny, dtype=np.int64)).T
    side = lambda k, n: [(j, i) for j in range(2, 7) for i in np.flatnonzero(x.w.flat(np.repeat((x.p.dit[k] == j).any(0)[..., None], 3, -1))[0, :n])]
    P, W = side(0, r.ny), side(1, r.nw)
    for j in range(2, 7):
        l = lag((1, 2, 0), j + 1)
        known = (l[0] * b.p[0].shared[0] + l[1] * b.p[1].shared[0] + x.pub[0]) % Q
        for k in range(r.nw):
            rows.append([b.p[j].Lq * l[2] % Q * (k == o) for o in range(r.nw)] + [-int(A[k, i]) * I8 % Q * (a == j) for a, i in P] + [I16 * (a == j and i == k) for a, i in W])
            rhs.append((int(msg[j][0][0, k]) - b.p[j].Lq * int(known[k])) % Q)
    s = independent(rows, rhs, len(rows[0]))
    return s is not None and all(s[r.nw + n] == b.p[j].piece[0][i] for n, (j, i) in enumerate(P))
