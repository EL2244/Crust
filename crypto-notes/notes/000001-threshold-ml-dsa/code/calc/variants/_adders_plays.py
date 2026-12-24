"""Parts of helped_adders_inputs.py: moves on keys and on the secrecy of a batch. A play reads messages and the state of corrupt parties. Batch.true serves only to judge it."""
from _adders_lead import *

S3, MSG, NEW = (0, 1, 2), b"approved", b"not approved"


def world(net, M=5, h=2, form="plain", **kw): return Keygen(net, M, h, form, **kw).ok
def wins(net, s): return s is not None and bool((fips.centre(s) == net.s1).all())
def solve(a, xi): return a.r.over((a.psi - xi) * I8 % Q, a.c)
def pair(net, a, b, d=0): return bool(a and b) and (a.c != b.c).any() and wins(net, a.r.over((a.psi - b.psi - d) * I8 % Q, (a.c - b.c) % Q))
def sums(b, k=0): return b.inp["reply"][0][-1]["sums"][k]
def extend(js, rows, z, kind="q"): return mix(lag(at(js), z), rows) if kind == "q" else mixe(lage(at(js), z), rows)


def shown(b, S=S3, msg=MSG, group=0, **kw):
    """Naming and rounds 1 and 2 on one attempt, with psi open."""
    got = b.ok and b.hand(S, (group,), **kw)
    return got[0] if got and got[0].one(msg) and got[0].two() and (got[0].psi is not None or got[0].low()) else None


def nonce(b, get):
    """The nonce of attempt 0, from the masks of all dealers."""
    x, out = b.p[min(b.net.bad)], np.zeros(b.p[-1].p.col[0].shape + (3,), np.int64)
    for J in range(x.M):
        own = {y: get(y, J).copy() for y in x.p.first(J) if y[0] != "x"}
        x.apply(own, lambda y: y, b.inp["inputs"][0][-1]["lists"][J])
        out[x.p.col[0] == J] = gamma(decode(x.p, own.get)["F", 0])
    return x.w.flat(np.tensordot(x.w.E, out, 1))[0, :x.ring.ny] % Q


def told_clear(net):
    world(net, 7, 2)
    b = Batch(net)
    x, a = b.p[0], shown(b)

    def get(y, J):
        if J < 2:
            return b.p[J].own[y] if y[:3] in ("top", "low") else b.p[J].dealt_values[y, J]
        names = lambda j: [z for z, (k, _) in x.p.first(J).items() if j not in x.follow(J, x.many(k, z))]
        j = next(j for j in range(2, 7) if j != J and y in names(j))
        return value([b.p[0].dealt_values[y, J], b.p[1].dealt_values[y, J], b.out["names"][0][J][j][names(j).index(y)]], (0, 1, j), "q" if y == "nu" else "e")
    return wins(net, solve(a, nonce(b, get)))


def second_batch(net, how):
    """Two batches whose streams, pads or draws do not name the batch."""
    world(net, 7, 2)
    b, b2 = Batch(net), Batch(net)
    a, a2 = shown(b), shown(b2, msg=b"second")
    if how == "draw":
        a.three()
        return a.opened() and bool((a.PP == sum(x.piece[0] for x in b2.p)).all())
    return pair(net, a, a2, (sums(b) - sums(b2))[0] if how == "stream" else (bare(b, b2)))


def bare(b, b2=None, whose=None):
    """The nonce, or a difference of two, from messages of helpers that add no term to a Sum."""
    out, p = [], b.p[0].p
    free = b.w.flat(np.repeat(np.stack([np.select([~(p.col[0] == j).any(0) for j in range(2, 7)], range(2, 7))] * b.w.k)[..., None], 3, -1))[0]
    two = lambda f: (f(b) - (f(b2) if b2 else 0)) % Q
    for i in range(b.net.ring.ny):
        j = int(free[i])
        pt = -two(lambda c: c.out["inputs"][0][j][0][0, i]) * inv(b.p[j].Lq) % Q
        out.append((two(lambda c: sums(c)[0, i]) + value([two(lambda c: c.p[0].x["xq"][i]), two(lambda c: c.p[1].x["xq"][i]), pt], (0, 1, j), "q")) % Q)
        whose is None or whose.append(j)
    return np.array(out)


def no_pad(net):
    world(net, 7, 2)
    b = Batch(net)
    return wins(net, solve(shown(b), bare(b)))


def one_pad(net):
    world(net, 7, 2)
    b, who = Batch(net), []
    got, true = bare(b, whose=who), b.true(lambda x: x.xi[0])
    return all((got[i] - got[i + 1] - true[i] + true[i + 1]) % Q == 0 for i in range(len(who) - 1) if who[i] == who[i + 1])


def one_mask(net):
    world(net)
    b = Batch(net)
    a, e = shown(b), sums(b)[0]
    return any(wins(net, solve(a, (e - e[0] + a.psi[0] - 8 * k) % Q)) for k in range(-12, 13))


def bare_ands(net):
    """Each AND of the first round: the pair of factors that fits the messages of all honest helpers."""
    world(net, 7, 2)
    b, guess = Batch(net, stop="reply"), IN[np.indices((8, 8, 8)).reshape(3, -1, 1)]
    e, ok = b.inp["reply"][0][0]["sums"][2].ravel(), True
    pts = [[b.p[j].log[0][0], b.p[j].log[0][1], b.p[j].log[0][2] ^ IN[e]] for j in (0, 1)]
    for j in range(2, 7):
        w = lage((1, 2, 0), j + 1)
        x, y, r = (MUL[w[0]][pts[0][k]] ^ MUL[w[1]][pts[1][k]] ^ MUL[w[2]][guess[k]] for k in range(3))
        ok = ok & (OUT[MUL[b.p[j].Le][MUL[x, y] ^ r]] == b.out["inputs"][0][j][2].ravel())
    return bool((ok.sum(0) == 1).all() and (guess[0, ok.argmax(0), 0] == b.true(lambda x: x.log[0][0], "e")).all())


def same_stream(net):
    world(net)
    b = Batch(net, stop="inputs")
    L = b.out["dealt"][0]
    return all(((L[J]["carry1"] ^ L[J]["m0"][:len(L[J]["carry1"])]) >> 3 == b.p[J].own["m0"][:len(L[J]["carry1"])] >> 3).all() for J in (2, 3, 4))


def new_pieces(net, how):
    """Dealers list new pieces often here, since one value in eight counts as the smaller preimage."""
    world(net)
    net.period, seen = 8, []
    for _ in range(4):
        b = Batch(net, stop="inputs")
        for J in (2, 3, 4):
            x, o = b.out["dealt"][0][J], b.p[J]
            if x is None or not hasattr(o, "val"):
                continue
            F = [o.val["F", k][i] for k, i in x["places"]]
            if how == "old":      # the low three bits were ones, so the list shows them in each piece that changed
                got = [bits5(l, 23 - o.p.b[k], 3)[:3] for (k, _), (_, l) in zip(x["places"], x["new"])]
                seen += [number(1 - g[:, c]) == f[c] % 8 for g, f in zip(got, F) for c in range(3) if g[:, c].any()]
            else:
                seen += [(x["new"][0][1][0] ^ l[0]) == (pack5(planes(F[0], 4))[0] ^ pack5(planes(f, 4))[0]) for (_, l), f in zip(x["new"][1:], F[1:])]
    return len(seen) > 3 and all(seen)


def named(net, how):
    """The task names the row, the dealers of the columns or the dealers of the dithers."""
    world(net)
    b = Batch(net, **{"row": dict(row=1), "columns": dict(order=[0, 1, 0, 1]), "dithers": dict(dithers=[0, 1])}[how])
    a = shown(b)
    if how == "dithers":
        return bool(a) and bool((sum(b.p[j].piece[0] for j in (0, 1)) == sum(x.piece[0] for x in b.p)).all())
    if how == "columns":
        return wins(net, solve(a, nonce(b, lambda y, J: b.p[J].own[y] if J < 2 else 0 * b.p[0].pt[y, J])))
    x, known = b.p[0], sum(y.mine_at(gamma(y.val["F", 0]), y.p.col[0]) for y in b.p[:2])
    w = int(np.argmax((x.p.col[0][:, 0] < 2).sum(0)))      # a wire with two corrupt columns of three
    c = int(np.argmax(x.p.col[0][:, 0, w] >= 2))
    u = np.array([x.w.E[1, c], -x.w.E[0, c]])
    i = 6 * w
    return bool(a) and (x.p.col[0][:, 0, w] < 2).sum() == 2 and int(u @ (a.psi[i:i + 2] - x.w.E @ known[:, 0, w, 0]) - 8 * u @ a.r.by(a.c, net.s1 % Q)[i:i + 2]) % Q == 0


def spare(net):
    world(net)
    seen = []
    for _ in range(3):
        b = Batch(net)
        a = shown(b)
        top = lambda bits: b.w.flat(number(unlane(bits))[:, None])[0]
        seen += list(top(a.w1)[16:] == top(OUT[b.true(lambda x: x.top2[:, :, 0], "e")])[16:]) + list(top(b.p[0].gbits[:, :, 0])[8:] == top(OUT[b.true(lambda x: x.top[:, :, 0], "e")])[8:])
    return all(seen)


def same_bytes(net):
    """Pads of both lock keys from one stream: a search over one coordinate of K fits four told points."""
    k = Keygen(net, 7, 2, stop="taken")
    K, got = np.arange(Q), []
    for a in (2, 3, 4, 5):
        wq, we, (y, y2, *_) = lag((1, 2, 0), a + 1), lage((1, 2, 0), a + 1), k.out["start"][0][6][a]
        pad = (int(y[0]) - sum(wq[j] * int(k.p[j].pt["K", 6][0]) for j in (0, 1)) - wq[2] * K) % Q
        got.append(np.stack([MUL[E.inv(we[2])][y2[i] ^ MUL[we[0], k.p[0].pt["K2", 6][i]] ^ MUL[we[1], k.p[1].pt["K2", 6][i]] ^ (pad >> 8 * i & 31).astype(np.uint8)] for i in range(3)]))
        keep = (got[0] == got[-1]).all(0)
        K, got = K[keep], [g[:, keep] for g in got]
    return len(K) == 1 and K[0] == k.p[6].given["K"][0] and bool((got[0][:, 0] == k.p[6].given["K2"][:3]).all())


def key_clear(net):
    k = Keygen(net, 5, 2, stop="taken")
    return bool((value([k.p[0].pt["K2", 4], k.p[1].pt["K2", 4], k.out["start"][0][4][2][1]], S3, "e") == k.p[4].given["K2"]).all())


def form_test(net, how):
    """True if a key is stored on points of the second key that do not fit, or if the opened combination is a sum on the keys."""
    def change(b, name, inp):
        if name == "taken" and how != "blind":
            inp[3]["part"][4][1] = inp[3]["part"][4][1] ^ 1
        if name == "end" and how == "zeros":
            [x.update(lists=[[0 * z for z in y] for y in x["lists"]]) for x in inp]
        if name == "end" and how == "each":      # each helper hears lists that fit through its own point
            [x.update(lists=[x["lists"][j]] * 5) for j, x in enumerate(inp)]
        if name == "taken" and how == "coin":      # the coin will be zeros, so a change of the blind cancels the change of the key
            c = H("form coin", H("common", b.p[0].rid, [[np.zeros(1, np.int64)]] * 5), [np.zeros(1, np.int64)])
            n = len(inp[3]["part"][4][1])
            inp[3]["part"][4][2] = inp[3]["part"][4][2] ^ xsum(kmul(els(5 * n, c)[4 * n:].reshape(-1, D2), np.ones((n // D2, D2), np.uint8)))
        if name == "coin" and how == "coin":
            [x.update(lists=[[0 * y[0]] for y in x["lists"]]) for x in inp]
    k = Keygen(net, 5, 2, change=change, bad=() if how != "blind" else None)
    if how != "blind":
        return k.ok
    K = np.concatenate([x.given["K2"] for x in k.p]).reshape(-1, D2)
    return bool((value([x[0] for x in k.out["combine"][0][:3]], S3, "e") == xsum(kmul(els(K.size, k.p[0].c).reshape(K.shape), K))).all())


FOUND = {}
def shake(n, text): return hashlib.shake_256(text.encode()).digest(n)
def first(n, text): return hashlib.shake_256(shake(32, text)).digest(n)      # raw, on the text that flow hashes


def pick(inp, dg, outer, good):
    """Helper 0 tries its points of a coin in turn, and lists the first for which the coin is good. The texts are those that H hashes, written out for speed. Equal searches run once."""
    L, l = [list(y) for y in inp[0]["lists"]], lag((1, 2, 3))
    head, tail = repr(plain(("H", "common", dg, [["@"]] + L[1:]))).split("'@'")
    rest, one = l[1] * int(L[1][0][0]) + l[2] * int(L[2][0][0]), lambda v: "((1,), %r)" % hashlib.sha256(v.to_bytes(8, "little")).digest()
    if (head, tail) not in FOUND:
        FOUND[head, tail] = next((v for v in range(Q) if good(shake(32, outer % (shake(32, head + one(v) + tail), one((l[0] * v + rest) % Q))))), 0)
    [x.update(lists=[[np.array([FOUND[head, tail]])]] + L[1:]) for x in inp]


def picked_form_coin(net):
    """Holder 0 tells helper 6 a point of its second key that is off in one element. It then lists the point of the coin for which this element has the weight 0."""
    def change(b, name, inp):
        if name == "taken":
            inp[6]["part"][0][1] = inp[6]["part"][0][1] ^ (np.arange(len(inp[6]["part"][0][1])) == 0).astype(np.uint8)
        if name == "coin":
            pick(inp, b.p[0].dg, "['H', 'form coin', %r, [%s]]", lambda c: not any(v & 31 for v in first(D2, "[%r]" % c)))
    k = Keygen(net, 7, 2, change=change)
    return k.ok and not fits([x.helper["K2"][0] for x in k.p[2:]], (2, 3, 4, 5, 6), 2, "e")


def split_form(net):
    """Each honest helper is given a coin of its own, through its true point. True if all three then open."""
    def change(b, name, inp):
        for j in (2, 3, 4) if name == "coin" else ():
            l = [y[0] for y in inp[j]["lists"]]
            inp[j]["lists"] = [[extend((j, 5, 6), [l[j], l[j] + 1, l[j] + j], i + 1)] for i in range(5)]
    k = Keygen(net, 5, 2, change=change, stop="combine")
    return all(x is not None for x in k.out["combine"][0]) and len({x.c for x in k.p[2:]}) == 3


def committee(net, how):
    if how == "T":      # two signers suffice, beside two corrupt helpers
        return Keygen(net, 5, 2, T=2).ok
    if how == "row":      # no column for (6, 2), so the parties fall back on the row for one corrupt helper
        net.rowof = (5, 1)
        return Keygen(net, 6, 2).ok
    if how == "design":
        return Keygen(net, 5, 2, design="bits modulo q").ok
    if how == "split":
        return Keygen(net, 5, 2, given={4: dict(form="reuse")}).ok
    k = Keygen(net, 5, 2, "reuse")
    return User(net, dict(net.com, form="plain")).accept(reports={j: {y: net.nodes[j].rec[y] for y in net.com} for j in S3}) is not None


def crossed(net):
    """The host of party 2 loads the helper's string of the true key beside the holder's string of a key whose other parties are all corrupt.
    The signer then sends its points of true batches under pads and beside shares that these parties know. 24 answers give the lock key of holder 3."""
    world(net, bad=(0, 1, 3, 4))
    u = net.nodes
    world(net)
    try:
        y = net.nodes[2] = Node(net, net.nodes[2].stored[0], u[2].stored[1], False)
    except Refused as e:
        net.refused.append(("node", "load", e.args[0]))
        return False
    r, S, rows, rhs = net.ring, (1, 2, 3), [], []
    L, unfit = inv(lag(at(S))[1]), lambda f: extend((0, 1, 3), [f(u[j].rec) for j in (0, 1, 3)], 3)
    pads = lambda d, use, n: words(n, u[3].rec["keys"][2], "sign pad", d, use) % Q - words(n, u[1].rec["keys"][2], "sign pad", d, use) % Q
    share, psi, psi2 = unfit(lambda k: k["share"]), np.full(r.ny, Q // 2), np.full(r.nw, 8 * G)      # a view that passes Test
    for _ in range(4):
        b = Batch(net, 6)
        b.hand(S, range(6), takers=())
        y.take(lab=b.lab, mac=xor_all(u[a].mac(a, 2, "label", b.lab) for a in (0, 1, 3, 4)))
        y.approved.add((MSG, S))
        for g in range(6):
            w1 = 0 * y.round1(lab=b.lab, group=g, msg=MSG)
            c, d = r.ball(r.hash(u[0].rec["rho"], u[0].rec["t"], MSG, coefficients(b.w, w1))), H("reply", H("attempt", b.lab, g, MSG), w1)
            m, z = y.round2(lab=b.lab, group=g, w1=w1), y.round3(lab=b.lab, group=g, psi=psi, psi2=psi2)
            xi = ((m["psi"] - pads(d, "psi", r.ny)) % Q * L - 8 * r.by(c, share)) % Q
            xw = ((m["psi2"] - pads(d, "psi2", r.nw)) % Q * L - 16 * r.by(c, r.times(u[0].rec["rho"], share))) % Q
            tag = ((z["one"][3] - int(pads(H("reply", d, psi, psi2), "lock", 3)[2])) * L - int((r.fwd(c)[0] * unfit(lambda k: k["sigma"][3]) % Q).sum())) % Q
            whole = lambda f, mine: value([f(b.p[0]), f(b.p[1]), mine], S3, "q")
            rows.append(r.slots(whole(lambda x: x.xi[g], xi), whole(lambda x: x.xw[g], xw)).ravel()), rhs.append(whole(lambda x: x.t1[g][3], tag))
    K = independent(rows, rhs, 24)
    return K is not None and bool((K == net.nodes[3].rec["Kown"].ravel()).all())


def independent(rows, rhs, n):
    """Solves for n unknowns modulo q from rows that may depend on each other."""
    basis = {}
    for v, y in zip(rows, rhs):
        v = [int(x) for x in v] + [int(y)]
        for p, b in basis.items():
            v = [(x - v[p] * z) % Q for x, z in zip(v, b)]
        p = next((j for j in range(n) if v[j]), None)
        if p is not None:
            v = [x * inv(v[p]) % Q for x in v]
            basis = {o: [(x - b[p] * z) % Q for x, z in zip(b, v)] for o, b in basis.items()} | {p: v}
    return np.array([basis[j][-1] for j in range(n)]) if len(basis) == n else None


def misfit_key(net):
    """Holder 0 tells helper 6 a point of K that does not fit. Its own lock then reads the point of the nonce at this helper."""
    r, rows, rhs, l6 = net.ring, [], [], lag((1, 2, 0), 7)
    D = gen("delta").integers(1, Q, r.ny + r.nw)
    if not Keygen(net, 7, 2, change=lambda b, name, inp: name == "taken" and inp[6]["part"][0].__setitem__(0, (inp[6]["part"][0][0] + D) % Q)).ok:
        return False
    for _ in range(2):
        b = Batch(net, 6)
        for a in b.hand(S3, range(6)):
            if a.one(MSG) and a.two() and a.three() is not None:
                g, V = a.name["group"], r.slots(a.psi, (a.psi2 + 16 * r.by(a.c, a.t)) % Q)
                known = (sum(l6[j] * r.slots(b.p[j].xi[g], b.p[j].xw[g]) for j in (0, 1)) + l6[2] * V) % Q
                unit = (D.reshape(3, 8) * np.concatenate([np.full((1, 8), 8), 16 * r.A(a.rho)[:, 0] % Q]) % Q).sum(0) % Q
                rows.append(-l6[2] * (unit * r.fwd(a.c)[0] % Q) % Q), rhs.append(((sum(m["one"][0] for m in a.o) - a.g1[0]) * inv(b.p[6].Lq) - int((D.reshape(3, 8) * known % Q).sum())) % Q)
    x = independent(rows, rhs, 8)
    return x is not None and wins(net, r.back(x[None]))
