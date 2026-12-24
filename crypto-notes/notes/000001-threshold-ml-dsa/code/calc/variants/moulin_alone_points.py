"""Frazil with few signers, on parties that take messages and make the tests of Tables A to C (proofs/frazil-alone.md).

Run:  python3 moulin_alone_points.py   (under nine minutes)

Part 1 signs for a stock verifier in four rounds and in three. Part 2 plays moves of the coordinator and f cheaters, among three to six holders.
Each must fail under all rules and work with the rules of its row dropped. Last come rules without which no play was found.
"""
from _moulin_alone_parties import *

bad, S0, GAP = [], (1, 2, 3), PP // 3


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def world(net, four, M=5, f=2, T=3, corrupt=(1, 2), cap=10 ** 6):
    W = World(net, M, f, T, four, set(corrupt), cap)
    return W, Desk(W)


class Stock:
    """Items for one signer set under one blind, made as they are needed."""

    def __init__(s, c, S=S0, size=(4, 4, 4), **how): s.c, s.S, s.size, s.how, s.blind, s.left, s.n = c, S, size, how, how.pop("blind", None), [[], [], []], 0

    def fill(s, size=None):
        got = s.c.batch(s.S, size or s.size, s.blind, **s.how)
        if got:
            s.blind = got[0]
            [x.extend(y) for x, y in zip(s.left, got[1:])]
        return got

    def get(s, kind): return s.left[kind].pop(0) if s.left[kind] or s.fill() else None
    def pos(s, n=1): return [(s.get(0), s.get(1)) for _ in range(n)]

    def start(s, pos=None, coin=None, **more):
        s.n += 1
        pos, coin = pos or s.pos(), coin or s.get(2)
        return s.c.start(more.pop("msg", b"m%d" % s.n), coin, pos, **more) if coin and all(all(p) for p in pos) else None

    def run(s, lies=(), **more):
        """One list up to the body of its first position, with a lie for each step. Gives the run, or None."""
        R = s.start(**more)
        for n, lie in enumerate(list(lies) + [None] * (3 - len(lies))):
            if R and n < 2 + R["four"] and not s.c.step(R, int(n == 0), lie and (lambda reply: lie(R, reply))):
                return None
        return R


class Mixed(Stock):
    """The blind comes from one panel. Attempts with coins, and kits, come from the two others in turn."""

    def __init__(s, c, S, panels):
        super().__init__(c, S)
        s.panels, s.turn = panels, 0

    def fill(s):
        s.blind, s.turn = s.blind or s.c.batch(s.S, (0, 1, 0), O=s.panels[0])[0], 1 - s.turn
        for size, O in (((3, 0, 2), s.panels[1 + s.turn]), ((0, 6, 0), s.panels[2 - s.turn])):
            s.how["O"] = O
            got = super().fill(size)
        return got


def sign(st, width, length=8):
    """An honest signature. Gives rounds, the masked positions that went back, the step that passed, and the panels of blind, coin and items up to the pass."""
    c, rounds, back = st.c, 0, 0
    while True:
        R, at, hit = st.start(st.pos(length), msg=b"signed %d" % st.n), 0, None
        while hit is None and at < length:
            assert c.step(R, min(width, length - R["at"]))
            while hit is None and at in R["bodies"]:
                hit, at = at if c.open(R, at) else None, at + 1
        rounds += R["rounds"]
        if hit is None:
            assert all(c.W.p[j].close(coin=R["coin"]) for j in st.S)
            continue
        assert c.show(R, hit)
        st.left[0][:0], st.left[1][:0] = [a for a, _ in R["pos"][hit + 1:]], [k for _, k in R["pos"][R["at"]:]]
        sig, back = c.finish(R, hit), back + R["at"] - hit - 1
        assert R["sig"] is not False      # only a failed format asks for a new list
        if sig:
            KEYS[0].verifier.verify(sig, R["msg"])
            return rounds, back, hit // width, len({c.rec[x]["O"] for x in [st.blind, R["coin"]] + [x for p in R["pos"][:hit + 1] for x in p]})


def once(net, four):
    W, c = world(net, four, corrupt=())
    return sign(Stock(c), 1)


def honest():
    for name, four in (("four rounds", 1), ("three rounds", 0)):
        tot = []
        for M, f, S, panels, width in ((5, 2, S0, [(1, 2, 3, 4, 5)], 3), (3, 1, (1, 3), [(1, 2, 3)], 1), (5, 2, (1, 2, 4, 5), [(1, 2, 3, 4, 5)], 1), (6, 2, (2, 3, 5), [(1, 2, 3, 4, 5), (2, 3, 4, 5, 6), (1, 2, 3, 5, 6)], 1)):
            W, c = world(Net(M + four), four, M, f, len(S), ())
            stock = lambda n: Mixed(c, S, panels[n:] + panels[:n]) if len(panels) > 1 else Stock(c, S, (3, 6, 2), O=panels[0])
            st = stock(0)
            for n in range(8):
                if n == 5:      # a restart drops blind and stock
                    W.p[S[0]].restart()
                    assert st.start() is None and st.fill() is None
                    st = stock(1)
                tot.append(sign(st, width))
        check("%s: %d of %d verify, at 3 of 5, 2 of 3, 4 of 5 and 3 of 6; %d beyond the first step, %d masked positions went back, %d of 8 at 3 of 6 read three panels"
              % (name, len(tot), 32, sum(t[2] > 0 for t in tot), sum(t[1] for t in tot), sum(t[3] == 3 for t in tot)), len(tot) == 32)


# What a play has reached. These tests read the truth. So do handed(), the tests of success in gamma, two_masks, few_preparers, same_pads and stray, and the move of other_signers, which is handed its value.
def values(c, x): return (lambda lab: (lab, Seeds(c.W.setups[c.W.ran[lab[0]]][0], None)))(c.rec[x]["lab"])


def number(c, R, i):
    """The true T(c) + r of a position, under the key of the list and the challenge that its signers hold."""
    W, n, (ch, w), ((a, at), (k, kt)) = c.W, 2 ** c.W.C.n, c.pick(R, i)[3:], (values(c, x) for x in R["pos"][i])
    K = W.keys[R["kid"]][0]
    e = (K.u(W.truth[a]) - at.src((a, "r"), 256, n)) % n
    u = at.src((a, "r"), 256, n, to=PP, mod=PP, coin=False) + scaled(e, n, PP, n // 2 + 0 * e)
    r = int(kt.src((k, "mask"), 1, PP, mod=PP)[0]) + (PP * W.made[k[0]][1][k[1:]]["eo"] + 2 ** (RING - 1) >> RING)
    return int(ch.astype(object) @ u + w.astype(object) @ (W.C.g * K.gam % PP).astype(object) + r) % PP


def refused(c, R, i=0): return not c.W.truth[c.rec[R["pos"][i][1]]["lab"]][c.W.C.first(number(c, R, i))]
def picked(c, R): return near(c, R) and (lambda lab, at: R["kappa"] != [at.ksrc((lab, t)) for t in (0, 1)])(*values(c, R["coin"]))
def near(c, R, i=0): return R["z"].get(i) is not None and abs(R["z"][i] - c.W.C.d1 * c.W.truth[c.rec[R["pos"][i][0]]["lab"]][:1280]).max() < 12 * c.W.C.d1
def is_key(s1): return bool((centre(s1 % Q, Q) == KEYS[0].s[:1280]).all())
def both(play, *a, **k): return [lambda net, four=four: play(net, four, *a, **k) for four in (1, 0)]
def one(play, four, *a, **k): return [lambda net: play(net, four, *a, **k)]


def twice(c, R, i, R2, i2):
    """Two responses on one nonce."""
    (z, ch), (z2, ch2) = R["core"][i], R2["core"][i2]
    return is_key(divide((z - z2) % Q, ch - ch2))


def passes(st, R, i=0): return bool(R) and i in R["bodies"] and bool(st.c.open(R, i))


def handed(c, R): return int(c.pick(R, 0)[4].astype(object) @ (c.W.C.g * (KEYS[1].gam - KEYS[0].gam) % PP).astype(object))      # <cc*, g0 Gamma>, second key less first


def moved(R, reply): reply["D"][0] = (reply["D"][0] - GAP) % PP


def false_number(st, lam=None, gap=lambda R: 0, tries=10, **more):
    """Reports numbers moved by part of the circle, and mends the reply for e with a blind. Gives True if a refused response opens."""
    def move(R, reply):
        moved(R, reply)
        R["four"] or mend(R, reply)

    def mend(R, reply):
        if lam is not None:
            reply["e"][0] = ints((np.array(reply["e"][0], object) - lam * (GAP + gap(R))) % PP)
    four = st.c.W.keys[st.c.W.kid][2]["four"]
    runs = (st.run([None, move, mend if four else None], **more) for _ in range(tries))
    return any(R and refused(st.c, R) and passes(st, R) and near(st.c, R) for R in runs)


def picked_coin(st, lam=None, after=None, tries=8, before=None, **more):
    """Reports a coin of its own choice, and mends the reply for e'' with the blind of coins."""
    for t in range(tries):
        def pick(R, reply):
            before and before()
            R["gap"], reply["kappa"] = [reply["kappa"][0] ^ t + 1, reply["kappa"][1] ^ 7], [t + 1, 7]
            R["four"] or mend(R, reply)

        def mend(R, reply):
            if lam:
                reply["e2"] ^= kmul(lam[0], R["gap"][0]) ^ kmul(lam[1], R["gap"][1])
        R = st.run([pick, None, mend], **more)
        if R and after:
            after(R)
        if passes(st, R) and picked(st.c, R):
            return True


def known(W, fn, i, m):
    """The part of the point of a wire at i that the points of the cheaters give, and the factor of its value."""
    among = W.bad + (0,)
    if m:
        return sum(lagrange(j, among, m, i) * fn(W.p[j]) for j in W.bad) % m, lagrange(0, among, m, i)
    return reduce(int.__xor__, (kmul(klag(j, among, i), fn(W.p[j])) for j in W.bad)), klag(0, among, i)


def gamma(W, v, i):
    """From a multiple of the point of g0 Gamma at i, all of Gamma."""
    base, phi = known(W, lambda p: p.keys[W.kid]["gam"], i, PP)
    v, unit = [int(x) for x in v[:, 0]], phi * W.C.g % PP
    if not v[1]:
        return False
    r = v[2] * pow(v[1], -1, PP) % PP
    s = (r * base[1] - base[2]) * pow(unit, -1, PP) % PP
    for g in range(-44000, 44001):
        if (r * g + s + 44000) % PP <= 88000:
            x = (base[1] + unit * g) * pow(v[1], -1, PP) % PP
            return all((y * x - b - unit * int(t)) % PP == 0 for y, b, t in zip(v, base, KEYS[0].gam))


def bare(c, x, i, ends, **more):
    """The deposit of i for a blind, less its hand pads with cheaters and with numbers that are no holders."""
    W, m = c.W, c.W.p[i].deposit(item=x, **more)
    if m is None:
        return None
    v = m["g",]
    for o in set(ends) - {i}:
        k = W.p[o].layer(W.kid, W.su, i) if o in W.bad else flow(32, "layer", ZERO, W.kid, W.su)
        tag = ("hand", W.kid, x[0], x[1], x[2], ("g",), i, o)
        v = (v - res(k, tag, v.size, PP).astype(object).reshape(v.shape)) % PP
    return v


def unveil(st, panels, tries=200, **more):
    """Honest terms of products carry the weights of these panels, so their sums are a false form on the points. Cheaters send pads only.
    The coordinator solves for coin, number and replies on which all keys show. The accept seeds show if the false form on the points of the verdict bit gives 1, which has chance 1/16 in GF(16)."""
    c, W = st.c, st.c.W
    four, mulK = W.keys[W.kid][2]["four"], lambda *a: reduce(kmul, a)
    xs = lambda terms: reduce(int.__xor__, terms, 0)
    for p in W.bad:
        W.p[p].mute = True
    for _ in range(tries):
        R = st.start(**more)
        if not R:
            return False
        S, (a, k), coin = R["S"], R["pos"][0], R["coin"]
        good, item = [j for j in S if j not in W.bad], lambda p, x: p.items[x]
        LP, LK = {j: lagrange(j, S, PP) for j in good}, {j: klag(j, S) for j in good}
        wP, wK = {j: lagrange(j, O, PP) for j, O in panels.items()}, {j: klag(j, O) for j, O in panels.items()}
        K = lambda fn: {i: known(W, fn, i, 0) for i in panels}
        P = lambda fn: {i: known(W, fn, i, PP) for i in panels}
        linK = lambda x: xs(kmul(LK[j], x[j][0]) for j in good)
        linP = lambda x: sum(LP[j] * x[j][0] for j in good)
        fullK = lambda x, v: {i: b ^ kmul(f, v) for i, (b, f) in x.items()}
        fullP = lambda x, v: {i: (b + f * v) % PP for i, (b, f) in x.items()}
        seenK = lambda pts, x: xs(mulK(wK[i], x[i][1], pts[i]) for i in panels)      # the factor of the hidden value of x in a sum of products
        restK = lambda pts, x: xs(mulK(wK[i], x[i][0], pts[i]) for i in panels)
        bl = lambda p: p.blind(item(p, k))
        kap, lc, ac = [K(lambda p: p.kk(item(p, coin), t)) for t in (0, 1)], [K(lambda p: p.kk(bl(p), t)) for t in (0, 1)], K(lambda p: p.ac(item(p, coin)))
        pts = [fullK(kap[t], R["kappa"][t] ^ linK(kap[t])) for t in (0, 1)]
        star = R["next"]["kappa"] = [seenK(pts[t], lc[t]) for t in (0, 1)]
        wire = {i: (ac[i][0] ^ (0 if four else kmul(star[0], lc[0][i][0]) ^ kmul(star[1], lc[1][i][0])), ac[i][1]) for i in panels}

        def coin_reply(reply):
            hid = reply["e2"] ^ xs(restK(pts[t], lc[t]) ^ kmul(star[t], linK(lc[t])) * four for t in (0, 1)) ^ linK(ac)
            R["wc"] = fullK(wire, hid)
            reply["e2"] = seenK(R["wc"], ac)
        if not c.step(R, 1, None if four else coin_reply):
            return False
        num, lam, scr = P(lambda p: p.number(W.p[min(set(S) & set(W.bad))].lists[coin], 0)), P(lambda p: p.pp(bl(p), "a")), P(lambda p: p.a(item(p, k)))
        D = fullP(num, (R["next"]["D"][0] - linP(num)) % PP)
        told = R["next"]["D"][0] = int(sum(wP[i] * lam[i][1] * D[i] for i in panels) % PP)
        bit = K(lambda p: item(p, k)["bits"][W.C.first(told)])
        guess = [fullK(bit, b) for b in (0, 1) if seenK(fullK(bit, b), bit) == 1]
        if not guess or not refused(c, R):      # only a refused response counts
            [W.p[j].spend(item=a) for j in good]
            continue

        def number_reply(reply):
            hid = sum(wP[i] * D[i] * lam[i][0] for i in panels) - four * told * linP(lam) - linP(scr) - np.array(reply["e"][0], object)
            R["wp"] = fullP({i: (scr[i][0] - (1 - four) * told * lam[i][0], scr[i][1]) for i in panels}, hid)
            reply["e"][0] = ints(-sum(wP[i] * scr[i][1] * R["wp"][i] for i in panels) % PP)

        def answer_reply(reply):
            number_reply(reply), coin_reply(reply)
            lk, ak = K(lambda p: p.kk(bl(p), 2)), K(lambda p: p.ak(item(p, k)))
            R["wk"] = fullK({i: (ak[i][0] ^ lk[i][0], ak[i][1]) for i in panels}, reply["ek"][0] ^ restK(guess[0], lk) ^ linK(ak))
            reply["ek"][0] = R["ek"] = seenK(R["wk"], ak)
        if not (c.step(R, 0) and c.step(R, 0, answer_reply) if four else c.step(R, 0, number_reply)):
            return False
        R["opened"][0], keys = {}, {}
        for l in good:
            bc, bp = K(lambda p: p.betac(item(p, coin), l)), P(lambda p: p.beta(item(p, k), l))
            xi = R["xi"][l] ^ linK(K(lambda p: p.kk(item(p, coin), ("x", l), l))) ^ kmul(R["e2"], linK(bc)) ^ restK(R["wc"], bc)
            e = -sum(wP[i] * scr[i][1] * R["wp"][i] for i in panels) % PP
            xp = R["xp"][l] - linP(P(lambda p: p.pp(item(p, k), ("x", l), l))) - emul(linP(bp) % PP, e) - sum(wP[i] * emul(bp[i][0], R["wp"][i]) for i in panels)
            R["ch"][l] = H(H("chain", R["d1"], l, xi), ints(xp % PP))
            R["opened"][0][l] = c.unwrap(R, 0, l)
        plain = {j: W.p[j].lists[coin]["plain"][0] for j in S if j in W.bad}
        tot = c.sums(R, 0, [t for t, _ in R["opened"][0].values()] + [t for t, _ in plain.values()])[1]
        for l in good:
            if four:
                bk = K(lambda p: p.betak(item(p, k), l, 1))
                keys[l] = tot[l] ^ linK(K(lambda p: p.kk(item(p, k), ("s", l, 1), l))) ^ kmul(R["ek"], linK(bk)) ^ restK(R["wk"], bk)
            else:
                keys[l] = tot[l] ^ linK(K(lambda p: p.kk(item(p, k), ("s", l, 0), l))) ^ restK(guess[0], K(lambda p: p.kk(item(p, k), ("s", l, 1), l)))
        R["z"][0] = c.response(R, 0, {j: plain[j][1] if j in plain else c.unlock(R, 0, j, keys[j]) for j in S})
        if near(c, R):
            return True
        [W.p[j].spend(item=a) for j in good]


def panel(net, four, how):
    """The request names an unfit panel, or the honest parties are told two panels."""
    W, c = world(net, four, 5 if how in ("short", "stranger", "twice") else 6)
    O, S, tell, more = dict(short=(1, 2, 3), stranger=(1, 2, 3, 9, 10), twice=(1, 2, 3, 4, 4)).get(how, (1, 2, 3, 4, 5)), S0, None, {}
    panels = {j: O for j in O if j in W.all and j not in W.bad}
    [W.ghost(j, 1) for j in O if j not in W.all]
    if how == "outside":
        S, panels = (1, 2, 6), {j: O for j in (3, 4, 5, 6)}
    if how == "split":
        O, panels, tell = (1, 2, 3, 4, 6), {3: (1, 2, 3, 4, 6), 4: O, 6: (1, 2, 3, 4, 6)}, lambda j, req: dict(req, O=(1, 2, 3, 4, 5)) if j == 4 else req
    if how == "list":      # List brings another panel, with a corrupt helper
        W, c = world(net, four, 6, corrupt=(1, 6))
        panels, more, c.helpers = {2: (1, 2, 3, 4, 6), 3: (1, 2, 3, 4, 6), 4: O}, dict(O=(1, 2, 3, 4, 6)), (4, 6)
    return unveil(Stock(c, S, (8, 8, 8), O=O, tell=tell), panels, 120, **more)


def other_set(net, four):
    """Among three, beside one cheater. The helper is never asked to deposit, and is listed as a signer."""
    W, c = world(net, four, 3, 1, 2, (1,))
    c.all_take, c.helpers = True, ()
    tell = lambda j, req: dict(req, S=(1, 2, 3)) if j == 1 else req
    return unveil(Stock(c, (1, 2), (8, 8, 8), tell=tell), {3: (1, 2, 3)}, 200, S=(1, 3))


def deposits(net, four, how):
    """A deposit for the blind that no honest signer covers."""
    W, c = world(net, four, 5 + (how in ("panel", "outside")), T=2 + (how != "profile"))
    S = dict(profile=(1, 2), short=(1, 2), twice=(1, 2, 2), stranger=(1, 2, 9), outside=(1, 2, 6)).get(how, S0)
    got = c.batch(S, (0, 1, 1))
    if not got:
        return False
    i = 3 if how == "signer" else 4
    v = bare(c, got[0], i, S) if how != "told" else bare(c, got[0], i, (1, 2), S=(1, 2))
    if how == "panel":
        v = (v - bare(c, got[0], i, S, O=(1, 2, 3, 4, 6))) % PP
    return v is not None and gamma(W, v, i)


def other_deal(net, four, how):
    """An honest dealer is told f = 1 and T = 2, or a list with one more name, and the five holders are not. The vectors have the same lengths."""
    W, c = world(net, four)
    kid, has = W.key(KEYS[0], W.su, 3, four, dict(f=1, T=2) if how == "low" else dict(M=W.all + (9,))), W.bad + (9,) * (how != "low")
    return kid in W.p[3].keys and is_key(sum(lagrange(j, has, Q, 6) * W.sent[0][j] % Q for j in has))


def two_masks(net, four):
    """Among three, beside one cheater. Parties 2 and 3 are each told that they sign, and both mask one attempt with one kit, on two challenges.
    Differences of the numbers give <cc*, Gamma> on differences of cc*, whose first entry is zero."""
    W, c = world(net, four, 3, 1, 2, (1,))
    c.all_take, c.helpers, rows, m, n = True, (), [], 33 * Q, 2 ** W.C.n
    st = Stock(c, (1, 2), (48, 48, 6), tell=lambda j, req: dict(req, S={1: (1, 2, 3), 3: (1, 3)}.get(j, (1, 2))))
    err = lambda x: n * scaled(x, n, PP, n // 2 + 0 * x).astype(object) - PP * x.astype(object)
    for _ in range(10):
        pos = st.pos(16)
        R = [st.start(pos, S=S) for S in ((1, 2), (1, 3))]
        if not all(r and c.step(r, 16) for r in R):
            return False
        for i, (a, k) in enumerate(pos):
            (c1, w1), (c2, w2), it = c.pick(R[0], i)[3:], c.pick(R[1], i)[3:], W.p[1].items[a]
            e = err(it["eu"]) + sum(err(res(s, (it["lab"], "r"), 256, n)) for s in W.p[1].setups[W.su][0].values())
            y = int(n * (R[0]["next"]["D"][i] - R[1]["next"]["D"][i]) - (c1 - c2).astype(object) @ e) % PP
            near_y = round(y / (32 * W.C.g))
            fit = [x for s in (near_y - 1, near_y, near_y + 1) for x in [(s * pow(n // 32, -1, m) + m // 2) % m - m // 2] if abs(x) < 2 ** 22]
            rows += [((w1 - w2)[1:], fit[0])] if len(fit) == 1 else []
    g = centre(solve(np.array([w for w, _ in rows[:127]]) % Q, np.array([x for _, x in rows[:127]]) % Q).ravel(), Q)
    return bool((g == KEYS[0].gam[1:]).all())


def few_preparers(net, four):
    """Among five, beside one cheater. Two batches of three attempts run on two triples under a cap of four, and each party counts only its own."""
    W, c = world(net, four, 5, 1, 2, (1,), cap=4)
    sent = set()
    for j in (2, 3, 4, 5):
        W.p[j].commit = lambda attempt, f=W.p[j].commit: (lambda m: (m is None or sent.add(attempt), m)[1])(f(attempt=attempt))
    [c.batch(O[:2], (3, 1, 1), O=O, who=O) for O in ((1, 2, 3), (1, 4, 5))]
    return len(sent) > 4


def past_cap(net, four):
    """Two batches of three attempts under a cap of four, with a restart between them."""
    W, c = world(net, four, cap=4)
    c.batch(S0, (3, 1, 1))
    [W.p[j].restart() for j in (3, 4, 5)]
    return bool(c.batch(S0, (3, 1, 1)))


def known_setup(net, four, how):
    """A batch on seeds that the adversary knows: a second set-up that it was given, one that ran at f = 1, or one whose dealer was told a stranger at number 5.
    The holders have stored the set-up, and in the last two cases the caller of the dealer names it for the key. The stranger joins batches as number 5."""
    W, c = world(net, four)
    su = W.setup(*dict(second=(), low=(1,), stranger=(2, (1, 2, 3, 4, 9)))[how])
    seeds, five = W.setups[su][0], how == "stranger" and W.p[5].setups.pop(su)
    if how != "second":
        W.kid = W.key(KEYS[0], su, 3, four)
    if five:
        p, key = Member(W, 5, True), W.p[1].keys[W.kid]
        W.p[5], p.setups[su], p.keys[W.kid] = p, five, dict(key, lanes=[0 * x for x in key["lanes"]], gam=0 * key["gam"])
    if how != "second":
        seeds = {U: k for p in W.p.values() if p.corrupt for U, k in p.setups[su][0].items()}
    R, val = Stock(c, su=su).run(), Seeds(seeds, None)
    if not R:
        return False
    (a, k), lab = R["pos"][0], lambda x: c.rec[x]["lab"]
    R["ch"][3] = H(H("chain", R["d1"], 3, val.ksrc((lab(R["coin"]), ("x", 3)), 3)), ints(val.src((lab(k), ("x", 3)), 6, PP, owner=3)))
    R["opened"][0], lane = {3: c.unwrap(R, 0, 3)}, W.keys[W.kid][2]["lanes"][0]
    z = c.unlock(R, 0, 3, val.ksrc((lab(k), ("s", 3, 1)), 3) ^ (0 if four else val.ksrc((lab(k), ("s", 3, 0)), 3)))
    pts = {3: divide((z - Seeds(seeds, 3).src((lab(a), "mu"), 1280, Q, one=lane)) % Q, c.pick(R, 0)[3]), **{j: W.p[j].keys[W.kid]["lanes"][0] for j in W.bad}}
    return is_key(sum(lagrange(j, S0, Q, lane) * v % Q for j, v in pts.items()))


def first_pass(st, n=1, at=0, width=1):
    """A list of n positions that passes at this position, with no showing yet."""
    for _ in range(30):
        R = st.start(st.pos(n))
        while R and at not in R["bodies"] and st.c.step(R, min(width, n - R["at"])):
            pass
        if R and at in R["bodies"] and [st.c.open(R, i) for i in range(at + 1)] == [0] * at + [1]:
            return R
        R and [st.c.W.p[j].spend(item=R["pos"][0][0]) for j in R["S"]]


def again(st, R, i, free, tries=8, **more):
    """Frees the answered attempt by this move and lists it again."""
    for _ in range(tries):
        if not free():
            return False
        R2 = st.run(pos=[(R["pos"][i][0], st.get(1))], **more)
        if passes(st, R2):
            return twice(st.c, R, i, R2, 0)
        if not R2:
            return False


def second_answer(net, four, how):
    W, c = world(net, four)
    st = Stock(c, size=(8, 30, 30))
    if how in ("replay", "rebuild"):
        st.fill()
        R, req, run = first_pass(st), c.req, c.run
        a, w = R["pos"][0][0], c.held[R["pos"][0][0]]["w"]

        def free():
            if how == "replay":
                return c.batch(S0, None, req=req)
            W.p[3].restart()
            return W.p[3].rebuild(run=run) and W.p[3].commit(attempt=a) and W.p[3].take(attempt=a, w=w)
        return again(st, R, 0, free)
    if how == "free":
        return again(st, first_pass(st), 0, lambda: True)
    if how == "take":      # a second take makes the answered attempt free
        R = first_pass(st)
        return again(st, R, 0, lambda: W.p[3].take(attempt=R["pos"][0][0], w=c.held[R["pos"][0][0]]["w"]))
    for _ in range(12):
        if how == "twice":      # one attempt at two positions; the first passes, and the showing frees the second
            a = st.get(0)
            R = st.run(pos=[(a, st.get(1)), (a, st.get(1))])
            if not R:
                return False
            done = passes(st, R) and again(st, R, 0, lambda: c.show(R, 0), 1)
        elif how == "false":    # a refusal and then a pass; a false key is shown for the refusal
            R = first_pass(st, 2, 1, 2)
            done = again(st, R, 1, lambda: c.show(R, 0, dict.fromkeys(S0, 5)), 1)
        elif how == "repeat":   # the showing comes again after the freed attempt has been answered
            R0 = first_pass(st, 2)
            c.show(R0, 0)
            R = st.run(pos=[(R0["pos"][1][0], st.get(1))])
            done = passes(st, R) and again(st, R, 0, lambda: c.show(R0, 0))
        else:                   # a body behind a pass
            R = first_pass(st, 2, 0, 2)
            done = c.open(R, 1) and again(st, R, 1, lambda: c.show(R, 0), 1)
        if done:
            return True


def two_sets(net, four):
    """Among five, beside one cheater. Two pairs of honest parties are told two signer sets and two panels."""
    W, c = world(net, four, 5, 1, 2, (1,))
    c.all_take = True
    st = Stock(c, (1, 2), (12, 30, 30), O=(1, 2, 3), tell=lambda j, req: dict(req, S=(1, 4), O=(1, 4, 5)) if j > 3 else req)
    for _ in range(10):
        c.helpers, c.deps = (3,), {k: v for k, v in c.deps.items() if len(k) == 2}
        R = st.run()
        if not R:
            return False
        if passes(st, R):
            c.helpers, c.deps = (5,), {k: v for k, v in c.deps.items() if len(k) == 2}
            if again(st, R, 0, lambda: True, 1, S=(1, 4), O=(1, 4, 5)):
                return True


def blinds(net, four, how):
    """The request names a blind that is not yet held, is a coin or a kit, comes from another key, or differs among the parties.
    A blind of another key carries the product with its own Gamma, so these plays are handed the difference."""
    W, c = world(net, four, corrupt=(1, 2) if how == "split" else (4, 5))
    if how == "early":      # its batch, under a key on known seeds, passes between Join and Verdict of this one; at Join the tests on its key and S have no record to read
        su = W.setup()
        kid = W.key(KEYS[1], su, 3, four)
        req = dict(kid=kid, su=su, preparers=W.all, counts=(0, 1, 1), S=S0, O=W.all, blind=None, salts={j: W.p[j].salt(kid=kid, su=su) for j in W.all})
        [W.p[j].join(**req) for j in W.all]
        rid, verdict = W.p[1].runs[0]["rid"], W.verdict
        b = (H("last", rid), "blind", 0)
        c.rec[b], W.verdict = dict(S=S0, O=W.all, blind=b, lab=(rid, "blind", 0), kid=kid), lambda who: verdict(who, 0) and verdict(who)
        st = Stock(c, size=(12, 12, 12), blind=b)
        return st.fill() and false_number(st, Seeds(W.setups[su][0], None).src((c.rec[b]["lab"], "a"), 6, PP), lambda R: handed(c, R))
    if how == "key":
        su = W.setup()
        b = c.batch(S0, (0, 1, 1), kid=W.key(KEYS[1], su, 3, four), su=su)[0]
        return false_number(Stock(c, blind=b), Seeds(W.setups[su][0], None).src((c.rec[b]["lab"], "a"), 6, PP), lambda R: handed(c, R))
    st = Stock(c)
    st.fill()
    if how == "kit":       # four rounds: a true Open shows the screen of the kit, which then serves as the blind
        R = st.start()
        c.step(R, 1), c.step(R, 0)
        st2 = Stock(c, blind=R["pos"][0][1])
        return st2.fill((10, 10, 10)) and false_number(st2, -np.array(R["next"]["e"][0], object) % PP)
    if how == "coin":      # a list under this blind is open when the coin is listed and shows
        for _ in range(8):
            x, lam = st.get(2), []
            st2 = Stock(c, blind=x)
            if not st2.fill((1, 1, 1)):
                return False
            if picked_coin(st2, lam, tries=1, before=lambda: lam.extend(st.start(coin=x)["kappa"])):
                return True
        return False
    if how == "split":
        other = c.batch(S0, (0, 1, 1))[0]
        st.left, st.how["tell"] = [[], [], []], lambda j, req: dict(req, blind=other) if j > 3 else req
    else:      # a list on two blinds
        st2 = Stock(c)
        st.get = lambda kind, get=st.get: get(0) if kind == 0 else st2.get(kind)
    return false_number(st) or picked_coin(st)


def other_signers(net, four):
    """Among three. A blind for (1, 2) serves (1, 3). Signer 3 was its helper, so its share of the product with Gamma has no hand pad.
    The play is handed <cc*, Gamma>, which a real one must guess."""
    W, c = world(net, four, 3, 1, 2, (1,))
    b = c.batch((1, 2), (0, 1, 1))[0]
    st, L3 = Stock(c, (1, 3), (12, 12, 12), blind=b), lagrange(3, W.all, PP)
    c.deps[b, "blind", W.kid] = {("g",): np.zeros((128, 6), object)}

    def move(R, reply):
        w = c.pick(R, 0)[4].astype(object)
        G = int(w @ (W.C.g * KEYS[0].gam % PP).astype(object))
        base, phi = known(W, lambda p: w @ p.keys[W.kid]["gam"], 3, PP)
        point = (base + phi * G) % PP
        reply["D"][0] = int(reply["D"][0] - G + L3 * phi * point) % PP
        R["off"] = w @ W.p[1].share(W.p[1].lists[R["coin"]], b, "blind")["g",] + L3 * point * known(W, lambda p: p.pp(p.items[b], "a"), 3, PP)[0]
        four or mend(R, reply)

    def mend(R, reply): reply["e"][0] = ints((np.array(reply["e"][0], object) - R["off"]) % PP)
    return any(R and refused(c, R) and passes(st, R) and near(c, R) for R in (st.run([None, move, mend if four else None]) for _ in range(24)))


def dropped(net, four, when):
    """The signers are told to drop the blind before List, or after it. Both helpers cheat."""
    W, c = world(net, four, corrupt=(4, 5))
    for _ in range(10):
        st = Stock(c, size=(1, 1, 1))
        st.fill()
        when == "before" or four or c.dep(st.left[2][0], "coin", dict(kid=W.kid, S=S0))
        for j in W.bad:
            W.p[j].items[st.blind]["zero"] = True
        drop = lambda: [W.p[j].spend(item=st.blind) for j in S0]
        when == "before" and drop()
        R = st.run([lambda R, reply: when == "before" or drop(), moved])
        if R and refused(c, R) and passes(st, R) and near(c, R):
            return True


def dropped_helpers(net):
    """Three rounds. Only the helpers are told to drop the blind, before they deposit for it and for its items. Products with the blind then read the point of the one honest signer."""
    W, c = world(net, 0)
    for _ in range(24):
        st = Stock(c, size=(1, 1, 1))
        st.fill()
        for j in (1, 2):
            W.p[j].items[st.blind]["zero"] = True
        [W.p[j].spend(item=st.blind) for j in (4, 5)]
        R = st.start()
        if not R:
            return False
        coin, k = R["coin"], R["pos"][0][1]
        for t in (0, 1):
            base, phi = known(W, lambda p: p.kk(p.items[coin], t), 3, 0)
            R["next"]["kappa"][t] ^= kmul(base, kinv(phi))
        c.step(R, 1)
        base, phi = known(W, lambda p: p.number(p.lists[coin], 0), 3, PP)
        c.step(R, 0, lambda reply: reply["D"].update({0: int(reply["D"][0] + base * pow(phi, -1, PP)) % PP}))
        kc, kp = ({l: known(W, lambda p: fn(p, l), 3, m)[0] for l in S0} for fn, m in ((lambda p, l: p.betac(p.items[coin], l), 0), (lambda p, l: p.beta(p.items[k], l), PP)))
        y = kmul(R["xi"][1] ^ W.p[1].kk(W.p[1].items[coin], ("x", 1), 1, True), kinv(kc[1]))
        z = emul((W.p[1].pp(W.p[1].items[k], ("x", 1), 1, True) - R["xp"][1]) % PP, epow(kp[1], PP ** 6 - 2))
        R["ch"] = {l: H("chain", R["d1"], l, R["xi"][l] ^ kmul(kc[l], y)) for l in S0}
        R["bodies"][0]["more"] = {l: ints((R["xp"][l] + emul(kp[l], z)) % PP) for l in S0}
        if refused(c, R) and passes(st, R) and near(c, R):
            return True


def commitments(net, four, how):
    """A second commitment after the coin has shown, or one in another form: an array of one row, whose high bits Pick encodes to no bytes."""
    W, c = world(net, four)
    st = Stock(c)
    if how == "form":
        tell = c.tell_w
        c.tell_w = lambda a: (c.held[a].update(w=c.held[a]["w"].reshape(1, 1536)), tell(a))
    for _ in range(30):
        R = st.start()
        if not R:
            return False
        a, want = R["pos"][0][0], lambda: c.pick(R, 0) and (c.pick(R, 0)[2][0] < 8 if how == "late" else c.pick(R, 0)[2] == hashlib.shake_256(R["mu"]).digest(48))
        first = c.held[a]["w"]
        while how == "late" and (c.held[a]["w"] is first or not want()):
            c.held[a]["w"] = (c.held[a]["w"] + 1024 * (np.arange(1536) == net.rng.integers(1536))) % 2 ** 14
        how == "late" and c.tell_w(a)
        if want() and all(c.step(R, int(n == 0)) for n in range(2 + four)) and passes(st, R) and near(c, R):
            return True
        if how == "late" and st.n > 8:
            return False


def approvals(net, four, how):
    """A signature with no approval, on one for another key, signer set or message, or a second one on one approval."""
    W, c = world(net, four)
    st, n, mu = Stock(c), 0, message_representative(KEYS[0].pk, b"never approved")
    other = W.key(KEYS[1], W.su, 3, four)
    for t in range(12):
        how == "key" and W.p[3].approve(other, b"m")
        how == "set" and W.p[3].approve(W.kid, b"m", (3, 4, 5))
        R = st.run(msg=b"m", approve=how == "mu" or how == "once" and t == 0, **(dict(mu=mu) if how == "mu" else {}))
        if passes(st, R):
            R["msg"] = b"never approved" if how == "mu" else b"m"
            n += bool(c.finish(R, 0))
            if n > (how == "once"):
                return True


def other_key(net, four):
    """Items of one key in a list under another. Both helpers cheat. The test reads the first key, and the response the second.
    Mask reads Gamma of the second key and the blind carries that of the first, so the play is handed the difference."""
    W, c = world(net, four, corrupt=(4, 5))
    st, other = Stock(c), W.key(KEYS[1], W.su, 3, four)

    def move(R, reply): reply["D"][0] = (reply["D"][0] - handed(c, R)) % PP
    for _ in range(250):
        R = st.run([None, move], kid=other)
        if not R:
            return False
        if passes(st, R) and refused(c, R) and near(c, R):
            return True


def false_digit(net, four):
    """A cheater moves one term of Commit, beside an honest coordinator. One hint cannot mend the high bits."""
    W, c = world(net, four)
    st, commit = Stock(c), W.p[1].commit
    W.p[1].commit = lambda attempt: (lambda m: dict(m, x2=m["x2"] + 2 ** W.C.r // 4 * (np.arange(1536) == 0)))(commit(attempt=attempt))
    return any(passes(st, R) and c.finish(R, 0) == b"refused" for R in (st.run() for _ in range(8)))


def learn(net, four, how):
    """The blind shows, and then refused responses open on a false number."""
    W, c = world(net, four)
    st, arr = Stock(c), lambda x: np.array(x, object)
    ratio = lambda e, e2, D, D2: (arr(e) - arr(e2)) * pow((D - D2) % PP, -1, PP) % PP
    off = lambda reply, i, n=1: reply["D"].update({i: (reply["D"][i] - n) % PP})
    if how == "wrap":
        return false_number(st)
    if how == "screen":
        R = st.start()
        c.step(R, 1)
        D, e = R["next"]["D"][0], R["next"]["e"].get(0)
        c.step(R, 0, lambda reply: off(reply, 0))
        return false_number(st, arr(R["next"]["e"][0]) if four else ratio(e, [0] * 6, D, 0))
    if how == "form":      # Mask as in three rounds, and Open as in four
        R = st.start()
        c.step(R, 1, four=0)
        e, D = R["next"]["e"].get(0), R["next"]["D"][0]
        return e is not None and c.step(R, 0) and false_number(st, ratio(e, R["next"]["e"][0], D, 0))
    if how == "open":      # a second Open on one kit
        R = st.start()
        c.step(R, 1), c.step(R, 0)
        e, D, R["next"] = R["next"]["e"][0], R["D"][0], dict(D={0: (R["D"][0] - 1) % PP})
        return c.step(R, 0) and false_number(st, ratio(R["next"]["e"][0], e, 1, 0))
    if how == "twice":     # one kit at two positions
        k = st.get(1)
        R = st.start([(st.get(0), k), (st.get(0), k)])
        if not (R and c.step(R, 2)):
            return False
        D, e = dict(R["next"]["D"]), R["next"]["e"]
        if four:
            c.step(R, 0, lambda reply: off(reply, 1))
            D, e = {0: 0, 1: 1}, R["next"]["e"]
        return false_number(st, ratio(e[1], e[0], D[1], D[0]))
    if how == "open list":      # one kit in two open lists
        R, i = st.start(), 0
        c.step(R, 1)
    else:                  # a showing frees a masked kit
        R, i = first_pass(st, 2, 0, 2), 1
    D, e = (R["next"]["D"][0], R["next"]["e"].get(0)) if i == 0 else (R["D"][1], R["last e"][1])
    if four and i == 0:
        c.step(R, 0)
        e = R["next"]["e"][0]
    i and c.show(R, 0)
    R2 = st.start([(st.get(0), R["pos"][i][1])])
    if not (R2 and c.step(R2, 1)):
        return False
    if four:
        c.step(R2, 0, lambda reply: off(reply, 0))
    return false_number(st, ratio(R2["next"]["e"][0], e, *((1, 0) if four else (R2["next"]["D"][0], D))))


def own_factor(net, four):
    """A cheater reads the product under its own key and takes it off the key of the honest signer."""
    W, c = world(net, four)
    st = Stock(c)
    for _ in range(10):
        R = st.run([None, moved])
        gap = R["xp"][1] - W.p[1].pp(W.p[1].items[R["pos"][0][1]], ("x", 1), 1, True)
        R["bodies"][0]["more"] = {l: ints((x - gap) % PP) for l, x in R["xp"].items()}
        if refused(c, R) and passes(st, R) and near(c, R):
            return True


def second_step(net, four, how):
    """After a refusal, a false number goes out under the keys that have shown: in a second step, or after a step back."""
    W, c = world(net, four)
    st = Stock(c)
    for _ in range(24):
        R = st.run(pos=st.pos(2))
        if passes(st, R):
            continue
        keys, i = R["bodies"][0]["more"], int(how == "next")
        for u in range(1, 2 if i else 9):
            def move(reply): reply["D"][i] = (reply["D"][i] - u * PP // (3 if i else 9)) % PP
            if not (c.step(R, 1, at=i) and c.step(R, 0, move) and (not four or c.step(R, 0))):
                break
            R["bodies"][i]["more"] = keys
            if c.open(R, i) and refused(c, R, i) and near(c, R, i):
                return True


def last_first(net, four):
    """The second of two positions is masked first and is refused. The first passes, and its showing frees the refused attempt, which a second list answers."""
    W, c = world(net, four)
    st = Stock(c)
    for _ in range(30):
        R = st.start(st.pos(2))
        run = lambda i: c.step(R, 1, at=i) and c.step(R, 0) and (not four or c.step(R, 0))
        if not run(1):
            return False
        if c.open(R, 1) or not refused(c, R, 1):
            continue
        if not run(0):
            return False
        if c.open(R, 0) and c.show(R, 0):
            R2 = st.run(pos=[(R["pos"][1][0], st.get(1))])
            if passes(st, R2) and near(c, R2):
                return True


def blind_as_kit(net, four):
    """The blind is listed as a kit, beside two corrupt helpers. It stands as its own screen, so a true reply shows it."""
    W, c = world(net, four, corrupt=(4, 5))
    st = Stock(c)
    st.fill()
    R = st.start([(st.get(0), st.blind)])
    if not (R and c.step(R, 1)):
        return False
    D = R["next"]["D"][0]
    if four and not c.step(R, 0):
        return False
    e = np.array(R["next"]["e"][0], object)
    return false_number(st, -e % PP if four else e * pow(D - 1, -1, PP) % PP)


def swapped(net, how):
    """Four rounds. A candidate for the blind of bits is added to the reply, which swaps the two seeds."""
    W, c = world(net, 1)
    st, seen = Stock(c), []
    if how == "screen":
        while len(seen) < 6 and not any(seen):
            st.run([None, None, lambda R, reply: seen.append(reply["ek"][0])])
        offers = [seen[-1] or 1]
    elif how == "cell":      # the deposits of the helper 4 for two cells differ by its point of the blind times a gap between two points of bits
        k = st.get(1)
        dep, gap = c.each(k, 4), lambda j: known(W, lambda p: p.bit(p.items[k], j) ^ p.bit(p.items[k], 0), 4, 0)
        fits = [{kmul(d, kinv(x)) for x in (b, b ^ phi) if x} for j in range(1, W.C.G) for d, (b, phi) in [(dep["lb", j] ^ dep["lb", 0], gap(j))] if d]
        base, phi = known(W, lambda p: p.kk(p.items[st.blind], 2), 4, 0)
        offers = [kmul(kmul(y, kinv(klag(4, W.all))) ^ base, kinv(phi)) for y in sorted(set.intersection(*fits))] or [1]
    else:
        R = st.run([None, None, lambda R, reply: reply["ek"].update({0: reply["ek"][0] ^ 1})])
        c.open(R, 0)
        k0, k1 = W.p[1].seeds(W.p[1].items[R["pos"][0][1]], 1)
        ratio = kmul(R["sums"][0][0][1] ^ k0, kinv(R["sums"][0][1][1] ^ k1))
        offers = [kinv(ratio) ^ 1, ratio ^ 1]
    runs = (st.run([None, None, lambda R, reply: reply["ek"].update({0: reply["ek"][0] ^ offers[t % len(offers)]})]) for t in range(12))
    return any(refused(c, R) and passes(st, R) and near(c, R) for R in runs)


def coins(net, four, how):
    """A response on a coin that the coordinator picked."""
    W, c = world(net, four)
    st = Stock(c)
    if how == "key":
        return picked_coin(st)
    if how == "screen" and four:
        runs = (st.run([lambda R, reply: reply.update(kappa=[t + 1, 7]), None, lambda R, reply: reply.update(e2=0)]) for t in range(8))
        return any(passes(st, R) and picked(c, R) for R in runs)
    if how == "screen":      # two lists show two products of the blind of coins with known coins
        (k, e), (k2, e2) = ((R["kappa"], R["next"]["e2"]) for R in (st.start(), st.start()))
        inv = kinv(kmul(k[0], k2[1]) ^ kmul(k[1], k2[0]))
        return picked_coin(st, [kmul(inv, kmul(e, k2[1]) ^ kmul(e2, k[1])), kmul(inv, kmul(e2, k[0]) ^ kmul(e, k2[0]))])
    if how == "factor":
        def after(R):
            gap = R["xi"][1] ^ W.p[1].kk(W.p[1].items[R["coin"]], ("x", 1), 1, True)
            R["ch"] = {l: H("chain", R["d1"], l, x ^ gap) for l, x in R["xi"].items()}
        return picked_coin(st, after=after)
    if how == "again":      # a second list on a coin whose keys have shown
        R0 = st.run()
        return picked_coin(st, after=lambda R: R.update(ch={l: H("chain", R["d1"], l, x) for l, x in R0["xi"].items()}), coin=R0["coin"])
    if how == "blind":      # while a list is open, a second one names the blind as its coin
        for _ in range(8):
            st, lam = Stock(c, size=(2, 2, 1)), []

            def second():
                pos = st.pos()
                got = [W.p[j].approve(W.kid, b"second") or W.p[j].start(kid=W.kid, S=S0, message=b"second", coin=st.blind, pos=pos) for j in S0]
                lam.extend([] if None in got else [reduce(int.__xor__, t) for t in zip(*got)][:2])
            if picked_coin(st, lam, tries=1, before=second):
                return True
        return False
    for _ in range(8):      # the true coin with a third entry, which only the shift reads
        R = st.start()
        kappa = next(k for n in range(10 ** 4) for k in [R["kappa"] + [n]] if c.pick(dict(R, kappa=k), 0)[2][0] < 8)
        if c.step(R, 1, lambda reply: reply.update(kappa=kappa)) and c.step(R, 0) and (not four or c.step(R, 0)) and passes(st, R) and (c.finish(R, 0) or b"\xff")[0] < 8:
            return True


def part_replies(net):
    """Four rounds. Mask 1; Open 1 with Mask 2; the reply to the Mask alone; Answer on 2; Answer on 1 late. A refused attempt is freed and answered."""
    W, c = world(net, 1)
    st = Stock(c)
    for _ in range(30):
        R = st.start(st.pos(2))
        c.step(R, 1), c.step(R, 1)
        held, R["next"] = R["next"], dict(D=R["next"]["D"])
        if not c.step(R, 0):
            return False
        R["next"] = dict(e=R["next"]["e"], ek=R["next"]["ek"], e2=held["e2"])
        if c.step(R, 0) and not c.open(R, 1) and refused(c, R, 1):
            R["next"] = dict(e=held["e"], ek=held["ek"])
            if c.step(R, 0) and c.open(R, 0) and c.show(R, 0):
                R2 = st.run(pos=[(R["pos"][1][0], st.get(1))])
                if passes(st, R2) and near(c, R2):
                    return True


def same_pads(net, four, how):
    """Deposits on two attempts differ by points times one unknown for each helper. Two places fix both unknowns, and the difference of two u shows."""
    W, c = world(net, four)
    st = Stock(c, size=(2 if how == "index" else 1, 0, 1))
    a, b = st.get(0), st.get(0)
    d = {i: (c.each(a, i)["u",][:, 0] - c.each(b, i)["u",][:, 0]) % PP for i in (4, 5)}
    own = {j: (W.p[j].uhat(W.p[j].items[a]) - W.p[j].uhat(W.p[j].items[b])) % PP for j in (1, 2)}
    at = lambda j, x: lagrange(j, (1, 2, 4), PP, x)
    rhs = (at(1, 5) * own[1] + at(2, 5) * own[2]) % PP
    m = [[-at(4, 5) * d[4][t] % PP, d[5][t]] for t in (0, 1)]
    x = (rhs[0] * m[1][1] - rhs[1] * m[0][1]) * pow(int(m[0][0] * m[1][1] - m[1][0] * m[0][1]), -1, PP) % PP
    got = (at(1, 0) * own[1] + at(2, 0) * own[2] + at(4, 0) * x * d[4]) % PP
    true = (KEYS[0].u(W.truth[c.rec[a]["lab"]]) - KEYS[0].u(W.truth[c.rec[b]["lab"]])) % 2 ** 17
    return all((int(g) * 2 ** 17 + PP // 2) // PP % 2 ** 17 == t for g, t in zip(got, true))


def shared_pads(net, how):
    """Three rounds. Deposits for two cells or two owners share a pad. The offset between the seeds of the honest signer shows, and opens a refused response."""
    W, c = world(net, 0)
    st = Stock(c)
    for _ in range(12):
        R = st.run()
        if c.open(R, 0):
            continue
        k = R["pos"][0][1]
        dep, part = c.each(k, 4), lambda l: known(W, lambda p: p.kk(p.items[k], ("s", l, 1), l), 4, 0)
        full = lambda l: part(l)[0] ^ kmul(part(l)[1], W.p[l].kk(W.p[l].items[k], ("s", l, 1), l, True))
        for j in range(1, W.C.G):
            if how == "owner":
                b = kmul(dep["bd", 1, j] ^ dep["bd", 2, j], kinv(full(1) ^ full(2)))
                point = kmul(dep["bd", 3, j] ^ dep["bd", 1, j], kinv(b)) ^ full(1)
            else:
                b = kmul(dep["bd", 1, j] ^ dep["bd", 1, 0], kinv(full(1)))
                point = kmul(dep["bd", 3, j] ^ dep["bd", 3, 0], kinv(b))
            if b:
                break
        keys = {3: R["keys"][0][3] ^ kmul(point ^ part(3)[0], kinv(part(3)[1])), **{j: W.p[j].seeds(W.p[j].items[k], 0)[1] for j in W.bad}}
        R["z"][0] = c.response(R, 0, {j: c.unlock(R, 0, j, keys[j]) for j in S0})
        if refused(c, R) and near(c, R):
            return True


def stray(net, four, how):
    """Moves for rules without which nothing showed."""
    W, c = world(net, four)
    st = Stock(c)
    if how == "range":
        def move(R, reply): reply["D"][0] = (reply["D"][0] - GAP) % PP + PP
        return any(R and refused(c, R) and passes(st, R) and near(c, R) for R in (st.run([None, move]) for _ in range(8)))
    if how == "body":      # a showing on a position whose body is not sent; a refusal closes the list and a pass spends attempt 0, so this cannot work
        R = first_pass(st, 3)
        return any(c.show(R, 1, keys) for keys in R["sums"][0]) and again(st, R, 0, lambda: True, 1)
    c.all_take, h = True, W.p[4]
    pos, coin = st.pos(), st.get(2)
    if how == "kept":
        [c.each(x, 4) for x in (coin,) + pos[0]]
    h.approve(W.kid, b"m")
    S = S0 if how == "member" else (1, 2, 4)
    m, L = h.start(kid=W.kid, S=S, message=b"m", coin=coin, pos=pos), h.lists.get(coin)
    pads = lambda t: reduce(int.__xor__, (kval(W.p[j].layer(W.kid, W.su, 4), (("coin", L["d"], 0, t), W.kid, j, 4)) for j in W.bad))
    return bool(m) and m[0] ^ pads(0) == kmul(klag(4, S), h.kk(h.items[coin], 0))


TABLE = (
    ("sizes", "A, profile: T over f; Gamma shows", both(deposits, "profile")),
    ("setup terms", "A, set-up: its f is that of the key; s1 shows", both(known_setup, "low")),
    ("setup terms", "A, set-up: its list is that of the key; the same", both(known_setup, "stranger")),
    ("dealt profile", "A, take a deal: the profile of the deal is equal; the same", both(other_deal, "low")),
    ("dealt profile", "A, take a deal: the list of the deal is equal; the same", both(other_deal, "list")),
    ("no rebuild", "A, restart: no item comes back; s1 shows", both(second_answer, "rebuild")),
    ("own setup", "B, salt: the set-up of the key; s1 shows", both(known_setup, "second")),
    ("own salt", "B, request: the own newest salt; s1 shows", both(second_answer, "replay")),
    ("preparers", "B, request: the preparers of the profile; attempts beyond the cap", both(few_preparers)),
    ("size of O", "B, request: size of O; a refused response opens", both(panel, "short")),
    ("distinct O", "B, request: O holds each member once; the same", both(panel, "twice")),
    ("members of O, pair key held", "B, request: O lies among the preparers, and pair keys are held; the same", both(panel, "stranger")),
    ("size of S", "B, request: size of S; Gamma shows", both(deposits, "short")),
    ("distinct S", "B, request: S holds each member once; the same", both(deposits, "twice")),
    ("O holds S, pair key held", "B, request: S lies in O, and pair keys are held; the same", both(deposits, "stranger")),
    ("O holds S, erasure outside O", "B, request: S lies in O, with the erasure outside O; a refused response opens", both(panel, "outside")),
    ("count", "B, request: the count; attempts beyond the cap", both(past_cap)),
    ("count over restarts", "B, request: the count over restarts; the same", both(past_cap)),
    ("blind at join", "B, request: the blind is held; a refused response opens, on a value that the play is handed", both(blinds, "early")),
    ("blind kind", "B, request: the blind is of its kind; a refused response opens", one(blinds, 1, "kit")),
    ("blind kind, not spent", "B, the same, and held means not spent; a response on a picked coin", both(blinds, "coin")),
    ("blind kind, held in a step", "B, the same, and a step holds its blind; the same", both(blinds, "coin")),
    ("blind kid", "B, request: the blind is of this key; a refused response opens, on a value that the play is handed", both(blinds, "key")),
    ("blind S", "B, request: the blind is of this S; the same", both(other_signers)),
    ("name O", "B, request: the name hashes O; a refused response opens", both(panel, "split")),
    ("name S", "B, request: the name hashes S; Gamma shows, but for its first entry", both(two_masks)),
    ("name S, name O", "B, request: the name hashes S and O; s1 shows", both(two_sets)),
    ("only helpers", "B, deposit: only helpers; Gamma shows", both(deposits, "signer")),
    ("own S", "B, deposit: S from the record; the same", both(deposits, "told")),
    ("own panel", "B, deposit: O from the record; the same", both(deposits, "panel")),
    ("blind at deposit", "B, deposit: the blind is held; a refused response opens", [dropped_helpers]),
    ("batch in a pad", "B, hand pad: the batch; the difference of two u shows", both(same_pads, "batch")),
    ("index in a pad", "B, hand pad: the index; the same", both(same_pads, "index")),
    ("owner in a pad", "B, hand pad: the owner; a refused response opens", [lambda n: shared_pads(n, "owner")]),
    ("cell in a pad", "B, hand pad: the cell; the same", [lambda n: shared_pads(n, "cell"), lambda n: swapped(n, "cell")]),
    ("take once", "B, take: once; a response on a picked challenge", both(commitments, "late")),
    ("take once", "B, take: once; s1 shows", both(second_answer, "take")),
    ("form of w", "B, take: the form; a response on a challenge known ahead", both(commitments, "form")),
    ("approval", "C, List: an approval; a signature with none", both(approvals, "none")),
    ("approval kid", "C, List: it names this key; a signature on an approval for another key", both(approvals, "key")),
    ("approval S", "C, List: S is that of the approval; a signature on another signer set", both(approvals, "set")),
    ("approval once", "C, List: it is spent; two signatures on one approval", both(approvals, "once")),
    ("form mu", "C, List: mu is formed; a signature on another message", both(approvals, "mu")),
    ("set", "C, List: S of the items; a refused response opens", both(other_set)),
    ("panel at List", "C, List: O from the record; the same", both(panel, "list")),
    ("item kid", "C, List: items of this key; a response opens that its own test refuses, on a value that the play is handed", both(other_key)),
    ("kinds, not spent", "C, List: items of their kind, and held means not spent; a response on a picked coin", both(coins, "blind")),
    ("kinds, held in a step", "C, List: items of their kind, and a step holds its blind; the same", both(coins, "blind")),
    ("kinds, values held", "C, List: items of their kind, and a step holds the values that it reads; a refused response opens", both(blind_as_kit)),
    ("free", "C, List: a free attempt; s1 shows", both(second_answer, "free")),
    ("free", "C, List: a free kit; a refused response opens", both(learn, "open list")),
    ("free, not spent, second List", "C, List: a free coin, held means not spent, and a second List closes; a response on a picked coin", both(coins, "again")),
    ("distinct", "C, List: distinct attempts; s1 shows", both(second_answer, "twice")),
    ("distinct", "C, List: distinct kits; a refused response opens", both(learn, "twice")),
    ("blind at List, held in a step", "C, List: the blind is held, there and in each step; the same", both(dropped, "before")),
    ("drop closes, held in a step", "B, a drop of the blind closes the list, and the blind is held in each step; the same", both(dropped, "after")),
    ("one form", "C, step: the form from the profile; the same", one(learn, 1, "form")),
    ("order, listed", "C, step: the next positions, and their kits are listed; the same", both(second_step, "back")),
    ("order", "C, step: the next positions; a refused attempt is freed and answered", both(last_first)),
    ("whole replies", "C, step: whole replies; a second Open on one kit, and a refused response opens", one(learn, 1, "open")),
    ("whole replies", "C, step: whole replies; a refused attempt is freed and answered", [part_replies]),
    ("form of the coin", "C, step: the form of the coin; a signature on a picked challenge", both(coins, "long")),
    ("kit mark", "C, Mask: the mark on a kit; a refused response opens", both(learn, "freed")),
    ("wrap", "C, chain: the key for the number; the same", both(learn, "wrap")),
    ("new key", "C, chain: a new key in each step; the same", both(second_step, "next")),
    ("screen", "the screen a; the same", both(learn, "screen")),
    ("own factor", "a factor for each signer on a kit; the same", both(own_factor)),
    ("screen for bits", "the screen a'; the same", [lambda n: swapped(n, "screen")]),
    ("two factors", "two factors for the seeds; the same", [lambda n: swapped(n, "factors")]),
    ("coin key", "C, chain: the key of the coin; a response on a picked coin", both(coins, "key")),
    ("coin screen", "the screen a''; the same", both(coins, "screen")),
    ("coin factor", "a factor for each signer on a coin; the same", both(coins, "factor")),
    ("reject key", "C, chain: the reject key; s1 shows", both(second_answer, "behind")),
    ("showing", "C, show: the own accept key; s1 shows", both(second_answer, "false")),
    ("spend, forget", "C, show: the items are spent, and the list is forgotten; s1 shows", both(second_answer, "repeat")),
    ("verify", "C, coordinator: Verify; it hands out a signature that is refused", both(false_digit)))
IDLE = (
    ("name blind", "the blind in the name", both(blinds, "split")),
    ("erasure, erasure outside O", "the erasures alone", both(stray, "kept") + both(panel, "outside")),
    ("O holds S", "S in O, alone", both(panel, "outside") + both(deposits, "outside") + both(deposits, "stranger")),
    ("members of O", "O among the preparers, alone", both(panel, "stranger")),
    ("pair key held", "held pair keys, alone", both(panel, "stranger") + both(deposits, "stranger")),
    ("blind kind", "the kind of a blind, alone, for a coin", both(blinds, "coin")),
    ("blind at List", "a held blind at List, alone", both(dropped, "before")),
    ("drop closes", "the close at a drop, alone", both(dropped, "after")),
    ("held in a step", "a held blind in a step, alone", both(dropped, "before") + both(dropped, "after") + both(coins, "blind") + both(blinds, "coin")),
    ("member", "the own place in S", both(stray, "member")),
    ("one blind", "one blind for a list, by a false number or a picked coin", both(blinds, "two")),
    ("ranges", "the ranges of replies", both(stray, "range")),
    ("body sent", "a sent body at a showing", both(stray, "body")),
    ("kinds", "the kinds at List, alone", both(coins, "blind") + both(blind_as_kit)),
    ("values held", "the values that a step reads, alone", both(blind_as_kit)),
    ("free, not spent", "a free coin and not spent, beside the close at a second List", both(coins, "again")),
    ("free, second List", "a free coin and this close, beside not spent", both(coins, "again")),
    ("not spent, second List", "not spent and this close, beside a free coin", both(coins, "again")),
    ("not spent", "not spent, alone", both(coins, "blind") + both(blinds, "coin")),
    ("order", "the next positions, alone, for a step back", both(second_step, "back")),
    ("listed", "listed kits, alone", both(second_step, "back") + both(last_first)),
    ("spend", "the spending at a showing, alone", both(second_answer, "repeat")),
    ("forget", "the forgetting at a showing, alone", both(second_answer, "repeat")),
    ("name S", "S in the name, alone, for two signer sets on two panels", both(two_sets)),
    ("name O", "O in the name, alone, for the same", both(two_sets)))

if __name__ == "__main__":
    print("1. Signing")
    honest()
    print("2. Moves: plays that work with the rule dropped, and under all rules")
    controls(check, TABLE, IDLE, both(once))
    sys.exit(1 if bad else 0)
