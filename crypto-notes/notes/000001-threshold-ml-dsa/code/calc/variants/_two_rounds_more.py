"""More plays for two_rounds_inputs.py: lists that the coordinator rewrites, coins over two batches, other primes, rules whose lack stops honest runs, and a digest that holds the private parts."""
import importlib
import sys

import _two_rounds_moves as moves
from _fips204 import intt, ntt
from _two_rounds_lead import *
from _two_rounds_online import honest, power

inv = moves.inv


@functools.cache
def other(primes):
    """A second copy of the modules, on another list of primes."""
    kept = {k: sys.modules.pop(k) for k in list(sys.modules) if k.startswith("_two_rounds_") and k != __name__}
    os.environ["TWO_ROUNDS_PRIMES"] = primes
    out = importlib.import_module("_two_rounds_scaled")
    out.World.scaled = lambda W, *a: out.Coin(*a)
    del os.environ["TWO_ROUNDS_PRIMES"]
    [sys.modules.pop(k) for k in list(sys.modules) if k.startswith("_two_rounds_") and k != __name__]
    sys.modules.update(kept)
    return out


def abroad(primes, play):
    def run(W, seed):
        x = other(primes)
        V = x.World(seed, W.drop)
        V.met, V.refused = W.met, W.refused
        return play(x, V)
    return run


def narrow(x, W): return x.law(W, 0, 2**-11)


def solved(one, two):
    """s_1 from two responses on one nonce."""
    d = ntt((one[1] - two[1]) % Q)
    return np.array_equal(centre(intt(ntt(((one[0] - two[0]) % Q).reshape(5, 256)) * np.array([inv(z, Q) for z in d]) % Q).ravel() % Q, Q), KEY.s[:1280])


def again(W, C, strip, a, S=None):
    """strip gives both seeds of each speaker, the response and the challenge at a position. The second attempt of a list opens, is freed, and opens again."""
    L = W.two(W.one(C, (a, a + 1), S=S))
    x = strip(L, 0, {})
    y = strip(L, 1, {g: H("chain", L["dg2"], b"", x[0][g]) for g in L["Sp"]})
    W.free(L, a, x[1])
    N = W.two(W.one(C, (a + 1,), S=S))
    return bool(N) and solved(y[2:], strip(N, 0, {})[2:])


def point(L, i, rest, seed): return at([0], {g: (rest[g][:1280] - short(1280, Q, "z", L["dg2"], L["chain"][i]["a"], seed[g])) % Q for g in L["Sp"]}, Q)[0], L["chain"][i]["pick"][3]


def both(ident, made, top, S):
    """Both seeds of each speaker, from all top keys."""
    seeds = {g: {tuple((made["rows"][g][d] - sum(cover((ident, h), d, g, top[h][d]) for h in S)) % P) for d in range(G)} for g in S}
    return [{g: np.array(next(z for z in seeds[g] if np.array_equal(reject((ident, g), np.array(z)), made["reject"][g]) == b)) for g in S} for b in (True, False)]


def row_pads(W, seed):
    """Any 3 of 4: two rows of one honest party at the opened digit lie under one pad, and give the keys of the seeds."""
    C, S, key = W.start("any", 3, 4).prepare(4), (1, 2, 3), {}
    B = W.state(C, 2)

    def strip(L, i, locks):
        (v, labels, rest), a = W.read(L, i, locks), L["chain"][i]["a"]
        d, ident, made = v * G // M, (C["rid"], a, L["dg1"]), W.gather({j: z[1280:] for j, z in rest.items()}, S)
        top = {g: walk((ident, g), made["table"][g], v, labels[g]) for g in S}
        shown = {g: (made["rows"][g][d] - sum(cover((ident, h), d, g, top[h]) for h in S)) % P for g in S}
        b = int(not np.array_equal(reject((ident, 2), shown[2]), made["reject"][2]))
        for j, g in ((3, 1), (1, 3)) if not key else ():
            r = lambda h: rest[j][1280 + CUT + 4:].reshape(3, G, 2)[h - 1][d] - cover((ident, j), d, h, top[j])
            bit = int(at([j], {0: [b], 2: [int((admitted(B["emax"]) @ B["bits"][a] % P)[d])]}, P)[0][0])
            at_j = mulp((r(g) - r(2)) % P, inv(weigh(j, S, P) * bit % P, P)) + W.p[2].mask(B, 2, j, C["keys"][2]["points"][j][0], -1)[0]
            key.update({2: B["D'"], g: at([0], {j: at_j % P, 2: B["keys"][g][0]}, P)[0]})
        s1 = {g: (shown[g] + (1 - b) * key[g]) % P for g in S}
        return {g: (s1[g] - key[g]) % P for g in S}, s1, *point(L, i, rest, s1)
    return again(W, C, strip, 0, S)


def one_place(W, seed, kind="helped"):
    """Nobody is corrupt. One value of the stream of H1, or of P5 in the plain kind, covers all lanes, so their differences show, and 31 guesses on one row of a table give each key."""
    C, D, p = W.start(kind, *dict(helped=((2, 3), (2, 5), (3, 7)), plain=((3, 3), (5, 5)))[kind][seed], ()).prepare(4), {}, PS[0]
    v, labels, _ = W.read(W.two(W.one(C, (0,))), 0, {})
    sent = lambda g, i: {l: x["lane", i][:LN] for l, x in C["deal"][g]["points"].items()} if kind == "helped" else {l: x[0][1 + i] for l, x in C["keys"][g]["points"].items()}
    for g in C["Sp"]:
        diff = [at([0], {l: (x - x[0]) % q for l, x in list(sent(g, i).items())[:C["f"] + C["kp"]]}, q)[0] for i, q in enumerate(PS)]
        ident, d, row = ((C["rid"], 0), g), v % p, lambda k: C["made"][0]["table"][g][(k - 1) * 6 * LN:k * 6 * LN].reshape(6, LN) if k else 0
        for t in range(p):
            x = lambda k: row(k) - lanes(ident, 0, k, keyed(ident, 0, k, (labels[g][0] + (k - d) * (diff[0] + t)) % p))[1:]
            y = (x((d + 1) % p) - x(d)) * np.array([inv((d + 1) % p - d, q) for q in PS[1:]])[:, None] % PV[1:]
            if np.array_equal((y - y[:, :1]) % PV[1:], diff[1:]):
                D[g] = np.vstack([(diff[0] + t) % p, y])
        if g not in D:
            return False

    def strip(L, i, locks):
        (v, labels, rest), a = W.read(L, i, locks), L["chain"][i]["a"]
        s0, s1 = both((C["rid"], a), C["made"][a], {g: table(((C["rid"], a), g), np.array((obj(labels[g]) - v * obj(D[g])) % PV, np.int64), D[g])[1] for g in D}, C["Sp"])
        return s0, s1, *point(L, i, rest, s1)
    return again(W, C, strip, 1)


def cleared(W, seed, late=False):
    """The coordinator clears the refusals of honest rounder 1. Its parts of these sums then open outside their range."""
    W.start(*moves.KINDS[seed + late], early=not late)
    W.p[2].evil["y"] = 0
    clear = lambda j, m: m if late and j == 1 else m | dict(entries=m["entries"] | {1: 0 * m["entries"][1]})
    C = W.prepare(4, lie=dict(link=clear), upto="link" if late else None)
    if not (C["ready"] or late and C["stop"] == "upto"):
        return False
    return beyond(W, C, [j for j in C["link"] if not (late and j == 1)])


def beyond(W, C, senders):
    """True if over 20 parts of the one honest rounder, read from the lists of the first link, lie outside their range."""
    B, x = W.state(C, 2), C["links"][0]
    t, z = B["open"][0], W.p[2].lifts(B, {j: C["link"][j]["entry"] for j in senders})[0]
    part = obj(z) - sum(obj(B["chi"][0][t] @ W.state(C, j)["e"][:x["n"]]) + obj(W.state(C, j)["y"][0][t]) for j in W.bad)
    return 20 < (np.abs(part) > x["W"] - x["V"]).sum() and np.abs(part).max() <= x["W"] + x["V"]


def unshut(W, seed):
    """All rounders but party 1 are corrupt and take y = 0, so the link passes on all repetitions that open."""
    W.start(*(("plain", 3, 3, (2,)), ("any", 3, 4, (2,)), ("helped", 3, 5, (2, 3)))[seed])
    for j in W.bad:
        W.p[j].evil["y"] = 0
    C = W.prepare(4)
    return C["ready"] and beyond(W, C, C["link"])


def cancelled(W, seed):
    """3 of 7: the lanes of two corrupt signers have errors that cancel under one coefficient."""
    W.start("helped", 3, 7, (2, 3))
    for j, sign in ((2, 1), (3, -1)):
        W.p[j].evil["lanes"] = lambda B, i, x, sign=sign: {l: np.r_[sign * l * inv(8, PS[i]), y[1:]] % PS[i] for l, y in x.items()}
    return moves.part(W, W.prepare(1))


def decoded(W, seed):
    """Dealer 2 moves the point of party 1. The coordinator draws its finding from End and the replay or, without the rule, from the decoder of Algorithm 11 on the lists of the test of fit."""
    W.start(("plain", "any")[seed], 3, 4)
    W.p[2].evil["bend"] = {("mask", 1): 1}
    C = W.prepare(1, who=W.who, upto="fit")
    lists = [{l: x["entry"]["mask", 0][c:c + 1] for l, x in C["fit"].items()} for c in range(NF[0])]
    off = lambda x: {j for j in x if not fits(x, 1, PS[0]) and fits({l: y for l, y in x.items() if l != j}, 1, PS[0])}
    named = moves.replay(W, C) if W.builds("no decoder before the commit point") else set().union(*map(off, lists))
    assert named
    return bool(named - set(W.bad))


def at_zero(x, W):
    """Any 4 of 5 with the first prime 5: party 5 stands at 0, holds these lanes, and reads both seeds of each listing."""
    C, S, p = W.start("any", 4, 5, (5,)).prepare(4), (1, 2, 3, 4), 5

    def strip(L, i, locks):
        y = L["chain"][i]
        v, labels, rest = W.read(L, i, locks)
        ident, made, top = (C["rid"], y["a"], L["dg1"]), W.gather({j: z[1280:] for j, z in rest.items()}, S), {}
        for g in S:
            D = np.zeros((7, LN), np.int64)
            D[0] = W.state(C, 5)["keys"][g][1]
            x0, x1 = (x.lanes((ident, g), 0, d, keyed((ident, g), 0, d, (labels[g][0] + (d - v) * D[0]) % p)) for d in (0, 1))
            D[1:] = (made["table"][g][:6 * LN].reshape(6, LN) - x1[1:] + x0[1:]) % x.PV[1:]
            top[g] = x.table((ident, g), np.array((obj(labels[g]) - v * obj(D)) % x.PV, np.int64), D)[1]
        s0, s1 = both(ident, made, top, S)
        return s0, s1, *point(L, i, rest, s1)
    return C["ready"] and again(W, C, strip, 0, S)


def aimed(W, C, coin, S=None):
    """The challenges of this coin are named before round 1, and a signature follows under one of them."""
    rest, m = tuple(range(1, 7)), W.approve()
    aim = {x["a"]: x["pick"][2] for x in view(W, C, b"", rest, KEY.mu(m), coin)[1]}
    end = W.sign(C, rest, m, S=S, coin=0)
    return bool(end and end["true"] and end["x"]["pick"][2] == aim.get(end["a"]) and end["sig"])


def next_coin(W, seed):
    """A coin of one batch opens, and the hand-off of the next batch gives its coin."""
    T, N, bad = ((2, 3, (2,)), (2, 5, (2,)), (3, 5, (2, 3)))[seed]
    W.start("helped", T, N, bad)
    A, B = W.prepare(4), W.prepare(8)
    L, h = W.one(A, (0,), coin=0), max(A["holders"])
    old = at([h], {0: L["kappa"][0]} | {j: W.state(A, j)["kappa"][0] for j in bad}, P)[0]
    point = (B["rows"][h]["x"]["coin"][0] - A["rows"][h]["x"]["coin"][0] + old) % P
    return aimed(W, B, at([0], {h: point} | {j: W.state(B, j)["kappa"][0] for j in bad}, P))


def unnamed(W, seed):
    """The least signer is corrupt, and the product for the coin by itself lies under the stream of its key."""
    C = W.start("helped", 2, (3, 5)[seed], (1,)).prepare(8)
    x, d = C["rows"][3]["x"], W.p[1].mask(W.state(C, 1), 1, 3, C["keys"][1]["points"][3][0], -1)[1]
    point = fmul(((x["coin"][0] - x[1][0]) % P).reshape(3, 5), power((np.array([1, 0, 0, 0, 0]) - d) % P, P**5 - 2)).ravel()
    return aimed(W, C, at([0], {3: point, 1: W.state(C, 1)["kappa"][0]}, P))


def pad_again(W, seed):
    """Round 1 of two batches. One honest message of the second gives its coin."""
    W.start(*moves.KINDS[2 - seed])
    A, B = W.prepare(4), W.prepare(8)
    j, S = (1, (2, 3, 4)) if seed else (3, None)
    L, y = W.one(A, (0,), coin=0), W.one(B, (0,), coin=0, to=[j])["got"][j]["x"]
    point = (mulp((y[0] - L["got"][j]["x"][0]) % P, inv(weigh(j, (1, 2, 3), P), P)) + L["kappa"][0] + L["kappa"][1] * j) % P
    own = W.state(B, 2)["kappa"][0]
    zero = at([0], {j: point, 2: own}, P)[0]
    return aimed(W, B, np.stack([zero, mulp((own - zero) % P, inv(2, P))]), S)


def link_lists(W, seed):
    """Nobody is corrupt. The coordinator adds one nat to the sums of P2 and rewrites the lists of the link. It copies chi and the kept repetitions, which are public, from the record of the receiver."""
    kind, T, N, early = (("helped", 2, 5, True), ("any", 3, 4, False), ("plain", 3, 3, True))[seed]
    W.start(kind, T, N, (), early)
    e = np.array(obj(moves.error(W, kind, 4)) * M // P, np.int64)

    def linked(j, m):
        B = W.p[j].batches[moves.last(W)["bid"]]
        hit = lambda l: B["chi"][l][B["open"][l]] @ e[sum(B["sizes"][:l]):][:B["sizes"][l]]
        fix = lambda i, l, y: y if i == "P" else (y - P % PS[i] * (hit(l) % PS[i]) * inv(B["kp"], PS[i])) % PS[i]
        return m | dict(entries={l: {k: fix(*k, y) for k, y in x.items()} for l, x in m["entries"].items()})
    summed = lambda j, m: m | dict(sums={k: (x + e) % PS[k[1]] if k[0] == "m" else x for k, x in m["sums"].items()})
    return any(moves.signs(W, W.prepare(4, lie=dict(summed=summed, linked=linked))) for _ in range(2))


def flipped(W, seed):
    """2 of 3: all bits of the lanes modulo 31 that the honest signer deals to the helper are flipped. Its label then belongs to another value, whose row opens."""
    W.start("helped", 2, 3)
    flip = lambda j, m: dict(points=m["points"] | {1: m["points"][1] | {("lane", 0): m["points"][1]["lane", 0] ^ np.r_[[31] * LN, [0] * NF[0]]}}) if j == 3 else m
    C = next((C for _ in range(4) for C in [W.prepare(8, lie=dict(take=flip))] if C["ready"]), None)
    for a in range(8 if C else 0):
        L, B, p = W.two(W.one(C, (a,))), W.state(C, 2), 31
        (v, labels, rest), x, k = W.read(L, 0, {}), L["chain"][0], C["idx"][a]
        pub, key = (B["pub"][0][k] @ weights(x) + (2 * (obj(weights(x)) @ B["phi"][k]) + P) // (2 * P)) % p, B["lane"][0][1][:LN]
        r = dict(zip((1, 2, 3), at((1, 2, 3), {0: [(v - pub) % p], 2: [B["rho"][0][k] @ weights(x) % p]}, p)[:, 0]))
        w, free, known = {j: weigh(j, (1, 2, 3), p) for j in r}, lambda j: 1 - j * inv(2, p), lambda j: key * j * inv(2, p)
        labels[1][0] = (labels[1][0] - w[1] * known(1) * r[1] - w[3] * (31 - known(3)) * r[3] - w[2] * key * r[2]) % p
        u = int(crt([pub + w[1] * free(1) * r[1] - w[3] * free(3) * r[3]] + [v % q for q in PS[1:]]))
        d, ident, made = u * G // M, (C["rid"], a), C["made"][a]
        top = {1: walk((ident, 1), made["table"][1], u, labels[1]), 2: B["seeds"][a]["top"][d]}
        seed_ = {g: (made["rows"][g][d] - sum(cover((ident, h), d, g, top[h]) for h in top)) % P for g in top}
        z = at([0], {g: (rest[g] - short(1280, Q, "z", L["dg2"], a, seed_[g])) % Q for g in top}, Q)[0]
        if np.array_equal(z, (C["engine"].hat[a, :1280] + times(x["pick"][3], KEY.s[:1280])) % Q) and not C["engine"].passes(a, x["pick"][3]):
            return True


def flipped_key(W, seed):
    """3 of 7 with signers 1, 4 and 6: all bits of both honest keys of H5 toward helper 3 are flipped. A coin from the cheaters' points then passes."""
    W.start("helped", 3, 7, (2, 6))
    flip = lambda j, m: dict(points={g: ([x[0], x[1] ^ (2**44 - 1) * (g != 6)], t) for g, (x, t) in m["points"].items()}) if j == 3 else m
    C = next((C for _ in range(8) for C in [W.prepare(4, S=(1, 4, 6), lie=dict(rows=flip))] if C["ready"] or W.refused[-1][2] != "held"), None)
    if not C or not C["ready"]:
        return False
    good, sign, own = (1, 3, 4), {1: 1, 3: -1, 4: 1}, lambda f: {j: f(W.state(C, j)) for j in (2, 6)}
    w, free, zero = {j: weigh(j, C["holders"], P) for j in C["holders"]}, dict(zip(good, at(good, {0: [1], 2: [0], 6: [0]}, P)[:, 0])), lambda x: dict(zip(good, at(good, {0: 0 * x[2]} | x, P)))
    kappa, m = own(lambda B: B["kappa"][0]), W.approve()
    coin = (sum(mulp(y, sign[j] * w[j] * int(free[j]) % P) for j, y in zero(kappa).items()) % P)[None]
    aim = {x["a"]: x["pick"][2] for x in view(W, C, b"", (0, 1, 2, 3), KEY.mu(m), coin)[1]}
    L, mac = W.one(C, (0, 1, 2, 3), m, coin=0), {6: np.zeros(15, np.int64)}
    k = {j: y.reshape(3, 5) for j, y in (dict(zip(good, at(good, {0: L["kappa"][0]} | kappa, P))) | kappa).items()}
    for g in (1, 4):
        key = own(lambda B: B["keys"][g][1])
        known = sum(mulp(fmul(k[j], y), sign[j] * w[j] % P) for j, y in zero(key).items()) + sum(mulp(fmul(k[j], y), w[j]) for j, y in key.items()) + mulp(fmul(k[3], [2**44 - 1] * 5), w[3])
        mac[g] = (L["mac"][g] - known.ravel()) % P
    end = W.run(W.two(L, coin, mac))
    return bool(end and end["true"] and end["x"]["pick"][2] == aim.get(end["a"]))


def speakers(W, seed):
    C = W.start("plain", 3, 3).prepare(4, told=dict(Sp=(2,)))
    for _ in (0, 1):
        L = W.two(W.one(C, (0,)))
        L and W.read(L, 0, {})
    return W.twice()


def stops(W, seed, sizes, K):
    """Nobody cheats. The batch fails, or the walk of its first list ends on false seeds. A miss on true seeds does not count."""
    C = W.start("helped", *sizes[seed], ()).prepare(K)
    L = C["ready"] and W.two(W.one(C, tuple(range(K))))
    end = L and W.run(L)
    return not L or None in L["bits"] or bool(end and not end["true"])


on = moves.on
private = lambda play, *a: lambda W, seed: play(W, seed, *a, private=True)      # the digest holds a hash of each private part
TABLE = (("size of the fields", "the size of the fields: s_1", on(abroad("5 37 41 43 47 53 61", at_zero))),
         ("width", "scaled, the condition on (G - 2) w at G = 17: the law strays by over 2^-11", on(abroad("61 37 41 43 47 53 17", narrow), n=1)),
         ("tag of H1, added in H1", "the tag on lanes and their addition in the field: a rejected response", on(flipped)),
         ("tag of P5, added in P5", "the same in P5: a response under a challenge that was named first", on(flipped_key)),
         ("places in H1", "a place for each value in the stream of H1: s_1", on(one_place, n=3)), ("places in P5", "the same in the stream of P5: s_1", on(one_place, "plain")),
         ("rows name g", "any T of N, the pad of a row names g: s_1", on(row_pads)),
         ("own in refusals, auth in refusals", "Own and Auth on the refusals: honest parts of the link outside their range", on(cleared, n=3)),
         ("auth in refusals", "Auth on the refusals after the commit point: the same", on(cleared, True)),
         ("coefficients for each signer", "coefficients for each signer: the part of v in one slot", on(cancelled)),
         ("no decoder before the commit point", "no decoder on these lists: an honest party is named", on(decoded)),
         ("public part once", "the public part joins once: an honest list fails", on(stops, ((2, 3), (2, 5)), 8)),
         ("speakers", "speakers are formed: two values v", on(speakers)),
         ("blinds from the early seed", "blinds come from the early seed: an honest signer is named", on(lambda W, s: bool(moves.judge(W, s + 3, False)))),
         ("own in the test of fit, auth in the test of fit", "Own and Auth on the lists of the test of fit: the part of v in one slot", on(moves.slot, "lists")),
         ("own in the link, auth in the link", "Own and Auth on the lists of the link: a rejected response", on(link_lists, n=3)),
         ("mask of the link outside the test of fit", "the mask of the link stays outside the test of fit: an honest batch fails", on(stops, ((2, 5), (3, 7)), 8)),
         ("refusals for each link", "refusals for each link: the same", on(stops, ((2, 3), (3, 5)), 8)),
         ("H5 reads the digest", "H5 reads the digest: a signature under a challenge that was named first", on(next_coin, n=3)), ("name for kappa", "a name for the coin by itself: the same", on(unnamed)),
         ("pads read dg1", "the pads of round 1 read dg1: the same", on(pad_again)), ("g adds the rounded fraction", "g adds its key times the rounded fraction: an honest list fails", on(stops, ((2, 3), (2, 5)), 8)),
         ("kept repetitions only", "refused repetitions stay shut, beside f corrupt rounders: honest parts of the link outside their range", on(unshut, n=3)),
         ("one dealing of P5", "one dealing of P5, if the digest holds the private parts and both honest holders of a plain batch take the second one: one or two cells of r", on(lambda W, s: private(moves.cells, (1, 3))(W, 1))))
IDLE = tuple((x + " in " + y, x + " alone in " + y, plays) for y, plays in (("the test of fit", on(moves.slot, "lists", n=1)), ("the link", on(link_lists, n=1)), ("refusals", on(cleared, n=1))) for x in ("own", "auth")) + (
    ("tag of H1", "the tag on lanes alone", on(flipped, n=1)), ("added in H1", "their addition alone", on(flipped, n=1)), ("added in P5", "the addition in P5 alone", on(flipped_key, n=1)),
    ("fit of a coin", "Fit on the first coin, if the digest holds the private parts", on(private(moves.slot, "aimed"))), ("count of holders", "2f + 1 holders, on this digest", on(private(moves.slot, "two holders"))),
    ("one dealing of P5", "one dealing of P5, on this digest, if one holder alone takes the second one or the other is a helper", on(private(moves.cells)) + on(private(moves.cells, (1, 3)), n=1)))
HONEST = [honest("plain", 3, 3, 3, private=True), honest("helped", 2, 5, 3, private=True), honest("helped", 3, 7, 3, private=True), honest("any", 3, 4, 3, early=False, private=True),
          lambda W: not moves.outer(W, 0, True, True) and "auth in the link" in {r for _, _, r in W.refused}]
