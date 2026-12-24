"""Frazil on ML-DSA-44 and ML-DSA-87 with parties that take messages (Tables A to D of proofs/other-sets-frazil.md).

Run:  python3 sets_frazil_inputs.py   (about five minutes)

Four holders beside one cheater, on two slots, at the sizes of each column. Seeds, salts and names of runs, positions of pieces, points, pads, powers and the move in key generation, e_u, Commit, tables, rows,
bundles, chains, locks, roots, (A1) and (A2) are real. Set-ups, the dealer, rho, t, kid, gates, e_o, checks, Y_2, the comparisons of the key test and the sum on keys are ideal. The check reads the rows for e_u in groups, Join has no reply, and accounts on (A2) have no veil.
In honest runs holder 1 runs the code with no test. Floats stand for exact Gaussians. A star marks a result on values, and two stars a computed bound.
"""
import sys

from _sets_frazil_desk import *

SEEN, KEPT_RUNS = defaultdict(list), {}
note = lambda name, x: SEEN[name].append(x) or x


def honest(col, form, key="deal", rounds=2, **more):
    def run(n):
        W, done = World(n, profile(col, form, **more), key=key), 0
        good = W.ok and set(W.s) == set(range(-W.C.S.ETA, W.C.S.ETA + 1))
        for r in range(rounds):
            c, log = Desk(W), []
            stock = c.batch(9, coins=9, audit=(r, 4) if W.C.robust else ())
            for i in range(4):
                sig = c.sign(b"m%d%d" % (r, i), stock, tuple(j for j in W.all if j != 1 + i), ctx=b"app" * (i & 1), log=log)
                done += bool(sig)
                good &= not W.pub.verify(b"app" * (i & 1), b"other", sig) if sig else not stock[0] or not stock[2] or W.C.form == 3 and not stock[1]
            good &= all(abs(m) < W.C.eta for *_, m in log) and not c.named and all([p.load() for p in W.p.values()]) and not any(p.items for p in W.p.values())
            TALLY.update(tests=len(log), messages=4)
        TALLY.update({"signed": done, "signed %d" % W.C.set: done, "runs": key == "run"})
        return good and done >= 3 * rounds - 1 and not TALLY["refused"] and not n.refused
    return run


def misses(name, col, form=None, verify=True, key="deal", before=None, world={}, **more):
    """A release whose number misses the log-ratio by over ten margins."""
    def run(n):
        W = World(n, profile(col, form, **more), key=key, **world)
        if not W.ok or before and not before(W):
            return False
        c, log = Desk(W), []
        stock = c.batch(7, coins=7)
        sigs = [c.sign(b"m%d" % i, stock, (1, 2, 3), log=log) for i in range(3)] if stock else []
        ms = sorted(abs(m) for *_, m in log) or [0]
        gap, released = np.median(ms), sum(g for _, _, g, _ in log)
        TALLY.update({"kept": 1, "kept and signed": any(sigs)} if not n.drop else {})
        if name == "idle" and n.drop:
            note("idle, " + ", ".join(n.drop), "%d of %d tests within the margin; %d of %d releases verify" % (sum(m < c.C.eta for m in ms), len(ms), sum(map(bool, sigs)), released))
        return released and (any(sigs) or not verify) and gap > 10 * c.C.eta and note(name, "%.2g nat at a margin of %.2g (%d tests, %.2g to %.2g; %d of %d releases verify)" % (gap, c.C.eta, len(ms), ms[0], ms[-1], sum(map(bool, sigs)), released))
    return run


def halved(n):
    """Pieces of a ring of 2^16 are scaled from 2^17. The number keeps half of <c, u>, and it moves by half of the circle where the wraps of the pieces sum to an odd number under c."""
    W, log = World(n, profile("44/3")), []
    c = Desk(W)
    stock = c.batch(40, 60, 40)
    sigs = [c.sign(b"m%d" % i, stock, (1, 2, 3), log=log) for i in range(16)]
    low, high = ([abs(m) for *_, m in log if (abs(m) > c.C.L / 4) == x] or [0] for x in (False, True))
    return any(sigs) and min(np.median(low), np.median(high)) > 10 * c.C.eta and note("scale of u", "%.2g nat in the median of %d tests and %.2g in that of the other %d, at a margin of %.2g" % (np.median(low), len(low), np.median(high), len(log) - len(low), c.C.eta))


def lean(name, col, form=None, count=100000, **more):
    """On values: the lean of passing responses along a long shift, in deviations of the mean."""
    def run(n):
        W = World(n, profile(col, form, **more))
        if not W.ok:
            return False
        C, rng, n1 = W.C, n.rng, W.C.size[0]
        cs = [c for c in (C.S.sample_in_ball(rng.bytes(C.S.CT)) for _ in range(100)) if (star(c, c)[1:128] ** 2).sum() <= C.cap]
        nu = max((times(c, W.s) for c in cs), key=lambda y: -C.theta(0 * y, y))
        t, z, wt = [], 0, 0
        for a, y in enumerate((nu[:n1], nu[n1:])):
            m = np.array([x / 2 ** C.tabs[a][1] for x in C.tabs[a][0]])
            xs, ps = np.arange(-len(m), len(m)) + .5, np.concatenate([m[::-1], m]) / 2
            look = np.repeat(xs, np.diff(np.rint(np.concatenate([[0], np.cumsum(ps)]) * 2 ** 16).astype(int))).astype(np.float32)
            t.append(np.concatenate([look[rng.integers(0, 2 ** 16, (2000, len(y)), np.uint16)] @ y.astype(np.float32) for _ in range(count // 2000)]).astype(np.float64))
            noise, norm = C.V[a] * ((C.T1, C.T2)[a] - C.f), sqrt(y @ y)
            wide = C.step[a] ** 2 * (ps @ xs ** 2) + noise
            z, wt = z + (C.step[a] * t[a] + rng.normal(0, 1, count) * sqrt(noise) * norm + y @ y) / wide, wt + y @ y / wide
        th = -sum((2 * d * x + y @ y) / (2 * v * d * d) for x, y, v, d in zip(t, (nu[:n1], nu[n1:]), C.v, C.step))
        v = rng.integers(0, C.m0, 20000)
        index, at = np.array([C.first(int(x)) if C.form == 3 else C.arc(C.walk(int(x))) for x in v]), rng.integers(0, 20000, count)
        rho, (lo, hi) = np.floor(((v[at] / C.m0 + th / C.L) % 1) * 2 ** RING + rng.random(count)).astype(np.int64), C.coins(rng, count)
        ok = C.bit((rho + lo) % 2 ** RING, hi, index[at])
        dev = z[ok].mean() / sqrt(wt) * sqrt(ok.sum())
        return abs(dev) > 6 and note(name, "%.0f deviations in %d draws" % (abs(dev), count))
    return run


def far(name, col, form, **more): return lambda n: (lambda W: W.ok and W.C.far() > -64 and note(name, "2^%.0f for a key" % W.C.far()))(World(n, profile(col, form, **more), key=None))


def renyi(name, **more):
    """Computed: the bits that the bound loses at 2^65 attempts and an advantage of 2^-128, from both tables and the noise that a holder forms. Pass, lack and error of the test are those of Table 2."""
    def run(n):
        W = World(n, profile("44/3", **more), key=None)
        if not W.ok:
            return False
        C = W.C
        parts = [ratios(C.tabs[a], C.var[a], (C.V[a] * (t - C.f) - SMOOTH[44][a]) / C.step[a] ** 2, mpf(C.step[a]), (256,), range(1, 79), reach=90) for a, t in enumerate((C.T1, C.T2))]
        bits = lost(0.672, 2 ** -67.9, 2 ** -43.1, *xi(C.S, ROW[44, 3], parts, 256)[::2], 256, 128)
        KEPT_RUNS.update({} if n.drop else {"loss": bits})
        return bits > 128 and note(name, "2^%.0f bits lost" % log2(bits))
    return run


def overlap(n):
    """On ML-DSA-87 with the positions for ML-DSA-65: a release shows the hidden piece of r, and so u."""
    W = World(n, profile("87", layout=layout(87, "large", False)))
    if not W.ok:
        return False
    c, log, C = Desk(W), [], W.C
    c.sign(b"m", c.batch(6, coins=6), (1, 2, 3), log=log)
    R, i = log[-1][:2]
    a, own = R["pos"][i][0], W.p[1].at.values()
    lab = (c.turn[a][0], "attempt", a[2])
    hidden = (R["core"][i] - own.vec(lab, "mu", C.size[0], Q))[1280:1536] % Q
    guess = centre(c.eu["u", a[2]] + own.form(lambda k: own.piece(k, lab, "r", 0, 256, 0), C.R) + hidden, 2 ** C.n)
    return (lambda r: r > 0.9 and note("layout", "correlation %.3f on 256 lanes" % r))(np.corrcoef(guess, star(W.truth[lab], W.s))[0, 1])


def along_u(robust):
    """Equal errors on five lanes of e_u, along the modulus of the check ring."""
    def run(n):
        W, log = World(n, profile("44/3", 3, robust=robust)), []
        c = Desk(W)
        c.shift = lambda x, v: (v + 2 ** 13 * np.isin(np.arange(256), (0, 5, 11, 15, 192))) % 2 ** W.C.n if x[0] == "u" else v
        stock = c.batch(13, coins=13, audit=(0,) * robust)
        out = [(c.sign(b"m%d" % i, stock, (1, 2, 3), log=log), log[-1][3]) for i in range(6)] if stock else []
        gap = max([abs(m) for s, m in out if s] or [0])
        return gap > 0.1 and note("groups of rows", "%.2g nat at a margin of %.2g" % (gap, W.C.eta))
    return run


def masks(n):
    W = World(n, profile("87"), key="run")
    return W.ok and (np.array([x - P * (x > P // 2) for x in W.view[3][0][2816:]]) == W.s[2816:]).all()


def again(n):
    """A false y shows each digit in a run that fails. The coordinator then hands on the salts of this run once more, and new ones if it is refused."""
    W, ys, guess = World(n, profile("44/3"), key=None), [], []
    first = W.keygen(lambda r, x: [ys.extend(ints(x[0])) or x[0] * 32 % P] if r == 2 else x)
    zeta = next(t for t in (pow(g, (P - 1) // 5, P) for g in range(2, 50)) if t != 1)
    digit = lambda u: (LAM1 * (u - pow(u, 4, P)) + LAM2 * (u * u - pow(u, 3, P))) % P
    for y, e in zip(ys, ints(W.view[3][0])):
        fit = [u for u in (pow(zeta, i, P) for i in range(5)) if (e - digit(u * power(y) * inverse(power(32 * y % P)) % P)) % P < 2 ** 28]
        guess.append((digit(fit[0]) + 2) % P - 2 if len(fit) == 1 else None)
    return not first and (W.keygen(salts=W.salts) or W.keygen()) and guess == ints(W.s) and note("own salt", "%d coefficients" % len(guess))


def long_key(n):
    C = Row(profile("44/3"), Net())
    return World(n, profile("44/3"), given=lambda rng: next(s for s in (rng.integers(-2, 3, 2048) for _ in range(10 ** 4)) if not C.fits(C.gamma(s)))).ok


def odd(col):
    C = Row(profile(col), Net())
    return lambda rng: next(s for s in (rng.integers(-2, 3, sum(C.size)) for _ in range(99)) if (s[C.size[0]:] < 0).sum() % 2 and C.fits(C.gamma(s)))


def fill(col):
    """One attempt on two slots. The reply in the empty slot has no mask, and neighbours in it differ by twice a coefficient of the sum."""
    def run(n):
        W = World(n, profile(col))
        c = Desk(W)
        c.batch(1, coins=1)
        reply, total = c.eu["u", 1], W.s.reshape(-1, 256).sum(0)
        return (centre(reply - np.concatenate([-reply[-1:], reply[:-1]]), 2 ** W.C.n) == 2 * np.concatenate([total[:1], -total[:0:-1]])).all()
    return run


def twice(col, form):
    """After a release and its Show the coordinator lists the same attempt on a new coin. The two responses differ by (c - c') s1. In two rounds the accept keys of the first list also open the second."""
    def run(n):
        W = World(n, profile(col, form))
        c, S = Desk(W), (1, 2, 3)
        stock = c.batch(10, 30, 16)
        for t in range(6):
            log = []
            if not c.sign(b"m%d" % t, stock, S, log=log):
                return False
            (R, i), coin = log[-1][:2], stock[2].pop(0)
            T = c.start(b"n%d" % t, coin, [(R["pos"][i][0], stock[1].pop(0) if form == 3 else None)], S)
            if not T or not c.step(T, 1) or form == 3 and not c.step(T, 0):
                return False
            if c.open(T, 0) or form == 2 and c.response(T, 0, R["keys"][i]) is not None:
                inv = np.array([pow(int(v), -1, Q) for v in ntt((c.pick(R, i)[3] - c.pick(T, 0)[3]) % Q)])
                s1 = centre(intt(ntt(((R["core"][i] - T["core"][0]) % Q).reshape(-1, 256)) * inv % Q), Q).ravel()
                return (s1 == W.s[:len(s1)]).all() and note("one answer", "%d coefficients in %d rounds" % (len(s1), form))
            [W.p[j].close(coin=coin) for j in S]
    return run


def quiet():
    """A run with the variance of row A7 at a quarter: signatures, and refusals. Only Commit reads the variance here, since checks are ideal and the noise has no chains."""
    n = Net(0, ["variance"])
    c = Desk(World(n, profile("44/3")))
    stock = c.batch(9, coins=9)
    return sum(bool(c.sign(b"m%d" % i, stock, (1, 2, 3))) for i in range(4)), len(n.refused)


def claim(n):
    W = World(n, profile("87"))
    c = Desk(W)
    return bool(c.sign(b"holder 2 lied", c.batch(6, coins=6), (1, 2, 3), ctx=b"frazil/claim" + bytes(8)))


def ground(n):
    """Spare bytes in the coin: three signatures on challenges whose hash starts with four zero bits."""
    W, got = World(n, profile("44/3")), []
    c = Desk(W)
    for a, k, coin in zip(*c.batch(9, 9, 9)):
        more = lambda R: next(x for x in ([R["kappa"][0] | t << 192, R["kappa"][1]] for t in range(1, 400)) if c.pick(R, 0, x)[2][0] < 16)
        got += [s for s in [c.sign(b"m", [[a], [k], [coin]], (1, 2, 3), first=more)] if s]
    return len(got) >= 3 and all(s[0] < 16 for s in got)


def long_challenge(n):
    W, log = World(n, profile("44/3")), []
    c = Desk(W)
    stock = c.batch(20, coins=20)
    out = [(c.sign(b"m%d" % i, stock, (1, 2, 3), log=log), log[-1]) for i in range(10)]
    return any(s and (star(c.pick(R, i)[3], c.pick(R, i)[3])[1:128] ** 2).sum() > 790 for s, (R, i, _, _) in out)


def short_pads(n):
    """On a false D the body of the signer that is no keeper opens, and the top bits of a term show the verdict bit at the chosen index."""
    W, right = World(n, profile("87")), []
    c, C, me = Desk(W), W.C, W.p[1]
    for a, k, coin in zip(*c.batch(4, 4, 4)):
        R, D = c.start(b"m", coin, [(a, k)], (1, 2, 3)), int(n.rng.integers(P))
        c.step(R, 1), c.step(R, 0, [D])
        x, it, at3 = R["bodies"][0]["of"][3], me.items[k], Seeds(me.seeds, 3, C)
        term, b1 = int.from_bytes(xor(x, flow(len(x), "body", R["d"], 0, R["ch"][3]))[:C.l // 8], "little"), it["verdict"][C.first(D)]
        fit = [b for b in (0, 1) if term >> 256 == kmul(lag(3, (1, 2, 3), C.K), at3.elt(it["lab"], "sigma", 1, (1,)) ^ kmul(b ^ kmul(3, b1 ^ b, C.l), at3.elt(it["lab"], "delta", 1, (1,)), C.l), C.l) >> 256]
        right.append(fit == [W.truth[it["lab"]][C.first(D)]])
    return all(right)


def short_covers(n):
    W = World(n, profile("87", 2, G=32), corrupt=())
    c = Desk(W)
    out = []
    for a in c.batch(3, coins=1)[0]:
        top, bits = [c.held[a]["rows"][i, c.garblers(a)[0]] >> 256 for i in range(32)], W.truth[c.turn[a][0], "kit", a[2]]
        out.append(len(set(top)) == 2 and all((x == top[0]) == (b == bits[0]) for x, b in zip(top, bits)))
    return all(out)


def audited(col, lie, blame=False):
    """An honest coordinator audits attempt 0, of which the cheater is a member."""
    def run(n):
        W = World(n, profile(col, 3, robust=True))
        W.p[1].lie.update(lie(W.C))
        c = Desk(W)
        stock, log = c.batch(5, coins=5, audit=(0,)), []
        if blame or not stock:
            return bool(c.named - {1})
        stock[0] = [a for a in stock[0] if a[2] != 1]      # attempts of which the cheater is a member
        return c.sign(b"m", stock, (2, 3, 4), log=log) is None and any(g for _, _, g, _ in log) and not c.named
    return run


def half(C): return dict(claims=lambda a, x: dict(x, centres={**x["centres"], (1, 0): (x["centres"][1, 0] + 2 ** (C.n - 1) * (np.arange(C.size[1]) < 8)) % 2 ** C.n}))
def along(C): return dict(claims=lambda a, x: dict(x, mu=(x["mu"] + 2 ** 20 * ((np.arange(C.size[0]) == 9) - 2 * (np.arange(C.size[0]) == 0))) % Q))
def point(C): return dict(sums=lambda x: [(x[0] + 1) % 2 ** C.n] + x[1:])
def bent(r0, new): return lambda n: World(n, profile("44/3"), key="run", bend=lambda r, x: [np.concatenate([[new(x[0][0])], x[0][1:]])] if r == r0 else x).ok


def false_pass(n):
    """An honest coordinator reads a rejected position as a pass, and holders refuse its Show, which closes the list."""
    W, log = World(n, profile("44/3")), []
    c = Desk(W)
    for b in range(4):
        stock = c.batch(24, coins=24)
        [c.sign(b"m%d.%d" % (b, i), stock, (1, 2, 3), log=log) for i in range(16) if not n.refused]
    true = [W.truth[c.turn[R["pos"][i][1]][0], "kit", R["pos"][i][1][2]][W.C.first(R["D"][i])] for R, i, _, _ in log]
    KEPT_RUNS[tuple(n.drop)] = c.bound, true.count(0), [g for _, _, g, _ in log] == true
    return any(g != x for (_, _, g, _), x in zip(log, true)) and (2, "show", "base") in n.refused


def wide_w(n):
    W, log = World(n, profile("44/3")), []
    c = Desk(W)
    c.bend = lambda w: w + 11264 * (w < 2 ** 14 - 11264)
    stock = c.batch(4, coins=4)
    [c.sign(b"m%d" % i, stock, (1, 2, 3), log=log) for i in range(2 if stock else 0)]
    return any(c.pick(R, i)[1].max() >= 44 or abs(m) > W.C.eta for R, i, _, m in log)


loads = lambda pro=None: lambda W: all([p.load(**(dict(pro=pro) if pro else {})) for p in W.p.values()])
HONEST = [honest("44/3", 3, "run"), honest("44/2", 2), honest("44/2", 2, "run", 1, G=32, last=151), honest("44/3", 3, rounds=1, sizes="spec"), honest("87", 3, "run"), honest("87", 2), honest("87", 2, rounds=1, G=32, last=211),
          honest("65", 3, rounds=1), honest("65", 2, rounds=1), honest("44/3", 3, robust=True), honest("87", 3, "run", robust=True)]
TABLE = [
    ("version", "A2, the version: a key with the weights and g_0 of row 3 of the base signs on the last column, and the number misses", [misses("version", "65", world=dict(old=True), before=loads())]),
    ("form of the column", "A3, the form: the far end passes 2^-64 for a key**", [far("form of the column", "44/3", 2)]),
    ("triple", "A3, the triple: responses lean along the shift*", [lean("triple", "44/3", G=16, k0=10)]),
    ("masses", "A6, the masses: the same*", [lean("masses", "44/3", count=300000, masses="half")]),
    ("cut", "A6, the cut: on masses that keep 38 bits of their field, and not 38 from their highest set bit, the bound loses over 128 bits**", [renyi("cut", cut="field")]),
    ("coin of the row", "A6, the coin: responses lean along the shift*", [lean("coin of the row", "44/2", count=300000, coin="base")]),
    ("variance", "A7, the variance: the bound loses over 128 bits**", [renyi("variance")]),
    ("groups of rows", "A8 and D2, groups of rows: a false e_u passes the check, and the number misses", [along_u(False), along_u(True)]),
    ("layout", "A9, the layout: a release shows u", [overlap]),
    ("stored profile", "A10, the stored profile: the number misses", [misses("stored profile", "44/2", before=loads(profile("44/3")))]),
    ("count of masks", "B1, a mask for each place: the last 1,024 coefficients of a stored key show", [masks]),
    ("own salt", "the base, a holder's own salt in the name of a run: a key is stored whose digits showed in a run that failed", [again]),
    ("ring of the key", "B9, the ring of the key: the number misses on ML-DSA-44 for a key with an odd count of negative entries in s2", [misses("ring of the key", "44/3", world=dict(given=odd("44/3")))]),
    ("weights", "B7, the weights: the number misses", [misses("weights", "87", key="run")]),
    ("caps", "B9, the caps: a key that fails the test of the column is stored", [long_key]),
    ("g0", "B8, g_0: the number misses", [misses("g0", "44/3", key="run")]),
    ("lifts", "C2, the lifts: the same", [misses("lifts", "44/3"), misses("lifts", "87")]),
    ("constant in u", "C3, the constant in u: the same", [misses("constant in u", "87")]),
    ("no factor 2", "C3, no factor 2: the same", [misses("no factor 2", "44/2")]),
    ("fill", "C3, fill: the sum of all polynomials of the key shows", [fill("44/3"), fill("87")]),
    ("scale of u", "C5, the scale of u: the number misses on ML-DSA-44", [halved]),
    ("ring of part two", "C6, the ring of the narrow part: a response opens, and the number misses", [misses("ring of part two", "87", verify=False)]),
    ("whole covers", "C7, whole covers: all verdict bits of a kit show up to a flip, with no cheater", [short_covers]),
    ("kept contexts", "C9, kept contexts: the group signs a string under the context of claims", [claim]),
    ("length of the coin", "C10, spare bytes in the coin: signatures on picked challenges", [ground]),
    ("filter", "C11, the filter: a signature on a longer challenge", [long_challenge]),
    ("whole pads", "C13, whole pads: a verdict bit at a chosen index, on a false D", [short_pads]),
    ("bound on a response", "C16, a bound on a response: a rejected position is read as a pass, and the list is lost", [false_pass]),
    ("one answer", "the base, one answer for an attempt: two responses on one nonce give s1", [twice("44/3", 3), twice("44/2", 2), twice("87", 3), twice("87", 2)]),
    ("constant in accounts", "D4, no constant in a holder's part: an honest party is named", [audited("87", point, True)]),
    ("whole centres", "D6, whole centres: the same, with no lie", [audited("87", lambda C: {}, True)]),
    ("no row times 2", "D7, no row times 2: false centres pass the audit and spoil releases with no name", [audited("87", half)]),
    ("groups of the degree", "D7, groups on mu: false points do the same", [audited("44/3", along)]),
]
IDLE = [
    ("column of the set", "A3, the column of the set", [misses("idle", "65", set=87), lean("idle", "65", set=87, count=300000)]),
    ("least prime", "A3, the least p', at the 61 of the base", [far("idle", "44/2", 2, last=61), far("idle", "87", 2, last=61)]),
    ("zero", "B3, the spare at zero", [bent(2, lambda y: 0)]),
    ("fifth power", "B3, the test on fifth powers", [bent(2, lambda y: 2 * y % P)]),
    ("range of the move", "B6, the range of the move", [bent(3, lambda e: P - 3)]),
    ("ring of the key", "B9, the ring of the key, on ML-DSA-87, where tau is even", [misses("idle", "87", world=dict(given=odd("87")))]),
    ("range of w", "C8, the range of an entry", [wide_w]),
    ("size of the bound", "C16, the size of the bound", [false_pass]),
]
bad = []
def check(name, holds): print(("ok    " if holds else "FAIL  ") + name, flush=True); bad.extend([] if holds else [name])
def first(name, holds):
    check(name, holds)
    if name.startswith("honest"):
        print("      OpenSSL accepted %d signatures on %d messages (%d, %d and %d on ML-DSA-44, 65 and 87; else the batch ran out) and refused %d; %d tests met the log-ratio within the margin; %d keys from runs; %d audits named nobody"
              % tuple(TALLY[x] for x in ("signed", "messages", "signed 44", "signed 65", "signed 87", "refused", "tests", "runs", "audits")))
controls(first, TABLE, IDLE, HONEST)
check("plays on the number: %d of %d runs that no holder refused signed under all rules" % (TALLY["kept and signed"], TALLY["kept"]), TALLY["kept and signed"] == TALLY["kept"])
check("under all rules the bound loses %.2f bits, under the 0.85 of Table 2" % KEPT_RUNS["loss"], KEPT_RUNS["loss"] < 0.85)
check("the bound on a response decided %d of %d rejects at 4 gamma_1 and %d of %d at 2^21, and the range the others" % (KEPT_RUNS[()][:2] + KEPT_RUNS["size of the bound",][:2]), all(KEPT_RUNS[()]) and all(KEPT_RUNS["size of the bound",]))
check("with the variance of A7 dropped %d of 4 messages sign, and steps refuse %d times" % (x := quiet()), x == (4, 0))
ends = max(Row(profile(col, 2, last=61, G=G, N=N, f=f, T=N, T1=f + 1, T2=f + 1), Net()).far() for col in ("44/2", "87") for G in (16, 32) for N in range(3, 26) for f in range(1, (N + 1) // 2))
check("at p' = 61 the far end for a key is 2^%.1f at most, on both sets and for all N up to 25 and f under N / 2**" % ends, ends < -64)
[print("      %s: %s" % (k, "; ".join(v))) for k, v in SEEN.items()]
print("%d plays in %d rows, and %d idle rows" % (sum(len(r[2]) for r in TABLE), len(TABLE), len(IDLE)))
sys.exit(1 if bad else 0)
