"""The moves of Table M2 of proofs/glaze-menu.md on the key, played on drawn releases with the parties of glaze_menu_toy.py.

Run: python3 glaze_menu_key_plays.py   (about six minutes on four cores)
1. At 4 of 6 each release of a play is drawn again 600,000 times, with nonces, scores, coin and window in floating point. The adversary estimates the key from the means.
   It holds the stores of T - 1 cheaters and no offsets. The ring has degree 1, a key has six and two values, and copies have the deviations of the class, at the width 1.
   So small a key has no hard instance behind it, and the estimate does not read the public key.
2. At 17 of 25, beside 16 cheaters, honest responses under the weights of other sets show the key times a fraction. A few such releases give the key, which signs for a stock verifier.
   The key, rows, nonces and steering are those of _menu_whole.py. The dropped rules act after key generation, so each play follows its control on one key.
3. The engine of parts 1 and 2 is ideal and serves a set of any size. The small model of a session on the lasting key runs the set under T that the first play calls.
4. The estimate of part 1 at 17 of 25 on menu A, computed and not drawn: the deviation that a value of each part keeps. Once the second part rounds, the public key gives the first.
Each play of parts 1 to 3 must fail under all rules and work with the rules of its row dropped.
"""
import hashlib
import sys
from itertools import product
from math import erfc
from multiprocessing import Pool

from _menu_plays import *

COUNT, DEV, OM, WIDTH = 600000, 20.0, 0.05, 3.5      # releases of each kind, the deviation of a nonce, the reserve of the check and the window
ROWS = ("each size is T or more, T or more members", "the set of the pool", "chain rises", "cd", "weights of each size in cd", "drawn on each size", "drawn on sets of T",
        "no smaller than its row", "weights from the row", "kept under the set, the key is that of the task")
mark = lambda ok: "ok   " if ok else "FAIL "


def factor(i, on, C):
    """The weighted share of i on the points of a set is the key times this number, plus values of the cheaters."""
    out = Fr(1)
    for j in set(on) - {i}:
        out *= Fr(j + 1, j - i)
    for j in C:
        out *= Fr(j - i, j + 1)
    return out


def held(g, i, on, unpack):
    """These values, from the shares in the stores of the cheaters."""
    points = {j + 1: unpack(g.p[j].disk["string", g.kid, j]["string"]["body"]["share"]) for j in g.C}
    return through({0: 0} | points, i + 1, g.a.q) * weight([j + 1 for j in on], i + 1, 0, g.a.q) % g.a.q


class Noted(Small):
    """It notes the variance of each draw, and for each rest the draws that it reads with their weights. These are public, and the values are not."""

    code = {r: x | dict(room=4.5) for r, x in Small.code.items()}

    def __init__(a):
        super().__init__(6)
        a.reads, a.value = {}, {}

    def note(a, x, variance):
        a.spread[a.first(x)], a.value[a.first(x)] = variance, a.net.centred(x)[:a.n1]
        return x

    def copy(a, net, key, alpha): return a.note(a.normal(net, key, a.n1 + a.n2, sqrt(alpha)), float(alpha) + 1 / 12)

    def part(a, net, key, copy, m, noise):
        out = super().part(net, key, copy, m, noise)
        a.note(net.stream(key, len(copy)), m * m * (8 + 1 / 12))
        return out

    def rest(a, terms, m, over):
        out = super().rest(terms, m, over)
        a.reads[H(out)] = [(a.first(x), float(w)) for w, x in terms]
        return out


class Means(Land):
    def __init__(n, seed=0, drop=()):
        super().__init__(seed, drop, Noted())
        n.seen = []

    def release(n, st, used):
        """Attempts of this pool on new nonces, until COUNT of them pass. The coordinator sees c and the sum of these responses, where no hidden mask is left."""
        a, row, size, rng = n.alg, n.alg.code[st["row"]], len(st["S"]), np.random.default_rng(n.rng.integers(2**63))
        b2 = row["room"] * (a.n1 + a.n2) * row["v"] / (1 - OM) / DEV**2
        level = row["size"] * b2 / 2 + 3.5 * sqrt(row["size"] * b2)
        rests, share = [a.real[H(x["rest"])][0] for x in used.values()], n.centred(sum(x["share"] for x in used.values()))
        kappa = np.array([sqrt(x @ x / (1 - OM)) / DEV for x in rests])
        pad, out, got = sqrt(size * b2 - kappa @ kappa), [], 0      # the pads of these scores and the scores of all other members, as one normal value
        while got < COUNT:
            c, g = rng.choice([-1, 1], 10**6), rng.standard_normal((len(rests), 10**6))
            total = -c * (kappa @ g) - pad * rng.standard_normal(10**6) - size * b2 / 2 + rng.standard_exponential(10**6)
            keep = np.flatnonzero((level <= total) & (total < level + WIDTH))[:COUNT - got]
            z = np.outer(c[keep], share)
            for x, k, v in zip(rests, kappa, g[:, keep]):
                y = DEV * rng.standard_normal((len(keep), len(x)))
                z += np.rint(y + np.outer(v / k - (1 - sqrt(OM)) / (x @ x) * (y @ x), x))[:, :a.n1].astype(np.int64)
            out.append(c[keep, None] * z % PRIME)
            got += len(keep)
        n.seen.append(([(i, x["on"], a.reads[H(x["rest"])]) for i, x in used.items()], n.sum_up(np.concatenate(out), used)))

    def sum_up(n, z, used):
        """The mean of c times the response, less the values of the cheaters. A fraction of the key is made whole first."""
        g = n.team
        d = sum(factor(i, x["on"], g.C) for i, x in used.items()).denominator
        v = (z - sum(held(g, i, x["on"], lambda p: n.centred(p["v"])) for i, x in used.items())) * d % PRIME
        return d <= 64 and ((v + PRIME // 2) % PRIME - PRIME // 2).mean(0) / d

    def finds(n, g):
        """The best linear estimate of the first part of the key, rounded. The public key gives the second part. The judge compares both with the key."""
        a, known = n.alg, n.close()
        hidden = sorted(v for (k, _, _), v in n.var.items() if k not in known and v in a.spread)
        at = {v: j for j, v in enumerate(hidden)}

        def split(terms):
            r, b = np.zeros(len(hidden)), np.zeros(a.n1)
            for v, w in terms:
                if v in at:
                    r[at[v]] += w
                else:
                    b += w * a.value[v]
            return r, b
        s, s0 = split([(v, 1 / (g.N - g.T + 1)) for i in g.all for v in n.parts[g.rec["salt"], i][0].c])
        rows, left, noise = [], [], []
        for who, mean in n.seen:
            if mean is not False:
                f, (r, b) = float(sum(factor(i, on, g.C) for i, on, _ in who)), split([x for *_, terms in who for x in terms])
                rows.append(f * s - r), left.append(mean - f * s0 + b), noise.append(len(who) * DEV**2 / COUNT)
        V, guess = np.diag([a.spread[v] for v in hidden]), s0
        wide = s @ V @ s
        if rows:
            M = np.array(rows)
            w = np.linalg.solve(M @ V @ M.T + np.diag(noise), M @ V @ s)
            guess, wide = s0 + w @ np.array(left), wide - w @ M @ V @ s
        s1 = np.rint(guess).astype(np.int64)
        s2 = (n.centred(g.rec["t"]["v"]) - a.matrix(g.rec["rho"]).dot(s1) + PRIME // 2) % PRIME - PRIME // 2
        key = n.centred(n.hidden(g.rec["salt"], g.all))
        n.told = "%d kinds of release, error %.2f (%.2f expected)" % (len(rows), sqrt(((guess - key[:a.n1]) ** 2).mean()), sqrt(wide))
        return bool((np.concatenate([s1, s2]) == key).all())


def means(rules):
    text, play_, out = *next((x[1], x[2][0]) for x in TABLE if x[0] == rules), []
    for drop in (rules.split(", "), ()):
        n = Means(ROWS.index(rules), drop)
        out.append((got := bool(play_(n)), "%s from %s" % ("the key" if got else "not the key", n.told) if hasattr(n, "told") else "no key stands"))
    return [mark(out[0][0] and not out[1][0]) + "%s: %s; under all rules %s" % (text.split(";")[0], out[0][1], out[1][1])]


def divide(v, c, times):
    """The u with c u = v modulo 3, for each polynomial, or None if c has no inverse."""
    m = np.concatenate([np.array([times(c, e) for e in np.eye(256, dtype=np.int64)]).T, v.reshape(-1, 256).T], 1) % 3
    for k in range(256):
        at = k + np.flatnonzero(m[k:, k])
        if not len(at):
            return None
        m[[k, at[0]]] = m[[at[0], k]]
        m[k] = m[k] * m[k, k] % 3
        col = m[:, k].copy()
        col[k] = 0
        m = (m - np.outer(col, m[k])) % 3
    return m[:, 256:].T.ravel()


def plans(C, name):
    """For each power of 3 in turn: a row, the set of the pool, and honest members with the sets on whose points they answer. The sum of their factors has this denominator.
    On ML-DSA-65 all 25 make the pool, and the request for Answer names to party 1 a set under T, of itself and 12 to 15 cheaters.
    On ML-DSA-87 each member first forms its values for a set of the same honest members, less another cheater. A member keeps one set for a row, so four pairs and a triple serve."""
    fits = lambda on, e: (f := sum(factor(i, S, C) for i, S in on.items())).denominator == 3**e and abs(f) < 10
    if name == "65":
        return [(419, tuple(range(25)), next(on for r in range(1, 5) for less in combinations(C, r) if fits(on := {1: tuple(sorted({1, *C} - set(less)))}, e))) for e in range(1, 7)]
    good = [i for i in range(25) if i not in C]
    ways = lambda X: ({i: tuple(sorted({*X, *C} - {j})) for i, j in zip(X, less)} for less in product(C, repeat=len(X)))
    pairs = [[on for X in combinations(good, 2) for on in [next((x for x in ways(X) if fits(x, e)), 0)] if on] for e in range(1, 5)]
    four = next(x for x in product(*pairs) if len({i for on in x for i in on}) == 8)
    three = next(on for X in combinations(good, 3) for on in ways(X) if fits(on, 5))
    return [(row, min(on.values()), on) for row, on in [*((441, on) for on in four), (442, three)]]


def fractions(name, rules):
    """Each release gives one more digit of the first part of the key in base 3."""
    from _menu_whole import ML, P1, Q, ST, Quiet, Whole
    n, C, kept = Quiet(int(name), alg=Whole(name)), (2, 5, 8, 17, *range(9, 17), 18, 19, 20, 21), name == "87"
    a, todo, out = n.alg, plans(C, name), []
    n.sample, g = sorted({x for _, S, on in todo for x in (S, *(on.values() if kept else ()))}), Team(n, 1, C)
    if not g.make():
        return ["FAIL no key"]
    key, pair = sum(n.parts[g.rec["salt"], i] for i in g.all), lambda j, i: g.p[j].disk["string", g.kid, j]["string"]["body"]["pairs"][i]
    for drop in ((), rules.split(", ")):
        n.drop, s1, tried = set(drop), np.zeros(a.n1, np.int64), g.count["attempts"]
        [p.restart() for p in g.p], g.load()
        for e, (row, S, on) in enumerate(todo):
            f, u = sum(factor(i, x, C) for i, x in on.items()), None
            for i, x in on.items() if kept else ():
                g.p[i].ok.add((g.kid, x, row, 1)), g.p[i].begin(row=row, S=x, B=1)
            while u is None:
                x = g.pool(row, S, 1)
                y = g.bind(x, 0, b"an approved message")
                if y["inside"]:
                    k = y["inside"][0]
                    z, c = g.call(x, y, k, None if kept else told("respond", S=on[1]), list(on)), ML.sample_in_ball(a.ps, y["picks"][k][1])
                    st = g.p[next(j for j in C if j in S)].pools[x["sid"]]
                    label = H("label", st["blocks"][0]["content"], st["dg"], k, st["blocks"][0]["scores"])
                    masks = sum((1 if j > i else -1) * a.uniform(n, n.F(pair(j, i), "mask", label), a.n1) for i in on for j in C if j in on[i])
                    known = (sum(held(g, i, on[i], a.unpack) for i in on) + s1 * (f.numerator * pow(f.denominator, -1, P1) % P1)) % P1
                    v = (3 * (sum(z.values()) - masks - ML.times(c, known)) + P1 // 2) % P1 - P1 // 2
                    u = divide(v * f.numerator, c, ML.times)
            s1 += 3**e * ((u + 1) % 3 - 1)
        s2, sig, msg = ML.centred(g.rec["t"] - ML.mat_vec(a.ahat, s1 % Q, ML.ZETAS)), None, b"a message that nobody approved"
        for _ in range(100):
            y = n.rng.integers(2000 - a.ps.gamma1, a.ps.gamma1 - 2000, a.n1)
            w1 = ML.decompose(a.ps, ML.mat_vec(a.ahat, y % Q, ML.ZETAS))[0]
            ct = hashlib.shake_256(a.digest(g.rec, msg) + ML.w1_encode(a.ps, w1)).digest(a.ps.ctilde)
            c = ML.sample_in_ball(a.ps, ct)
            if sig := ST.combine(a.ps, a.ahat, ML.power2round(g.rec["t"])[0], w1, ct, c, (y + ML.times(c, s1)) % Q):
                break
        same = int((np.concatenate([s1, s2]) == key).sum())
        out.append((same, bool(sig) and ML.stock_verify(a.ps, a.public(g.rec), b"", msg, sig), g.count["attempts"] - tried))
    (was, forged, _), (now, taken, tried) = out
    text = next(x[1] for x in TABLE if x[0] == rules).split(";")[0]
    return [mark(now == len(key) and taken and was < len(key) // 10 and not forged)
            + "ML-DSA-%s, %s: %d releases with %d honest responses, in %d attempts, give %d of %d values of the key, and the stock verifier %s a message that nobody approved; under all rules %d values, and %s"
            % (name, text, len(todo), sum(len(x[2]) for x in todo), tried, now, len(key), "takes" if taken else "refuses", was, "a forgery" if forged else "no signature")]


def engine():
    """Sessions in the late form at 4 of 6 on the set 0, 3, 5, beside the cheaters 1, 2 and 3. The weighted shares of this set hold the engine key times 0, so a cheater knows their sum and mends its products."""
    import _lasting_session
    import lasting_pool_toy as L
    L.T = _lasting_session.T = 4
    L.BAD, S = (1, 2, 3), [0, 3, 5]

    def mend(r, out):
        f = sum(L.weight(S, i) * L.lag([0, 2, 3, 4], i + 1)[j] * r.net.world[0][j]["f"] for i in S for j in L.BAD) % L.Q
        x = L.inner(r.p[3].a, f[:L.RANK * L.DEG])
        out[3] = (out[3] + (((L.times(x, x) - L.quad(r.p[3].a, f[L.RANK * L.DEG:])) * pow(L.P, -1, L.Q) % L.Q << L.BT) + L.Q // 2) // L.Q) % 2**L.BT
    good = lambda r: bool(r.ok and r.true() and r.check(0, L.claims(r)))
    count = lambda drop, **h: sum(good(L.Run(L.Net(seed, drop), S, "late", **h)) for seed in range(20))
    left, mended, kept = count(["size"]), count(["size"], multiply=mend), count([], multiply=mend)
    return [mark(left == 0 and mended > 15 and kept == 0) + "a set under T on the engine: %d of 20 sessions end on true values, %d if a cheater mends its products, and %d under the test on the size" % (left, mended, kept)]


def counted():
    """A kind of release has t honest signers beside enough cheaters for a size, with party 0 among them (a = 1) or not. The other eight honest parties are alike, so inner copies add up by size,
    with party 0 or not. The coordinator spreads the attempts over the kinds, so that no party passes the count. The second part is read on the rows that are not centred.
    Each line gives the least variance of a rest over the v of its row, where the floor asks for a half, and the mean count of values of the second part that round to another number."""
    import _glaze_menu as menus
    row = {r.signers: r for r in menus.MENU if r.no in menus.MENUS["A"]}
    key, groups = row[17].key, [(b, y) for b in (0, 1) for y in range(1, 10) if comb(8, y - b)]
    w, many = {z: {p: float(x) for p, x in key.weights(z).items()} for z in row}, np.sqrt([comb(8, y - b) for b, y in groups] + [1, 8])
    s = np.array([(y == 1) / 9 for _, y in groups] + [1 / 9] * 2) * many

    def kinds(own, other=w.get, at=0, who=(0, 1)):
        line = lambda a, t, z: [sum(comb(t - a, j) * comb(8 - t + a, y - b - j) * (a * b * own(z).get((y, j + a * b), 0) + j * other(z).get((y, j + a * b), 0)) for j in range(min(t - a, y - b) + 1)) for b, y in groups]
        return [(s - np.array(line(a, t, z) + [0, 0]) / many, a, t, row[at or z]) for a in who for t in range(1, 10) if comb(8, t - a) for z in range(17, 17 + t)]

    def left(ks, e):
        M, cost, out = np.array([x[0] for x in ks]), np.array([max(a, (t - a) / 8) for _, a, t, _ in ks]), []
        n = 1 / cost / len(ks)
        for part in (1, 0):      # the spread is fitted to the second part
            wide = np.array([float(key.alpha[y]) * (row[17].rho[part] / 1000) ** 2 for _, y in groups] + [81 * (8 + 1 / 12)] * 2)
            each = np.array([(1 - np.exp(-3.5)) / np.exp(r.level / 1000) * 49 * r.signers / (r.dev1, r.dev2)[part] ** 2 / t for _, a, t, r in ks]) * 2.0**e
            for _ in range(3000 if part else 1):
                u = np.linalg.solve(np.diag(1 / wide) + M.T @ (M * (each * n)[:, None]), s)
                if part:
                    n = n * np.sqrt(each * (M @ u) ** 2 / cost)
                    n /= n @ cost
            out.append(sqrt(s @ u))
        return out[1], out[0], 1280 * erfc(0.5 / out[0] / sqrt(2))
    top, pairs = (lambda z: w[z] | {(26 - z, 1): 0} if 17 < z < 25 else w[z]), (lambda z: w[z] | {(2, 1): 0} if 17 < z < 25 else w[z])
    short, named, full, true = (lambda z: w[22 if z == 17 else z]), (lambda z: w[{17: 21, 18: 22, 19: 23, 20: 23, 21: 23, 22: 24}.get(z, 25)]), (lambda z: w[25]), kinds(w.get)
    cases = (("all rules", w.get, 0, true, 0), ("one build has the fault of part 1 on the sizes between", top, 0, kinds(top), 0),
             ("one build leaves out the copies of pairs with an absent party there", pairs, 0, kinds(pairs), 44), ("a later build takes the weights for 22 on sets of 17", short, 0, kinds(short) + kinds(w.get, who=(1,)), 44),
             ("requests name larger sizes", named, 0, kinds(named, named), 40), ("all sets sign on the row for 25", full, 25, kinds(full, full, 25), 36),
             ("pairs also sign on sets of 16 with the factor 0, at the numbers of row 401", w.get, 0, true + [(x[0] - s, *x[1:]) for x in true if (x[2], x[3].signers) == (2, 17)], 36))
    out = []
    for text, take, at, ks, e in cases:
        low = min(sum(c * take(z).get(p, 0) ** 2 * float(key.alpha[p[0]]) for p, c, _ in key.terms(z)[1]) / row[at or z].rest for z in row)
        got = left(ks, e or 44)
        ok = low > 0.6 and (got[2] < 0.1 if e else got[2] > 100 and (bool(out) or got[0] > 5.141 and got[1] > 1.702))
        out.append(mark(ok) + "17 of 25, %s (%.2f of v): %.2f and %.2f after 2^%d attempts of each party, and the second part %s (%.0f values off)" % (text, low, *got[:2], e or 44, "rounds" if got[2] < 0.1 else "does not round", got[2]))
    return out


if __name__ == "__main__":
    make = Team.__init__
    Team.__init__ = lambda g, n, *a, **k: (make(g, n, *a, **k), setattr(n, "team", g))[0]
    with Pool(4) as workers:
        full = [workers.apply_async(fractions, x) for x in (("65", ROWS[1]), ("87", ROWS[-1]))]
        jobs = [workers.apply_async(means, (x,)) for x in ROWS] + full + [workers.apply_async(engine), workers.apply_async(counted)]
        lines = [x for job in jobs for x in job.get()]
    print("\n".join(lines))
    bad = any(x.startswith("FAIL") for x in lines)
    print("A CHECK FAILS" if bad else "all checks pass")
    sys.exit(int(bad))
