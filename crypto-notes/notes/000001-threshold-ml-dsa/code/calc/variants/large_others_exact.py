"""Small exact cases for proofs/large-others-adaptive.md, on the small engine of large_adaptive_exact.py.

Run:  python3 large_others_exact.py        (under a minute)

Values are affine forms in all streams, modulo 11, and right factors of products are fixed at their values in a sampled run.
A view hides a value if the streams can move it while the view, the fixed factors and all values that are given away stay.
It hides several values if no sum of their multiples follows from these. Pads, echoes, coins and the test of form are ideal,
and Blind and the screen show a fresh value on a false view, as in the games of the proofs, but for one control on the screen.
"""
import random
import sys
from fractions import Fraction
from itertools import combinations, product

import numpy as np

from large_adaptive_exact import NEVER, NV, P, Engine, bad, check, echelon, lag, scenes, syndrome, systems


class More(Engine):
    def deal(s, kind, p):
        """One word of dealer p: draft, correction and the true word."""
        G = s.code(kind)
        who = np.arange(G.shape[1]) % s.M
        order = np.argsort(who == p, kind="stable")
        R, piv = echelon(G[:, order], P)
        S, info = R[:, np.argsort(order)], order[piv]
        st = np.array([s.var(p, who[c]) if who[c] != p or c in info else s.const(0) for c in range(G.shape[1])])
        word = S.T @ st[info] % P
        st[who == p] = word[who == p]
        s.view.extend(((st - word) % P)[c] for c in range(G.shape[1]) if who[c] != p and c not in info)
        return st, (st - word) % P, word

    def follows(s, x):
        R, piv = echelon(np.array(s.view + s.fixed)[:, 1:s.n], P)
        return not ((x[1:s.n] - x[1:s.n][piv] @ R) % P).any()

    def listed(s, x, p, r):
        s.view.extend(x if s.ever(p, r) else [])
        return x if s.sent(p, r) else np.array([s.const(s.rnd.randrange(P)) for _ in x])

    def end(s, X, Y, Z0, w, by, z0, star, r):
        """One level, the echo, the test of form with Open, the blinded error drawn afresh, and the last list."""
        L, one = s.L, s.const(1)
        ext = lambda V, at: np.tensordot(lag(range(len(V)), at, P), V, 1) % P
        n, kept = len(X), []
        for m in range(1, 2 * n - 1):
            mask, slot = w["m%d" % ((m - 1) // 2)], (m - 1) % 2
            e = s.padded((s.ev(ext(Y, m))[..., None] * np.einsum("sj,sljv->ljv", L, ext(X, m)) - L[slot][:, None] * mask) % P, r)
            kept.append(np.array([mask * (slot == t) + (t == 0) * (e + (m == 1) * s.lie.get("level", 0) * one) for t in (0, 1)]) % P)
        X, Y, Z = ext(X, 10), ext(Y, 10), np.tensordot(lag(range(2 * n - 1), 10, P), np.array([Z0 - sum(kept[:n - 1])] + kept), 1) % P
        if not s.all_in(r, r + 1):
            return "stops", None
        s.elements((by + sum(s.rnd.randrange(P) * x for x in s.tested)) % P, r + 1)
        y = (L @ (s.elements((Y - z0[0][0]) % P, r + 1) + z0[1][0]) + np.outer(s.lie.get("open", [0, 0]), one)) % P
        J = s.honest(r + 2)
        if not (s.all_in(r + 1, r + 2) and s.fits(J)):
            return "stops", None
        val = lambda x, t: s.slots(x, J, s.d)[t]
        D = sum(s.ev(val(Y, t)) * val(X[t], t) - val(Z[t], t) for t in (0, 1)) % P
        true = s.ev(D) == 0 and all(s.ev(val(Y, t) - y[t]) == 0 for t in (0, 1))
        if all(s.ever(j, r + 2) for j in range(s.M)):
            s.view.append((s.var() * (not true) - val(star, 0)) % P)
        s.elements(star, r + 3)
        return "true" if true else "false", D


def rounding(s):
    """A batch that carries y and names its slot 1: a difference toward a dealer, its input in points, a tie as a row, and a gate. All one-time sources are given away."""
    M, f, L, one = s.M, s.f, s.L, s.const(1)
    v = [s.var(), s.var()]
    y, sel = s.dealt(v), np.array([(1 - x) % P for x in s.pts])      # 1 in slot 1, 0 in slot 2
    pk = s.draw("packed") + s.draw("packed") + (s.draw("packed") if M - f < 5 else [])
    sg, bd, zs = s.draw("single"), s.draw("bundle")[0], s.draw("zero")
    w = {n: s.hand(n, a[0], c[0]) for n, (a, c) in zip(["x", "r", "x0", "y0", "m0", "m1", "m2", "m3"], pk)}
    by, star = s.hand("by", pk[8][0][0], pk[8][1][0], tested=False), s.hand("star", sg[0][0][0], sg[0][1][0], single=True)
    dealers = list(range(M - f - 1, M))[:1 if "dealers" in s.drop else M]
    cols, mask = [s.deal("packed", p) for p in dealers], s.deal("packed", dealers[0])
    xi = s.hand("mu", sum(c[0] for c in cols) % P, sum(c[1] for c in cols) % P)
    numbers = []
    for p, c in list(zip(dealers, cols))[1:]:      # chosen wires with the values of the columns
        d = s.deal("packed", p)
        numbers.append(s.hand("rho", d[0], d[1], s.listed((L @ (c[2] - d[2])) % P, p, 1)))
    msg = s.elements((s.ev(w["r"])[..., None] * w["x"] - bd[0][1]) % P, 2)
    g = s.hand("g", bd[0][0], bd[1][0], (L @ (msg + bd[1][1]) + np.outer(s.lie.get("sum g", [0, 0]), one)) % P)
    for x in (w["r"], w["y0"], w["x"], g, xi, *numbers):
        s.fix(x)
    s.fixed += [v[0]] + [x for c in cols for x in c[2]]
    out = dict(named=[v[0]], other=[v[1]], state="stops", least=[*w["r"][0], *w["y0"][0], v[0]])      # least: the right factors and the named slot
    if not s.all_in(2, 3):
        return out
    told = sel * np.where(np.arange(M) >= M - 2, 2 if "split" in s.drop else 1, 1)      # split: two parties were told another factor
    left = y * (s.ev(w["r"])[..., None] if "linear" in s.drop else told[:, None]) % P
    cover = [x * ("cover" not in s.drop) for x in zs[0]]
    shown = (L @ (s.elements((left - xi - cover[0][0]) % P, 3) + cover[1][0]) + s.lie.get("sum u", 0) * one) % P
    if "spoil" in s.drop:
        s.fixed.extend(zs[0][0][0])
        out["least"].extend(zs[0][0][0])
    V = s.hand("u", mask[0], mask[1], s.listed((L @ (cols[0][2] - mask[2]) + shown) % P, dealers[0], 4))
    s.fix(V)
    om = [s.rnd.randrange(1, P) for _ in range(4)]
    lin = np.array([-om[t] * g + om[2 + t] * (V + sum(numbers) - (t == 0 or "tie" in s.drop) * y) for t in (0, 1)]) % P
    zero, ones = np.zeros((2, M, NV), np.int64), np.tile(one, (2, M, 1))
    X = np.array([[om[0] * w["x"], om[1] * w["x"]], lin, [w["x0"]] * 2, [zero] * 2]) % P
    out["state"], out["D"] = s.end(X, np.array([w["r"], ones, zero, w["y0"]]), np.array([zero] * 2), w, by, zs[1], star, 5)
    return out


def run(s, shift=True, sign=1, both=False):
    """A run on carried wires, in slot 1: Fetch under a mask, Shift, a level, Open, Blind, the last list, Low and Release on a dummy key.
    The answers of the stock signer are given. sign: 1 for the true shift. both: the run reads both slots."""
    M, L, one = s.M, s.L, s.const(1)
    key = s.var()
    ke = s.dealt([key, key])
    ks = s.through(1, range(s.f)).T @ np.r_[[key], [s.var() for _ in range(s.f)]] % P
    s.view.extend(ks[j] for j in s.fall)
    vals = {n: [s.var(), s.var()] for n in ("b", "a", "zeta", "mask", "y", "gate", "x0", "y0")}
    w = {n: s.dealt(x) for n, x in vals.items()}
    star = s.through(1, range(s.f)).T @ np.array([s.var() for _ in range(s.f + 1)]) % P
    s.view.extend(star[j] for j in s.fall)
    for n in ("b", "a", "y0"):
        s.fix(w[n])
    c, at = s.rnd.randrange(1, P), (L.sum(0) if both else L[0])[:, None]
    mul = lambda x, y: s.ev(y)[..., None] * x % P
    e = s.padded(at * (mul(c * ke, w["b"]) - w["mask"] * ("mask" not in s.drop)) % P, 2) + s.lie.get("sum u", 0) * one
    Y = (w["mask"] + e) % P
    s.padded(at * (w["zeta"] * ("zeta" not in s.drop) + mul(Y, w["a"])) % P, 3)
    zero = np.zeros((2, M, NV), np.int64)
    X, R = np.array([c * ke, Y + w["zeta"], w["x0"], zero]) % P, np.array([w["b"], w["a"], zero, w["y0"]])
    ext = lambda V, m: np.tensordot(lag(range(4), m, P), V, 1) % P
    for m in range(1, 7):      # the masks of the level lie in the slot of the attempt
        s.padded((at * mul(ext(X, m), ext(R, m)) - at * s.dealt([s.var(), s.var()])) % P, 5)
    s.padded(at * ext(R, 10) % P, 6)
    lied = "sum u" in s.lie
    if all(s.ever(j, 7) for j in range(M)):
        s.view.append((s.var() * lied - lag([s.pts[j] for j in range(s.f + 1)], 0, P) @ star[:s.f + 1]) % P)
    s.elements(np.array([star, star]), 8)
    if not lied and s.all_in(8, 9):
        single, answers = np.array([ks, ks]), [s.var(), s.var()]
        s.fixed.extend(answers)
        s.padded(at * (w["gate"] + c * single) % P, 9, (answers[0] - sign * (vals["gate"][0] + c * key)) * shift)
        s.padded(at * (w["y"] + c * single) % P, 10, (answers[1] - sign * (vals["y"][0] + c * key)) * shift)
    return dict(key=[key], y=[vals["y"][0]], gate=[vals["gate"][0]], nonce=[key, vals["y"][0], vals["gate"][0]], others=[vals[n][1] for n in ("zeta", "mask", "y", "gate", "x0")])


def screens(s, real=False):
    """A tag under a key that nobody knows, an opening with a false reply, the screened sum and the list of the screen."""
    L, one = s.L, s.const(1)
    K = s.var()
    ke, x = s.dealt([K, K]), s.dealt([s.var(), s.var()])
    sg = s.draw("single")
    b, mu = (s.hand(n, sg[i][0][0], sg[i][1][0], single=True) for i, n in enumerate(("by", "star")))
    k1 = s.through(1, range(s.f)).T @ np.r_[[K], [s.var() for _ in range(s.f)]] % P
    s.view.extend(k1[j] for j in s.fall)
    s.fix(x), s.fix(b)
    e = s.padded((L[0][:, None] * (s.ev(x)[..., None] * ke - sg[2][0][0])) % P, 2)
    tau = s.hand("u", sg[2][0][0], sg[2][1][0], [(e + L[0] @ sg[2][1][0]) % P], True)
    told = (s.ev(s.padded(L[0][:, None] * x % P, 5)) + 3) % P
    if real:
        s.padded(L[0][:, None] * (s.ev(b)[..., None] * (tau - told * np.array([k1, k1])) - mu) % P, 6)
    elif all(s.ever(j, 6) for j in range(s.M)):
        s.view.append((s.var() - s.slots(mu, s.honest(NEVER - 1), s.f)[0]) % P)
    if s.all_in(6, 7):
        s.elements(mu, 7)
    return [K]


def spans():
    print("1. A batch that fails reads a carried wire at its named slots only")
    for M, f, count in ((5, 1, 72), (7, 2, 36)):
        good, states = [0, 0, 0, 0], {}
        for i, (fall, last, lie) in enumerate(scenes(M, f, count, M + 1)):
            s = More(M, f, i, fall, last, lie)
            x = rounding(s)
            states[x["state"]] = states.get(x["state"], 0) + 1
            good[0] += s.hides(x["other"])
            if x.get("D") is not None:
                t = More(M, f, i, fall, last, lie, ("tie",))
                good[1:] = good[1] + 1, good[2] + s.follows(x["D"]), good[3] + t.follows(rounding(t)["D"])
        check("%d parties, f = %d: the other slot hides in %d of %d runs %s; the last error follows from view and given values in %d of %d; control, a tie on both slots: in %d"
              % (M, f, good[0], count, dict(sorted(states.items())), good[2], good[1], good[3]), good[0] == count and good[1] == good[2] > count // 3 and good[3] == 0 and states.get("false", 0) > 3)
    def hidden(fn, what, fall, lie=None, drop=(), least=False, **k):
        n = 0
        for i in range(6):
            s = More(5, 1, i, fall, None, lie, drop)
            x = fn(s, **k)
            s.fixed = x["least"] if least else s.fixed
            n += s.hides(x[what] if what else x)
        return n
    n = hidden(rounding, "other", {2: 12})
    check("one late fall among five, with all rules: the other slot is hidden in %d of 6 runs" % n, n == 6)
    for name, drop in (("no cover on the difference", "cover"), ("a spoil that also shows the cover", "spoil"), ("a new wire in place of the public selector", "linear"), ("a selector from a split reply", "split")):
        n, m = (hidden(rounding, "other", {2: 12}, None, (drop,), least) for least in (False, True))
        check("control, %s: hidden in %d of 6 runs, and in %d if the other sources of the batch are not given away" % (name, n, m), n <= (1 if drop == "linear" else 0) and m == (0 if drop in ("cover", "spoil") else 6))
    def made_up(drop=(), shift=1):
        """The coordinator tells dealer 3 a difference that is 3 too large, moves the row by slices, and then this dealer falls. Both lies are constants, so they change the tie and not what hides."""
        n = [0, 0]
        for i in range(40):
            s = More(5, 1, i, {3: 12}, None, None, drop)
            s.lie = {"sum u": 3, "mu": s.through(2, range(s.f)).T @ [3 * shift, 3 * shift, 0] % P}
            x = rounding(s)
            s.fixed = x["least"][:-1]      # the right factors alone
            n = [n[0] + (x["state"] == "true"), n[1] + s.hides(x["named"])]
        return n
    n = made_up() + made_up(shift=0)[:1] + made_up(shift=-1)[:1] + made_up(("dealers",))
    check("a false difference that a shift of the row makes up, then the dealer falls: the batch is true in %d of 40 runs, and the named slot is hidden in %d; controls, true by luck modulo 11 in %d with no shift and in %d with the wrong sign; with one dealer true in %d and hidden in %d" % tuple(n), n[:2] == [40, 40] and max(n[2:4]) <= 10 and n[4:] == [40, 0])
    print("2. A run on a dummy key")
    for M, f, count in ((5, 1, 48), (7, 2, 36)):
        good = {}
        for name, how in (("true", {}), ("none", dict(sign=0)), ("sign", dict(sign=-1)), ("both", dict(both=True))):
            good[name] = [0, 0]
            for i, (fall, last, lie) in enumerate(scenes(M, f, count, M + 2)):
                s = More(M, f, i, fall, last, {k: v for k, v in lie.items() if k == "sum u"} or ({"sum u": 2} if i % 5 == 0 else {}))
                x = run(s, **how)
                good[name][0] += s.hides(x["nonce"])
                good[name][1] += s.hides(x["nonce"] + x["others"])
        check("%d parties, f = %d: given the answers, key, nonce and gate hide in %d of %d runs, and with the other slots in %d" % (M, f, good["true"][0], count, good["true"][1]), good["true"] == [count, count])
        check("   controls: a shift with no subtraction %d, with the wrong sign %d; a run that reads both slots %d, with the other slots %d" % (good["none"][0], good["sign"][0], *good["both"]),
              good["none"][0] == good["sign"][0] == good["both"][1] < count // 2 and good["both"][0] == count)
    for name, what, drop, k in (("no shift at Low and Release", "nonce", (), dict(shift=False)), ("no mask on Fetch", "key", ("mask",), {}), ("no mask on Shift", "key", ("zeta",), {}), ("two falls at f = 1", "key", (), {})):
        n = hidden(run, what, {1: 12, 3: 12} if name.startswith("two") else {2: 12}, None, drop, **k)
        check("control, %s: hidden in %d of 6 runs" % (name, n), n <= 1)
    n = [hidden(run, "nonce", {2: 12})] + [hidden(run, what, {2: 12}, shift=False) for what in ("key", "y", "gate")]
    check("one late fall with all rules: hidden in %d of 6; with no shift only sums show, and key, nonce and gate, each alone, are hidden in %d, %d and %d" % tuple(n), n == [6] * 4)
    print("3. The check key under a screen")
    good = sum(More(M, f, i, fall, last).hides_run() for M, f in ((5, 1), (7, 2)) for i, (fall, last, _) in enumerate(scenes(M, f, 30, M + 3)))
    check("with the screened value drawn afresh the key hides in %d of 60 runs, also given the blind" % good, good == 60)
    n = hidden(screens, None, {2: 12}, real=True)
    check("control, the real sum with the blind given away: hidden in %d of 6 runs" % n, n <= 1)


More.hides_run = lambda s: s.hides(screens(s))


def distance(a, b):
    return sum(abs(Fraction(a.count(k), len(a)) - Fraction(b.count(k), len(b))) for k in set(a) | set(b)) / 2


def last_list(M, f, p, late, macs=True):
    """Blind has closed on a false view, so its sum is a fresh value less mu and tells nothing of mu. A party takes one reply e and lists its point of mu, with MACs on e.
    It passes if its point stands in the list of degree f, each other party vouches for its point on this e, and mu + e = 0. MACs are ideal, and a fallen party vouches for anything.
    Gives the number of polynomials of mu on which an honest party passes."""
    pts, wins = list(range(2, M + 2)), 0
    at = lambda given, x: sum(w * v for w, v in zip(lag(pts[:f + 1], x, p), given)) % p
    for co in product(range(p), repeat=f + 1):
        point, took, down = [sum(c * x ** k for k, c in enumerate(co)) % p for x in pts], {}, set()
        def reply(j, e):
            took[j] = e
            return point[j]
        def fall(j):
            down.add(j)
            return point[j]
        def passes(j, given):
            vouched = all(k in down or (took.get(k), point[k]) == (took[j], at(given, pts[k])) for k in range(M) if k != j)
            return at(given, pts[j]) == point[j] and (vouched or not macs) and (at(given, 0) + took[j]) % p == 0
        if late:      # unlike replies to f + 1 parties, and all but the one with the right reply fall
            given = [reply(j, j) for j in range(f + 1)]
            right = -at(given, 0) % p
            for j in [j for j in range(f + 1) if j != right][:f]:
                fall(j)
        else:      # f parties fall first, and one honest list then gives mu
            given = [fall(j) for j in range(f)] + [reply(f, 0)]
            right = -at(given, 0) % p
        for j in range(f + 1, M):
            reply(j, right)
        wins += any(passes(j, given) for j in range(M) if j not in down)
    return wins


def counts():
    print("4. Counts over all coins")
    p, F = 7, range(7)
    d1, d2 = (1, 2), (3, 1)      # two refused tests on one key of two elements
    dot = lambda K, d: (K[0] * d[0] + K[1] * d[1]) % p
    real = [(b1 * dot(K, d1) % p, b2 * dot(K, d2) % p) for K in product(F, F) for b1 in F for b2 in F]
    kept = [(b1 * dot(K, d1) % p, b2 * dot(K, d2) % p, K) for K in product(F, F) if dot(K, d1) and dot(K, d2) for b1 in F for b2 in F]
    fresh = [(u, v, K) for K in product(F, F) if dot(K, d1) and dot(K, d2) for u in F for v in F]
    one = distance([(b * dot(K, d1) % p, b * dot(K, d2) % p, K) for K in product(F, F) if dot(K, d1) and dot(K, d2) for b in F], fresh)
    even = list(product(F, F))
    check("two screened tests lie within %s of fresh values, under 2 / 7, and equal them off luck; control, one blind for both: off luck at %s"
          % (distance(real, even), one), distance(real, even) < Fraction(2, p) and distance(kept, fresh) == 0 and one > Fraction(1, 2))
    worst = [max(distance([(b * (D - (x + c * x0) * dl) % p, x) for b in F for x0 in F for x in (0, 1)], [(u, x) for u in F for x in (0, 1)]) for D in F for dl in F if D or dl) for c in (1, 0)]
    check("the end of a check in a run lies within %s of a fresh value, at most 1 / 7, on a hidden bit as left factor; control, with no x0 %s" % tuple(worst), worst[0] <= Fraction(1, p) < worst[1])
    M, f, d, p = 7, 2, 3, 11
    n = [Fraction(last_list(M, f, p, *how), p ** (f + 1)) for how in ((True,), (False,), (False, False))]
    check("the last list on a false view among seven: an honest party passes on %s of the coins after unlike replies to three parties and two falls, and on %s if the falls come first; control, with no test of MACs on %s" % tuple(n), n == [Fraction(f + 1, p), Fraction(1, p), 1])
    pts = list(range(2, M + 2))
    W = np.array(list(product(range(p), repeat=M - d - 1)))
    W = np.c_[W, np.zeros((len(W), d + 1), np.int64)]
    sets = list(combinations(range(M), M - f))
    ids = np.full((len(W), len(sets)), -1, np.int64)      # the system of each set on each word
    for a, J in enumerate(sets):
        ok = ((syndrome(J, d, pts, p) @ W.T) % p == 0).all(0)
        at = np.array([lag([pts[i] for i in J[:d + 1]], x, p) for x in pts[:d + 1]])
        ids[ok, a] = ((W[:, list(J[:d + 1])] @ at.T % p) @ p ** np.arange(d + 1))[ok]
    shapes = {tuple(-1 if v < 0 else sorted(set(r[r >= 0])).index(v) for v in r) for r in ids if (r >= 0).any()}
    one = max(max(r) + 1 for r in shapes)
    joint = max(len({(u, v) for u, v in zip(r, t) if u >= 0 and v >= 0}) for r in shapes for t in shapes)
    apart = max(len({(u, v) for u in r for v in t if u >= 0 and v >= 0}) for r in shapes for t in shapes)
    check("two wires among seven, each with up to %d systems: %d joint systems at most on one set of survivors; control, %d if the sets may differ" % (one, joint, apart), (one, joint, apart) == (3, 3, 9))
    V, L, rnd, got = np.array([[pow(x, k, p) for k in range(d + 1)] for x in pts]), np.array([lag(pts, a, p) for a in (0, 1)]), random.Random(1), [0, 0, 0, 0]
    for i in rnd.sample([i for i in range(len(W)) if len(set(ids[i][ids[i] >= 0])) == 3], 3):      # squares of a gate on false points; the victims follow what has shown
        for fit, at in ((True, 0), (False, 2)):
            choose, rule, seen = [J for J, x in zip(sets, ids[i]) if (x >= 0) == fit], {}, {}
            for co in product(range(p), repeat=d + 1):
                a = (V @ np.array(co) + W[i]) % p
                shown = tuple(L @ (a * a) % p)
                J = rule.setdefault(shown, rnd.choice(choose))
                val = tuple(sum(w * int(a[j]) for w, j in zip(lag([pts[k] for k in J[:d + 1]], t, p), J)) % p for t in (0, 1))
                seen.setdefault((shown, tuple(a[j] for j in range(M) if j not in J)), []).append(val)
            got[at] += sum(set(c) == {(u * c[0][0] % p, v * c[0][1] % p) for u in (1, -1) for v in (1, -1)} and len(c) == len(set(c)) for c in seen.values())
            got[at + 1] += len(seen)
    check("squares on points with three systems: signs are uniform and independent in %d of %d views; control, survivors that do not fit: in %d of %d" % tuple(got), got[0] == got[1] and got[2] < got[3] // 20)


if __name__ == "__main__":
    spans()
    counts()
    sys.exit(1 if bad else 0)
