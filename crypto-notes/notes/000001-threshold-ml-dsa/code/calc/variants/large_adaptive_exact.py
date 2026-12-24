"""Small exact cases for proofs/seed-engine-large-adaptive.md: the choice of survivors, and what a view reads under falls.

Run:  python3 large_adaptive_exact.py        (about two minutes)

Part 1 counts all coins over a small field. Part 2 writes each value of a small engine as an affine form in all streams, modulo 11.
One factor of each product is fixed at its value in a sampled run. A view hides a value if the streams can move it while the view and the fixed factors stay.
The key is tested in runs with the signer. A right factor is tested up to the last list, in runs with no signer.
"""
import random
import sys
from itertools import combinations, product

import numpy as np

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def lag(xs, at, p):
    """Weights that carry values at xs to the point at."""
    out = []
    for i, x in enumerate(xs):
        a = b = 1
        for k, y in enumerate(xs):
            if k != i:
                a, b = a * (at - y) % p, b * (x - y) % p
        out.append(a * pow(b, -1, p) % p)
    return out


def syndrome(J, d, pts, p):
    """Rows that vanish on the points of J exactly if these fit degree d."""
    S = np.zeros((len(J) - d - 1, len(pts)), np.int64)
    for r, j in enumerate(J[d + 1:]):
        S[r, list(J[:d + 1])] = lag([pts[i] for i in J[:d + 1]], pts[j], p)
        S[r, j] = p - 1
    return S


def systems(word, M, f, d, pts, p):
    """The polynomials of degree d that meet the word in M - f points or more, each by its values at all points."""
    out = set()
    for J in combinations(range(M), M - f):
        if not (syndrome(J, d, pts, p) @ word % p).any():
            out.add(tuple(sum(w * int(word[j]) for w, j in zip(lag([pts[i] for i in J[:d + 1]], x, p), J)) % p for x in [0, 1] + list(pts)))
    return out


def part1():
    print("1. The choice of survivors")
    p, rng = 101, np.random.default_rng(1)
    grid = np.array(np.meshgrid(*[np.arange(p)] * 3)).reshape(3, -1)
    for M, f, d in ((7, 2, 3), (9, 3, 4), (10, 3, 4)):
        pts, sets = list(range(2, M + 2)), list(combinations(range(M), M - f))
        share = []
        for E in (rng.integers(0, p, (4, M)), np.r_[np.zeros((1, M), np.int64), rng.integers(1, p, (3, M)) * (np.arange(M) <= f)]):      # the blind and three wires
            hit, fixed = np.zeros(grid.shape[1], bool), 0
            for J in sets:
                s = syndrome(J, d, pts, p) @ E.T % p
                if s[:, 1:].any():
                    ok = ((s[:, 1:] @ grid + s[:, :1]) % p == 0).all(0)
                    hit, fixed = hit | ok, max(fixed, ok.mean())
            share.append((hit.mean() * p, fixed * p))
        n0, slack = len(sets), M - f - d - 1
        line = "test of form, %d parties, f = %d, degree %d, %d sets, %d spare points: passes on %.2f / p of the coins on random errors and %.2f / p on errors at f + 1 parties; for a fixed set %.2f / p at most" % (M, f, d, n0, slack, share[0][0], share[1][0], max(share[0][1], share[1][1]))
        check(line, max(x[0] for x in share) <= n0 and max(x[1] for x in share) <= 1.001 and (share[0][0] > 0.6 * n0 if slack == 1 else share[0][0] < 2) and share[1][0] > f)
    pts, rnd = list(range(2, 12)), random.Random(5)      # three sets of six on which the blind and one wire fit; each further party gives a coin
    free = solve_kernel(np.r_[tuple(syndrome(K, 4, pts, p) for K in ((0, 1, 2, 3, 4, 5), (0, 1, 6, 7, 8, 9), (2, 3, 4, 6, 7, 8)))], p)
    e0, e1 = (sum(rnd.randrange(p) * k for k in free) % p for _ in range(2))
    S = [syndrome(J, 4, pts, p) for J in combinations(range(10), 7)]
    n = sum(any((s @ e1 % p).any() and not (s @ (e0 + a * e1) % p).any() for s in S) for a in range(p))
    check("the same among 10: a better attack passes on %d coins of p, and the bound by subsets is 35" % n, 9 < n <= 35)
    def most(M, f, d, p):
        """The largest number of systems on one wire, over all cosets of the code, with a word that has it."""
        pts = list(range(2, M + 2))
        W = np.array(list(product(range(p), repeat=M - d - 1)))
        W = np.c_[W, np.zeros((len(W), d + 1), np.int64)]
        fits = sum(((syndrome(J, d, pts, p) @ W.T) % p == 0).all(0).astype(int) for J in combinations(range(M), M - f))
        best = max(W[fits > 1], key=lambda w: len(systems(w, M, f, d, pts, p)))
        return systems(best, M, f, d, pts, p)
    got = most(7, 2, 3, 11)
    check("systems on one packed wire among 7, f = 2: %d at most over all cosets, and the bound is 3; their values in slot 1: %s" % (len(got), sorted(x[0] for x in got)), 1 < len(got) <= 3 and len({x[0] for x in got}) > 1)
    one = [len(most(m, 2, 2, 11)) for m in (7, 6)]
    check("systems on one single wire: %d among 3f + 1; control, %d among 3f" % tuple(one), one[0] == 1 and one[1] > 1)
    p, pts, rnd, sets = 101, list(range(2, 9)), random.Random(3), ((0, 1, 2, 3, 4), (0, 1, 2, 5, 6))
    free = solve_kernel(np.r_[tuple(syndrome(J, 3, pts, p) for J in sets)], p)
    words = [sum(rnd.randrange(p) * k for k in free) % p for _ in range(2)]      # two wires that fit on both sets
    vals = np.array([[sum(a * int(w[j]) for a, j in zip(lag([pts[i] for i in J[:4]], 0, p), J)) % p for w in words] for J in sets])
    err, coins = (vals - vals[0] - [1, 7]) % p, np.array(np.meshgrid(np.arange(p), np.arange(p))).reshape(2, -1)      # replies that are false for both systems
    lucky = err @ coins % p == 0
    check("weights on two false rows, two systems: lucky on %.2f / p of the coins if the system is chosen after them, and on %.2f / p if the list of the test of form has named it" % (lucky.any(0).mean() * p, lucky[0].mean() * p),
          err.any(1).all() and lucky.any(0).mean() * p > 1.9 and lucky[0].mean() * p < 1.001)
    f, p, wins = 2, 11, [0, 0]
    for mu in product(range(p), repeat=f + 1):      # the last list: f + 1 parties get replies of their own and list, and f of them fall
        wins[0] += any((mu[0] + e) % p == 0 for e in range(f + 1))
        wins[1] += mu[0] % p == 0
    check("the last list on a false view: passes with %d / 11 under falls, against %d / 11 if all hold one reply" % (wins[0] // p ** f, wins[1] // p ** f), wins == [(f + 1) * p ** f, p ** f])


def echelon(A, p):
    A, r, piv = A.copy() % p, 0, []
    for c in range(A.shape[1]):
        k = np.flatnonzero(A[r:, c])
        if len(k):
            A[[r, r + k[0]]] = A[[r + k[0], r]]
            A[r] = A[r] * pow(int(A[r, c]), -1, p) % p
            rows = np.flatnonzero(A[:, c])
            rows = rows[rows != r]
            A[rows] = (A[rows] - np.outer(A[rows, c], A[r])) % p
            piv.append(c)
            r += 1
            if r == len(A):
                break
    return A[:r], piv


def solve_kernel(A, p):
    R, piv = echelon(A, p)
    out = []
    for c in range(A.shape[1]):
        if c not in piv:
            v = np.zeros(A.shape[1], np.int64)
            v[c] = 1
            v[piv] = -R[:, c] % p
            out.append(v)
    return out


P, NV, NEVER = 11, 420, 99


class Engine:
    """M parties, two slots. fall[j] is the round before which j falls, last[j] the last round that it sends while it stands, lie[name] the moves of the coordinator.
    A wire has two layers: the points that the parties hold, and those that the coordinator uses for a party that has fallen."""

    def __init__(s, M, f, seed, fall, last=None, lie=None, drop=()):
        s.M, s.f, s.d, s.fall, s.last, s.lie, s.drop = M, f, f + 1, fall, last or {}, lie or {}, drop
        s.pts, s.n, s.rnd = list(range(2, M + 2)), 1, random.Random(seed)
        s.val = np.array([1] + [s.rnd.randrange(P) for _ in range(NV - 1)])
        s.view, s.fixed, s.tested = [], [], []
        s.L = np.array([lag(s.pts, a, P) for a in (0, 1)])
        s.mix = np.c_[np.eye(M - f, dtype=np.int64), [[pow(i - (M - f + j), -1, P) for j in range(f)] for i in range(M - f)]]

    def var(s, *owners):
        v = np.zeros(NV, np.int64)
        v[s.n], s.n = 1, s.n + 1
        if any(s.fall.get(j, NEVER) < NEVER for j in owners):
            s.view.append(v)
        return v

    def const(s, c): return np.eye(1, NV, dtype=np.int64)[0] * (c % P)
    def ev(s, x): return x @ s.val % P
    def down(s, j, r): return s.fall.get(j, NEVER) <= r
    def sent(s, j, r): return s.down(j, r) or s.last.get(j, NEVER) >= r      # the coordinator has this message by round r
    def ever(s, j, r): return s.fall.get(j, NEVER) < NEVER or s.last.get(j, NEVER) >= r
    def honest(s, r): return [j for j in range(s.M) if not s.down(j, r)]
    def all_in(s, r, at): return all(s.last.get(j, NEVER) >= r for j in s.honest(at))

    def through(s, slots, who):
        xs = [0, 1][:slots] + [s.pts[j] for j in who]
        return np.array([lag(xs, x, P) for x in s.pts]).T      # values at slots and parties -> all points

    def code(s, kind):
        M, f, T2, T1 = s.M, s.f, s.through(2, range(s.f)), s.through(1, range(s.f))
        if kind == "bundle":      # columns: the wire, then the cover
            return np.r_[np.c_[s.L.T @ T2[:2] % P, np.eye(M, dtype=np.int64)], np.c_[T2[2:], np.zeros((f, M), np.int64)]]
        return {"packed": T2, "single": T1, "equal": np.r_[[T2[0] + T2[1]], T2[2:]] % P, "zero": s.through(2, range(M - 2))[2:]}[kind]

    def draw(s, kind):
        """One word from each dealer on streams of pair keys, mixed into M - f drafts and corrections."""
        G, out = s.code(kind), []
        who = np.arange(G.shape[1]) % s.M
        for p in range(s.M):
            order = np.argsort(who == p, kind="stable")
            R, piv = echelon(G[:, order], P)
            S, info = R[:, np.argsort(order)], order[piv]
            st = np.array([s.var(p, who[c]) if who[c] != p or c in info else s.const(0) for c in range(G.shape[1])])
            word = S.T @ st[info] % P
            st[who == p] = word[who == p]
            s.view.extend(((st - word) % P)[c] for c in range(G.shape[1]) if who[c] != p and c not in info)
            out.append((st, (st - word) % P))
        return [tuple(np.einsum("p,pcv->cv", row, np.array([x[i] for x in out])).reshape(-1, s.M, NV) % P for i in (0, 1)) for row in s.mix]

    def hand(s, name, draft, corr, add=None, single=False, tested=True):
        n = 1 if single else 2
        T = s.through(n, range(s.f))
        cut = (T.T @ np.r_[np.zeros((n, NV), np.int64) if add is None else add, corr[:s.f]] - corr) % P
        move = np.array(s.lie.get(name, [0] * s.M)) * (np.arange(s.M) >= s.f)      # the first f parties get no slice
        off = np.array(s.lie.get("off " + name, [0] * s.M)) * [j >= s.f and j in s.fall for j in range(s.M)]      # false points at parties that fall
        x = np.array([draft + cut + np.outer(move + off * held, s.const(1)) for held in (1, 0)]) % P
        s.tested += [x] * tested + [x * np.array(s.pts)[:, None] % P] * (tested and single)
        return x

    def at(s, x, r): return np.array([x[int(s.down(j, r)), j] for j in range(s.M)])

    def fix(s, x):
        s.fixed.extend(x[0])

    def dealt(s, slots):
        """A lasting wire from a dealer. A fall shows one point."""
        x = s.through(2, range(s.f)).T @ np.r_[slots, [s.var() for _ in range(s.f)]] % P
        s.view.extend(x[j] for j in s.fall)
        return np.array([x, x])

    def elements(s, msg, r):
        msg = s.at(msg, r)
        s.view.extend(msg[j] for j in range(s.M) if s.ever(j, r))
        return np.array([msg[j] if s.sent(j, r) else s.const(s.rnd.randrange(P)) for j in range(s.M)])

    def padded(s, terms, r, shift=0):
        """A sum under pads shows when it closes, by a send or by a fall. Before that the coordinator can only name a number."""
        terms = s.at(terms, r)
        if all(s.ever(j, r) for j in range(len(terms))):
            s.view.append((terms.sum(0) + shift) % P)
        return (terms.sum(0) + shift) % P if all(s.sent(j, r) for j in range(len(terms))) else s.const(s.rnd.randrange(P))

    def slots(s, x, J, deg):
        return np.array([lag([s.pts[j] for j in J[:deg + 1]], a, P) for a in (0, 1)]) @ x[0][J[:deg + 1]] % P

    def fits(s, J): return not any((syndrome(tuple(J), s.d, s.pts, P) @ s.ev(x[0]) % P).any() for x in s.tested)

    def hides(s, target):
        R, piv = echelon(np.array(s.view + s.fixed)[:, 1:s.n], P)
        t = np.array(target)[:, 1:s.n]
        return len(echelon((t - t[:, piv] @ R) % P, P)[0]) == len(t)

    def shows(s, x):
        R, piv = echelon(np.array(s.view)[:, 1:s.n], P)
        return not ((x[1:s.n] - x[1:s.n][piv] @ R) % P).any()


def batch(s, side, real=False, shift=True):
    """A gate g = x r by elements, u = <key, g> by values, the check with one level, and on side Y a signer on the outputs. side: the factors that are fixed."""
    M, L, one = s.M, s.L, s.const(1)
    key = s.var()
    ke, kt = s.dealt([key, key]), s.dealt([key, 2 * key])
    pk, pk2, sg, bd, eq, z0 = s.draw("packed"), s.draw("packed"), s.draw("single"), s.draw("bundle")[0], s.draw("equal")[0], s.draw("zero")[0]
    pk = pk + pk2 + (s.draw("packed") if len(pk) < 5 else [])
    names = ["x", "r", "x0", "y0", "m0", "m1", "m2", "m3", "mu"]
    w = {n: s.hand(n, a[0], c[0]) for n, (a, c) in zip(names, pk)}
    by, beta = s.hand("by", pk[9][0][0], pk[9][1][0], tested=False), s.hand("beta", eq[0][0], eq[1][0])
    star, rho = (s.hand(n, sg[i][0][0], sg[i][1][0], single=True) for i, n in enumerate(("star", "rho")))
    mul = lambda a, b: (s.ev(b)[..., None] * a if side == "Y" else s.ev(a)[..., None] * b) % P      # a is a left factor, b a right one
    out = dict(key=[key], r=s.slots(w["r"], s.honest(NEVER - 1), s.d), state="stops")
    msg = s.elements((mul(w["x"], w["r"]) - bd[0][0 if "cover" in s.drop else 1]) % P, 2)
    g = s.hand("g", bd[0][0], bd[1][0], (L @ (msg + bd[1][0 if "cover" in s.drop else 1]) + np.outer(s.lie.get("sum g", [0, 0]), one)) % P)
    for x in ((w["r"], g, w["y0"], beta) if side == "Y" else (w["x"], ke, w["x0"], beta)):
        s.fix(x)
    if not s.all_in(2, 3):
        return out      # the first echo
    e = s.padded((L.sum(0)[:, None] * mul(ke, g) - L[0][:, None] * sg[2][0][0]) % P, 3)
    u = s.hand("u", sg[2][0][0], sg[2][1][0], [(e + L[0] @ sg[2][1][0] + s.lie.get("sum u", 0) * one) % P], True)
    om = [s.rnd.randrange(1, P) for _ in range(4)]
    lin = np.array([-om[0] * g - om[2] * u + om[3] * beta, -om[1] * g - om[3] * beta]) % P      # by slot
    zero, ones = np.zeros((2, M, NV), np.int64), np.tile(one, (2, M, 1))
    X = np.array([[om[0] * w["x"], om[1] * w["x"]], [om[2] * ke] * 2, lin * (side == "Y"), [w["x0"] * ("x0" not in s.drop)] * 2, [zero] * 2]) % P
    Y = np.array([w["r"], g, ones, zero, w["y0"] * ("y0" not in s.drop)])
    Z0 = -lin * (side == "X") % P
    ext = lambda V, at: np.tensordot(lag(range(5), at, P), V, 1) % P
    kept = []
    for m in range(1, 9):
        mask, slot = w["m%d" % ((m - 1) // 2)], (m - 1) % 2
        e = s.padded((mul(np.einsum("sj,sljv->ljv", L, ext(X, m)) % P, ext(Y, m)) - L[slot][:, None] * mask) % P, 5)
        kept.append(np.array([mask * (slot == t) + (t == 0) * (e + (m == 1) * s.lie.get("level", 0) * one) for t in (0, 1)]) % P)
    zeta = 9 + s.rnd.randrange(2)
    X, Y, Z = ext(X, zeta), ext(Y, zeta), np.tensordot(lag(range(9), zeta, P), np.array([Z0 - sum(kept[:4])] + kept), 1) % P
    if not s.all_in(5, 6):
        return out      # the second echo
    s.elements((by * ("by" not in s.drop) + sum(s.rnd.randrange(P) * x for x in s.tested)) % P, 6)
    y = (L @ (s.elements((Y - z0[0][0]) % P, 6) + z0[1][0]) + np.outer(s.lie.get("open", [0, 0]), one)) % P
    J = s.honest(7)
    if not (s.all_in(6, 7) and s.fits(J)):
        return out      # the test of form
    val = lambda x, t: s.slots(x, J, s.d)[t]
    D = sum(mul(val(X[t], t), val(Y, t)) - val(Z[t], t) for t in (0, 1)) % P
    true = s.ev(D) == 0 and all(s.ev(val(Y, t) - y[t]) == 0 for t in (0, 1))
    if real:
        s.padded((s.ev(beta)[..., None] * sum(L[t][:, None] * (s.ev(y[t]) * X[t] - Z[t]) for t in (0, 1)) - L[0][:, None] * star) % P, 7)
    elif all(s.ever(j, 7) for j in range(M)):
        s.view.append((s.var() * (not true) - val(star, 0)) % P)
    s.elements(star, 8)
    out.update(state="true" if true else "false", D=D)
    if true and s.all_in(8, 9) and side == "Y":
        c = s.rnd.randrange(1, P)
        for t in (0, 1):      # Commit, with the shift of the last game
            s.padded(L[t][:, None] * (g - w["mu"]) % P, 9, -c * (t + 1) * key * shift)
        s.elements((u + rho) % P, 10)
        s.elements((w["mu"] + c * kt) % P, 11)
        out["state"] = "signs"
    return out


def scenes(M, f, count, seed):
    """Falls at each round, a party that lags, false points at parties that fall and at others, false replies."""
    rnd, wires = random.Random(seed), ["x", "r", "x0", "y0", "m0", "m3", "mu", "by", "beta", "star", "rho", "g", "u"]
    for i in range(count):
        fall = {j: rnd.randrange(1, 13) for j in rnd.sample(range(M), f if i % 4 else rnd.randrange(f + 1))}
        last, lie, kind = {}, {}, i % 6
        if kind == 1:
            last = {rnd.randrange(M): rnd.randrange(1, 11)}
        if kind == 2:      # false points on wires that no product reads, and falls just after the list of the test
            fall = {j: 7 for j in rnd.sample(range(f, M), f)}
            lie = {"off " + n: [rnd.randrange(P) for _ in range(M)] for n in ("mu", "rho", "star", "by")}
        if kind == 3:
            lie = {"off " + n: [rnd.randrange(P) for _ in range(M)] for n in rnd.sample(wires, 4)}
        if kind == 4:
            lie = {n: [rnd.randrange(P) for _ in range(M)] for n in rnd.sample(wires, 2)}
        if kind == 5:
            lie = rnd.choice([{"sum g": [1, 0]}, {"sum u": 3}, {"level": 2}, {"open": [0, 4]}, {"open": [1, 1], "sum g": [0, 2]}])
        yield fall, last, lie


def part2():
    print("2. What a view reads under falls")
    for M, f, count in ((5, 1, 72), (7, 2, 48)):
        for real in (False, True):
            good, states = [0, 0, 0, 0], {}
            for i, (fall, last, lie) in enumerate(scenes(M, f, count, M)):
                a, b = Engine(M, f, i, fall, last, lie), Engine(M, f, i, fall, last, lie)
                x, y = batch(a, "Y", real), batch(b, "X", real)
                states[x["state"]] = states.get(x["state"], 0) + 1
                good[0] += a.hides(x["key"])
                good[1] += b.hides(y["r"])
                good[2] += "D" in x
                good[3] += "D" in x and a.shows(x["D"]) and b.shows(y["D"])
            check("%d parties, f = %d, %s: the key hides in %d and a right factor, up to the last list and with no signer, in %d of %d runs %s; the last error follows from the view in %d of %d"
                  % (M, f, "the real Blind" if real else "the blinded error drawn afresh", good[0], good[1], count, dict(sorted(states.items())), good[3], good[2]),
                  good[0] == good[1] == count and good[2] == good[3] > count // 3 and states.get("signs", 0) > count // 6)
    def hidden(side, what, fall, lie=None, drop=(), **k):
        n = 0
        for i in range(6):
            s = Engine(5, 1, i, fall, None, lie, drop)
            n += s.hides(batch(s, side, **k)[what])
        return n
    for name, n in (("two falls at f = 1", hidden("Y", "key", {1: 12, 3: 12})), ("no shift at Commit", hidden("Y", "key", {2: 12}, shift=False)), ("a gate under its mask alone", hidden("X", "r", {2: 12}, drop=("cover",))),
                    ("no y0", hidden("X", "r", {2: 12}, drop=("y0",)))):
        check("control, %s: hidden in %d of 6 runs" % (name, n), n == 0)
    n = [hidden("Y", "key", {2: 12}, {"open": [1, 0]}, drop, real=True) for drop in ((), ("x0",))]
    check("a false Open and the real Blind: the key hides in %d of 6 runs; control, with no x0 in %d, where the blind or a weight is 0 modulo 11" % tuple(n), n[0] == 6 and n[1] <= 2)


def image(forms, n):
    """The affine set that these forms take: a basis of its directions and one reduced point."""
    A = np.array(forms)[:, :n]
    R, piv = echelon(A[:, 1:].T, P)
    return R.tobytes(), ((A[:, 0] - A[:, 0][piv] @ R) % P).tobytes()


def keygen(M, f, seed, fall, planted, decode=True):
    """Two drawn single wires, false points at parties that fall later, and t = s1 + 2 s2 from all parties. Gives the set of pairs of a view and a key."""
    rnd = random.Random(seed)
    s = Engine(M, f, seed, fall, None, {"off " + n: [rnd.randrange(1, P) for _ in range(M)] for n in "ab"})
    sg = s.draw("single")
    a, b = (s.hand(n, sg[i][0][0], sg[i][1][0], single=True) for i, n in enumerate("ab"))
    J, H, t = s.honest(NEVER - 1), s.honest(3), (a + 2 * b) % P
    key = [s.slots(x, J, f)[0] for x in (a, b)]
    if planted:      # the game sees the points of the parties that stand at the closing, and no later fall
        base = next(list(K) for K in combinations(H, M - f) if not (syndrome(K, f, s.pts, P) @ s.ev(t[0]) % P).any()) if decode else H[::-1]
        key = [s.var(), s.var()]
        s.padded(s.L[0][:, None] * t % P, 3, key[0] + 2 * key[1] - s.slots(t, base, f)[0])
    else:
        s.padded(s.L[0][:, None] * t % P, 3)
        s.var(), s.var()
    return image(s.view + key, s.n)


def part3():
    print("3. The public key is planted on the wire that survives")
    cases = [(M, f, i, dict(zip(v, r))) for M, f in ((5, 1), (7, 2)) for i, v in enumerate(combinations(range(M), f)) for r in product((1, 3, 4), repeat=f)]
    same = sum(keygen(*c, False) == keygen(*c, True) for c in cases)
    check("view and key have one distribution on the tables and with a planted key in %d of %d cases, %d of them with a late fall at a false point" % (same, len(cases), sum(any(r == 4 and j >= c[1] for j, r in c[3].items()) for c in cases)), same == len(cases))
    late = [c for c in cases if any(r == 4 and j >= c[0] - c[1] - 1 for j, r in c[3].items())]
    same = sum(keygen(*c, False) == keygen(*c, True, False) for c in late)
    check("control, the shift read from the last f + 1 points: equal in %d of %d cases with a late fall among them" % (same, len(late)), same < len(late) // 5)


if __name__ == "__main__":
    part1()
    part2()
    part3()
    sys.exit(1 if bad else 0)
