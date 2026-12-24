#!/usr/bin/env python3
"""Opened sums on the key on small groups: classes, the figures that the proof reads, a brute force, noise that nobody holds, and prices (proofs/glaze-menu.md).
Run: python3 glaze_menu_sharing.py   (from code/calc/variants; needs numpy, scipy, mpmath and numba; about eight minutes)

Controls: with no sums the class returns the printed 2.400, the count returns the printed prices of row 44 (h = 0, on no class of this script), the least factors return Table 6 of the file on the key, and sums that are not null lower the hidden variance.
"""
from itertools import combinations, product

from scipy.linalg import orth

import group_keys_key as gk
from _glaze_menu_checks import *
from _glaze_menu_sharing import FORMS, STEPS, WBITS, Opened, Shape, null_space
from _group_keys import C

ROWS_ = [
    Menu(0, F65, 17, 25, 17, 127500, 30500, 60000, 14571, 221, 2159000000, 64, 0, 4410, 18, 15, 862, 0, TILT, 9, 44, 3, '17', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 18, 125000, 29500, 60000, 12049, 174, 1804000000, 64, 0, 3719, 16, 18, 918, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 19, 122500, 30000, 55000, 10559, 148, 1597000000, 64, 0, 3327, 15, 7, 904, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 21, 122500, 29000, 55000, 9095, 119, 1396000000, 64, 0, 2987, 14, 8, 944, 0, TILT, 9, 44, 2, '17', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 17, 127500, 31000, 55000, 14230, 217, 2111000000, 64, 0, 4308, 18, 14, 836, 0, TILT, 9, 44, 3, '17+kept', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 18, 122500, 29500, 60000, 11856, 170, 1777000000, 64, 0, 3658, 16, 10, 922, 0, TILT, 9, 44, 2, '17+kept', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 19, 120000, 29000, 60000, 10513, 147, 1591000000, 64, 0, 3313, 15, 11, 946, 0, TILT, 9, 44, 2, '17+kept', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 21, 120000, 28500, 55000, 8835, 116, 1360000000, 64, 0, 2902, 14, 7, 964, 0, TILT, 9, 44, 2, '17+kept', Opt(fail=0.002)),
    Menu(0, F87, 17, 25, 17, 102500, 25000, 50000, 5885, 89, 972000000, 64, 228, 1797, 11, 4, 1002, 0, LESS, 6, 44, 1, '17', Opt(fail=0.014)),
    Menu(0, F87, 17, 25, 17, 102500, 25000, 50000, 5820, 67, 964000000, 64, 228, 1778, 11, 4, 1002, 0, LESS, 6, 44, 1, '17+kept', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 17, 127500, 30500, 60000, 14594, 221, 2162000000, 64, 0, 4417, 18, 15, 862, 0, TILT, 9, 44, 3, 'mix+kept', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 18, 125000, 30000, 55000, 11299, 164, 1700000000, 64, 0, 3489, 16, 13, 900, 0, TILT, 9, 44, 2, 'mix+kept', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 19, 125000, 29500, 55000, 9725, 136, 1482000000, 64, 0, 3067, 15, 8, 922, 0, TILT, 9, 44, 2, 'mix+kept', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 21, 117500, 28500, 55000, 8255, 109, 1282000000, 64, 0, 2713, 14, 6, 966, 0, TILT, 9, 44, 1, 'mix+kept', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 17, 127500, 31000, 60000, 14658, 223, 2171000000, 64, 0, 4438, 18, 16, 830, 0, TILT, 9, 44, 4, 'mix', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 18, 125000, 29500, 60000, 11646, 169, 1748000000, 64, 0, 3594, 16, 16, 918, 0, TILT, 9, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 19, 125000, 29500, 55000, 10002, 140, 1520000000, 64, 0, 3153, 15, 10, 922, 0, TILT, 9, 44, 2, 'mix', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 21, 122500, 29000, 55000, 8382, 97, 1299000000, 64, 0, 2755, 14, 7, 944, 0, TILT, 9, 44, 1, 'mix', Opt(fail=0.002)),
    Menu(0, F65, 17, 25, 17, 127500, 31000, 60000, 14180, 215, 2104000000, 64, 0, 4293, 18, 14, 830, 0, TILT, 9, 44, 3, '17+three', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 17, 125000, 30500, 60000, 14500, 220, 2149000000, 64, 0, 4388, 18, 19, 868, 0, TILT, 9, 44, 4, '17+two', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 17, 127500, 30500, 60000, 14585, 219, 2161000000, 64, 0, 4415, 18, 15, 862, 0, TILT, 7, 44, 3, '17+kept', Opt(fail=0.014)),
    Menu(0, F65, 17, 25, 17, 127500, 30500, 60000, 14788, 224, 2190000000, 64, 0, 4483, 18, 16, 862, 0, TILT, 7, 44, 4, '17', Opt(fail=0.014)),
]


def factor(T, N, kinds, e, turns=3000):
    """The least factor as in group_keys_opened.py, where a draw with group H and label W counts f(|W meet x|) times for an honest set x that holds H."""
    k, m, s, orb = N - T, N - T + 1, T - 1, []
    for a, (g, w, _) in enumerate(kinds):
        for (hi, wi), hs, ws in product(((0, 0), (1, 0), (0, 1)), range(g + 1), range(w + 1)):
            o = (hi, hs, g - hi - hs, wi, ws, w - wi - ws)
            n = C(s, hs) * C(s - hs, ws) * C(k, o[2]) * C(k - o[2], o[5])
            orb += [(a, o, n)] if n and min(o) >= 0 else []
    kind, root, table = np.array([a for a, *_ in orb]), np.sqrt([float(n) for *_, n in orb]), np.array([o for _, o, _ in orb])
    xs = [(xi, xs_, m - xi - xs_) for xi in (0, 1) for xs_ in range(min(s, m - xi) + 1) if 0 <= m - xi - xs_ <= k]
    at = lambda o, f, xi, a, y: (o[0] <= xi) * C(a, o[1]) * C(y, o[2]) * sum(C(a - o[1], u) * C(s - a, o[4] - u) * C(y - o[2], v) * C(k - y, o[5] - v) * f[u + v + o[3] * xi] for u in range(o[4] + 1) for v in range(o[5] + 1))
    psi = np.array([[at(o, kinds[a][2], *x) for a, o, _ in orb] for x in xs], float) / root
    goal, own, rows = np.array([xi / (xi + a) for xi, a, _ in xs]), table[:, 0] == 1, np.array([x[0] == 1 for x in xs])
    A, cols = np.array([C(m, g) * sum(C(m - g, u) * C(N - m, w - u) * f[u] ** 2 for u in range(w + 1)) for g, w, f in kinds], float), []
    for a in range(len(kinds)):
        part = [np.prod([[float(C(x, y)) for x in table[kind == a, c]] for c, y in enumerate(p)], axis=0) * root[kind == a] for p in product(*[range(e + 1)] * 6) if sum(p) <= e and max(p[0], p[3]) < 2]
        basis = orth(np.array([v / np.linalg.norm(v) for v in part if v.any()]).T, 1e-11)
        cols.append(np.zeros((len(orb), basis.shape[1])))
        cols[-1][kind == a] = basis
    B = np.hstack(cols)
    U = orth((B @ null_space(psi @ B / np.linalg.norm(psi @ B, axis=1)[:, None], 1e-11))[~own], 1e-9)
    Po, K, g = psi[rows][:, own], psi[rows][:, ~own] @ U, goal[rows]
    Ms, Gs = [Po[:, kind[own] == a] @ Po[:, kind[own] == a].T / A[a] for a in range(len(kinds))], [U[kind[~own] == a].T @ U[kind[~own] == a] * A[a] for a in range(len(kinds))]
    eta, low, up = np.ones(len(kinds)) / len(kinds), 0, math.inf
    while up - low > 2e-5 * up or not low:
        HK = np.linalg.solve(sum(y / x for x, y in zip(eta, Gs)), K.T)
        M = sum(x * y for x, y in zip(eta, Ms)) + K @ HK
        d = np.sqrt(np.diag(M))
        lam = np.linalg.solve(M / np.outer(d, d), g / d) / d
        part = np.array([sqrt(max(eta[a] ** 2 * lam @ Ms[a] @ lam + HK @ lam @ Gs[a] @ HK @ lam, 0)) for a in range(len(kinds))])
        low, up, eta = max(low, (g @ lam) ** 2 / ((part / eta) ** 2).max()), min(up, g @ lam), np.maximum(part / part.sum(), 1e-9)
    return up


def whole(T, N, share, noise=0.0, bend=0.0):
    """On whole matrices: copies for all sets of up to m parties, N noises that nobody holds, and all null sums of degree one. It gives the largest variance of a rest at the best weights,
    and the least variance that the key keeps beside a coalition's draws, the opened sums and the key less the rests of each set."""
    m = N - T + 1
    Zs = [Z for z in range(1, m + 1) for Z in combinations(range(N), z)]
    dev = np.sqrt([C(m, len(Z)) / share[len(Z) - 1] for Z in Zs] + [(N - m) * N / m / noise if noise else 1.0] * N)
    psi = {x: np.array([set(Z) <= set(x) for Z in Zs] + [bool(noise) * (-(N - m) / m if j in x else 1) for j in range(N)], float) for x in combinations(range(N), m)}
    B = np.array([[len(Z) == z and j in Z for Z in Zs] + [0] * N for z in range(1, m + 1) for j in range(N)] + [[0] * len(Zs) + [bool(noise) and j == l for l in range(N)] for j in range(N)], float)
    U = null_space(np.array(list(psi.values())) @ B.T).T @ B
    U[0, 0] += bend
    rests = {}
    for S in combinations(range(N), T):
        for i in S:
            own = np.array([i in Z for Z in Zs] + [False] * N)
            xs = [x for x in psi if i in x]
            rule, goal = np.array([psi[x][own] for x in xs]), np.array([1 / len(set(x) & set(S)) for x in xs])
            lift, start = np.eye(len(own))[own].T, np.linalg.lstsq(rule, goal, rcond=None)[0]
            a = np.hstack([lift @ null_space(rule), U.T]) * dev[:, None]
            rests[S, i] = lift @ start * dev - a @ np.linalg.lstsq(a, lift @ start * dev, rcond=1e-10)[0]
    key = np.array([len(Z) == 1 for Z in Zs] + [False] * N) * dev / m
    kept = []
    for x in psi:
        view = [np.eye(len(dev))[n] for n, Z in enumerate(Zs) if not set(Z) <= set(x)] + list(U * dev) + [key - sum(rests[S, i] for i in S) for S in combinations(range(N), T)]
        Q = orth(np.array(view).T, 1e-9)
        kept.append(key @ key - (Q.T @ key) @ (Q.T @ key))
    return max(v @ v for v in rests.values()), min(kept)


def figures(k, fmt, rho):
    rs, unit = [w / 1000 for w in rho], 2 ** BITS * 2520 * math.lcm(*k.kappa.values())
    counts_, steps = [9] + [comb(9, z) * k.omega[z] for z in k.alpha], [[81 * NOISE * 4 ** GRID] + [k.steps(z, w) for z in k.alpha] for w in rs]
    draws = sum(c * (256 * fmt.l * 2.0 ** bits(p) + 256 * fmt.k * 2.0 ** bits(q) + 2.0 ** -118.1) for c, p, q in zip(counts_, *steps))
    exact, top = k.null(), 0
    for s in range(17, 26):
        w, (ts, terms), shape = k.weights(s), k.terms(s), Shape(k.h, s, k.form)
        exact = exact and all(t * sum(w[p] * col[a] for p, _, col in terms) == 1 for a, t in enumerate(ts)) and all((y * unit).denominator == 1 for y in w.values())
        top = max(top, *(sum(c * abs(w[p]) * unit * gk.most(k.steps(p[0], a)) for p, c, _ in terms) + 128 * shape.sets @ np.abs(np.array(list(k.whole(s, a).values()), float)) for a in rs))
    sums = max(sum(abs(x) * C(25 - d, z - d) * gk.most(k.steps(z, a)) for z, x in zip(range(d, k.h + 1), c)) for (d, _), c in zip(k.sums, k.c) for a in rs)
    return exact, max(float(k.budget(a)) for a in rs), min(min(y[1:]) for y in steps), log2(draws), log2(top), log2(sums)


if __name__ == "__main__":
    bad = []
    def check(ok, text): print(("ok   " if ok else "FAIL ") + text, flush=True); bad.extend([] if ok else [text])
    none, held = Opened(9, "17", "none"), [(g, 0, (1,)) for g in range(1, 10)]
    least_ = [factor(17, 25, held, e) for e in (1, 2, 3)]
    check(none.alpha == stored(9, "17").alpha and abs(none.variance(17) - 2.400) < 0.001 and all(abs(x - y) < 0.001 for x, y in zip(least_, (2.352, 2.329, 2.316))),
          "controls: with no sums %.4f (printed 2.400); least factors at the degrees 1, 2, 3: %.3f, %.3f, %.3f (printed 2.352, 2.329, 2.316)" % (none.variance(17), *least_))
    x = cells_of(lift(next(r for r in sized.ROWS if r.no == 44)), first=(22,), later=(7.5,), sure=())
    check([show(y).split(" (")[0] for y in x["again"] + x["often"]] == ["485; 317", "449; 235"], "control: row 44 gives %s and %s (printed 485; 317 and 449; 235)" % (show(x["again"][0]), show(x["often"][0])))
    print("1. Classes: h, tuning, form | variance of a rest at 17 to 25; what the bytes add at 17 | sums sent, received, stored; kB on 65 and on 87 | on 65, then on 87: budget, least squared steps, log2 of draws, of a weighted sum, of a sum U")
    for h, tune, form in [(9, t, f) for t in ("17", "mix") for f in ("none", "one", "two", "kept", "three")] + [(h, t, "kept") for h in (7, 6) for t in ("17", "mix")] + [(5, "17", "kept")]:
        k = Opened(h, tune, form)
        x = [figures(k, *y) for y in ((F65, TILT), (F87, LESS))] if form != "none" else []
        check(all(y[0] and y[1] <= 1 and y[2] > 1800 and y[3] <= -71.5 and y[4] < 63 and y[5] < 63 for y in x), "%d, %s, %s | %s; %.4f | %.0f, %d, %d; %s | %s" % (
            h, tune, form, ", ".join("%.3f" % k.variance(s) for s in range(17, 26)), k.variance(17) - k.variance(17, cut=False), *k.vectors(),
            "; ".join(", ".join("%.0f" % (v * n / 1e3) for v in k.vectors()) for n in (2816, 3840)), "; ".join("%.5f, %d, %.1f, %.1f, %.1f" % (*y[1:3], *map(rise, y[3:])) for y in x)))
    for h, tune in ((9, "17"), (9, "mix"), (6, "17"), (6, "mix")):
        k = Opened(h, tune, "kept")
        print("   kept, %d, %s: alpha %s; c %s" % (h, tune, k.data["alpha"], k.c))
    print("   Steps and weights in integers at (5.141, 1.702). A triple is: P holds the signer, other signers in P, absent parties in P")
    listed = {"17": {17: 2332, 18: 1378, 19: 988, 20: 763, 21: 616, 23: 440, 25: 340}, "mix": {17: 2407, 18: 1294, 19: 886, 20: 667, 21: 530, 23: 371, 25: 284}}  # v in the output of glaze_menu_join.py
    for tune, vs in listed.items():
        k = Opened(9, tune, "kept")
        print("   9, %s: steps by kind, first part %s; second part %s" % (tune, *([k.step(v, a) for v in range(4)] for a in (5.141, 1.702))))
        for s, v in vs.items():
            x, (a, b) = [k.exact(s, y) for y in (5.141, 1.702)], (k.whole(s, y) for y in (5.141, 1.702))
            check(all(int(1000 * y) == v for y in x), "9, %s, %d sign: variances %.6f, %.6f; v %d | %s" % (tune, s, *x, v, "; ".join("%d (%d, %d, %d): %d, %d" % (t[0] + 1, *t[1:], a[t], b[t]) for t in a)))
    four = [Opened(h, t, "kept") for h, t in ((9, "17"), (9, "mix"), (7, "17"), (7, "mix"), (6, "17"), (6, "mix"), (5, "17"))]
    most = [max(k.moved(s, 5.141) for k in ks for s in range(17, 26)) for ks in (four[:2], four)]
    check(128 * most[1] < 2 ** 18.4, "the term on a list in D times an entry of a rest, at bytes of -128: under 2^%.1f on nines and 2^%.1f on all classes with four kinds; a move from the true list under 2^%.1f and 2^%.1f" % tuple(rise(log2(n * y)) for n in (128, 255) for y in most))
    print("   a byte is cut with chance 2^%.0f for a coefficient, for normal sums" % log2(2 * stats.norm.sf(127.5 / STEPS)))
    print("2. Whole matrices: T of N | largest rest, least hidden variance: held draws; with noise that nobody holds; control, one sum that is not null")
    for T, N, a, b, c in ((3, 5, (0.3, 0.4, 0.3), (0.22, 0.34, 0.29), 0.15), (4, 6, (0.3, 0.4, 0.3), (0.22, 0.34, 0.29), 0.15), (4, 7, (0.27, 0.28, 0.24, 0.21), (0.18, 0.2, 0.27, 0.2), 0.15)):
        x, y, z = whole(T, N, a), whole(T, N, b, c), whole(T, N, a, bend=0.3)
        check(abs(x[1] - 1) < 1e-6 and abs(y[1] - 1) < 1e-6 and y[0] < x[0] and z[1] < 0.9, "%d of %d | %.3f, %.3f; %.3f, %.3f; %.3f" % (T, N, *x, *y, abs(z[1])))
    signed, plain = [(0, 1, (1, -16 / 9))], [(0, 1, (1, 0))]
    more = [factor(17, 25, held + signed, e) for e in (1, 2, 3)], factor(7, 10, held[:4], 4), factor(7, 10, held[:4] + [(0, 1, (1, -1.5))], 4), factor(17, 25, held + plain, 1), factor(17, 25, held + [(g, 1, (1, -x)) for g in (1, 2) for x in (1, 2, 4)], 2)
    check(more[0][0] < 2.29 and abs(more[2] - 1.671) < 0.001 and abs(more[3] - least_[0]) < 1e-3 and abs(more[4] - least_[1]) < 1e-3,
          "3. With 25 noises that nobody holds, under signed labels: %.3f, %.3f, %.3f at the degrees 1, 2, 3; 7 of 10 at all degrees: %.3f held, %.3f with them (best sharing 1.671); unsigned labels %.3f; signed labels on held draws, degree 2: %.3f" % (*more[0], *more[1:]))
    print("4. Rows | first signature where pools repeat, within 16; 18; 22; 26 rounds | a set that signs often, within 7.5; 10 | loss in bits; conditions that fail")
    for r in ROWS_:
        x, y = cells_of(r, sure=()), conditions(r, nodes=False)
        check(not y["fails"], "%s, %s, B %.4f, level %.3f | %s | %s | %.3f %s" % (r.name, r.tune, r.big_b, r.level / 1000, "; ".join(map(show, x["again"])), "; ".join(map(show, x["often"])), y["loss"], y["fails"] or ""))
    r = next(y for y in ROWS_ if y.tune == "17+kept" and y.signers == 17 and y.fmt == F65 and y.h == 9)
    for f in (2.263, 2.21):
        y = blocked(settle(lift(r, rest=f / r.rest)))
        x = cells_of(y, first=(22, 26), later=(7.5,), sure=())
        print("   at the factor %.3f, on the widths of the row for 17: %s | %s" % (f, "; ".join(map(show, x["again"])), show(x["often"][0])))
    sys.exit(1 if bad else 0)
