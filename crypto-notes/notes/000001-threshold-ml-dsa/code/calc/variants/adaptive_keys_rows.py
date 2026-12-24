"""The figures of proofs/pingo-adaptive-keys.md on all rows.

Run: python3 adaptive_keys_rows.py   (a few seconds)

1. Ramp: the variance of the hidden sum after k falls, the variance u and the weight ell of each increment, the least variance
   V at which the sum of the new pieces is drawn, the spare variance beside tau^2, Lambda_emb, Lambda_K and the work.
   Controls: whole matrices give the same variances and one weight for all new pieces, in random orders of falls; with one
   group left out they depend on the order; at k = f and for the static count the printed figures of the keys file return.
2. All rows: viable names for R0 = 1, 3 and 1,024, encapsulations, sets of at most f parties, blocks with open images and the
   largest share of sets of f parties inside one block.
"""
import sys
from math import log2, pi

from _shared_keys import *

TAU, failed = 16, []
need = lambda ok, what: failed.extend([] if ok else [what])
log_theta = lambda x: 1 - 2 * pi**2 * float(x) / log(2)  # log2 of the first term of theta(x)


def stage(n, active, k, part):
    """The variance of the hidden sum given all estimates after k falls, and the weight of an estimate in its centre."""
    g, (s, v, z, _) = n - active + 1, RAMP[n, active]
    v, z = steps(v)[part], steps(z)[part]
    var = 1 / (Fraction(1, comb(n - k, g) * v) + Fraction(comb(g, s)**2, comb(n - k, s) * z))
    return var, var * comb(g, s) / (comb(n - k, s) * z)


def whole(n, active, order, drop=False):
    """The same variances and the weights of the new pieces in each increment, from matrices over all pieces and groups."""
    g, (s, v, z, _) = n - active + 1, RAMP[n, active]
    v, z, out, before = float(steps(v)[1]), float(steps(z)[1]), [], None
    held, groups = list(map(set, combinations(range(n), g))), list(map(set, combinations(range(n), s)))[int(drop):]
    P = np.array([[a <= b for b in held] for a in groups], float)
    for k in range(len(order) + 1):
        hid = np.array([not b & set(order[:k]) for b in held])
        theta = np.eye(hid.sum()) / v + P[:, hid].T @ P[:, hid] / z
        gain = np.linalg.solve(theta, np.ones(hid.sum())) @ P[:, hid].T / z  # the centre is gain times the bare estimates
        new = None if before is None else 1 - gain @ P[:, before & ~hid]
        out.append((np.linalg.solve(theta, np.ones(hid.sum())).sum(), new))
        before = hid
    return out


if __name__ == "__main__":
    rng = np.random.default_rng(1)
    print("1. active of N, f | deviation of the hidden sum in part 2 after 0 .. f falls, steps | ell at falls 1 .. f | least V | spare; tau^2 | log2 Lambda_emb; Lambda_K | log2 work")
    for kind, _, n, f, a, *_ in ROWS[:10]:
        g, s = n - a + 1, RAMP[n, a][0]
        var = [[stage(n, a, k, p)[0] for k in range(f + 1)] for p in (0, 1)]
        ell = [[1 - stage(n, a, k, p)[1] * comb(g - 1, s) for k in range(1, f + 1)] for p in (0, 1)]
        V = min((x - y) * (y - var[p][f] + TAU) / (l * l * (x - var[p][f] + TAU)) for p in (0, 1) for x, y, l in zip(var[p], var[p][1:], ell[p]))
        spare = min(var[p][f] - RHO[p] for p in (0, 1))
        least = min(1 / (1 / x + comb(g, s) / y) for x, y in zip(steps(RAMP[n, a][1]), steps(RAMP[n, a][2])))
        emb = log2(2816) + np.logaddexp2.reduce([log2(4 * comb(n, g)) + log_theta(least / 2), log2(f) + log_theta(V), -112.8])
        cost = lambda count: log2(count * (2816 * 2**-92.43 + 2**-118.1))
        groups = comb(n, s) + 1
        work = log2(sum(comb(n - k, g - 1) * (2 * groups**2 + 2816 * groups) for k in range(1, f + 1)))
        print(f"   {a} of {n}, {f} | " + ", ".join(f"{float(x)**0.5:,.0f}" for x in var[1]) + " | " + ", ".join(f"{float(x):.3f}" for x in ell[1])
              + f" | {float(V):.1f} | {float(spare):.0f}; {TAU} | {emb:.1f}; {cost(comb(n, g) + comb(n, s)):.1f} | {work:.1f}")
        need(spare >= TAU and V > 15 and emb < -101 and all(0 < x < 1 for p in ell for x in p) and all(x > y for p in var for x, y in zip(p, p[1:])), f"the increments at {a} of {n}")
        if n <= 13:
            for _ in range(2):
                m = whole(n, a, list(rng.permutation(n)[:f]))
                need(all(abs(x[0] / float(y) - 1) < 1e-8 for x, y in zip(m, var[1])) and all(abs(x[1] - float(y)).max() < 1e-8 for x, y in zip(m[1:], ell[1])), f"the matrices at {a} of {n}")
            first, last = whole(n, a, [0], True), whole(n, a, [n - 1], True)
            need(abs(first[1][0] / last[1][0] - 1) > 1e-5, f"the control on symmetry at {a} of {n}")
        if (a, n) == (17, 25):
            static = f"{float(var[0][f] / RHO[0] - 1):.1e}, {float(var[1][f] / RHO[1] - 1):.1e}; {cost(comb(n - f, g) + comb(n - f, s)):.1f}"
            print("   control, the static figures at 17 of 25 (printed: 2.6e-04, 2.9e-04; -66.4):", static)
            need(static == "2.6e-04, 2.9e-04; -66.4", "the static figures")
    print("   whole matrices agree up to 13 parties; control seen: with one group left out the variance depends on who falls")
    print("2. N, f | viable names at R0 = 1, 3, 1024; bits over R0 | encapsulations per run | sets of at most f parties, bits | sets of f parties, bits")
    for n, f in sorted({(r[2], r[3]) for r in ROWS}):
        sets = sum(comb(n, j) for j in range(f + 1))
        print(f"   {n}, {f} | {n // (n - f)}, {3 * n // (n - f)}, {1024 * n // (n - f)}; {log2(n / (n - f)):.2f} | {n * (n - 1)} | {sets:,}, {log2(sets):.1f} | {comb(n, f):,}, {log2(comb(n, f)):.1f}")
        need(n >= 2 * f + 1, "the counting")
    print("3. open images: N | blocks, bits | largest share of the sets of f parties inside one block")
    for n, blocks in ((5, [set(x) for x in combinations(range(5), 2)]), (7, workers(7, 2)[0]), (9, workers(9, 2)[0])):
        share = Fraction(max(comb(len(b), 2) for b in blocks), comb(n, 2))
        print(f"   {n} | {len(blocks)}, {log2(len(blocks)):.1f} | {share}")
        need(share == Fraction(1, len(blocks)) and all(sum(set(c) <= b for b in blocks) == 1 for c in combinations(range(n), 2)), "the blocks")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
