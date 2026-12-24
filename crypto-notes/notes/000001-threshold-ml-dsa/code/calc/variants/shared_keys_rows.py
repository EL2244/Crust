"""The conditions that proofs/pingo-keys.md asks of each row, and the bytes of key generation.

Run: python3 shared_keys_rows.py   (about a minute)

1. Ramp: the variance that the hidden sum keeps, in exact fractions, the least variance of a piece, Lambda_emb and the variance
   of a rest. Controls: the posterior and the rest from whole matrices, and a noise that is 1% narrower. Exact rests by sums
   over subsets.
2. Sample at each variance of a piece or noise, against the bound 2^-92.43, and Lambda_K. Control: 2^-34 of mass moved.
3. Families and coverings: each set of f parties lies in a listed set, and what more stores lack. Control: one set left out.
4. Seeds: a group of at most g parties has a seed that the corrupt set lacks exactly if it misses that set.
   Control: the seeds that the corrupt set holds, counted as hidden.
5. The width of the whole key, and what the challenge times this key adds to the variances that the verifier's bounds meet.
6. Bytes that a party sends and receives in key generation, and the additions of the key check by sums over subsets.
"""
import importlib
import sys
from math import log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

from _shared_keys import *

sys.path[:0] = [str(Path(__file__).absolute().parents[1] / x) for x in ("rime", "atlas")]
divergence, ladder, best = (getattr(importlib.import_module(x), y) for x, y in (("_divergence", "divergence"), ("sampler", "ladder"), ("_rests", "rest")))
RAMPS, failed = [r for r in ROWS if r[0] == "ramp"], []
need = lambda ok, what: failed.extend([] if ok else [what])


def kept(n, f, active, narrow=1):
    """The variance of the hidden sum given all estimates, over that of a hard key, in each part."""
    g, (s, v, z, _) = n - active + 1, RAMP[n, active]
    return [1 / (Fraction(1, comb(n - f, g) * x) + Fraction(comb(g, s)**2, comb(n - f, s)) / (y * narrow)) / h for x, y, h in zip(steps(v), steps(z), RHO)]


def whole(n, f, active):
    """The same, and the variance of the rest of party 0 in the first set, from matrices over all pieces and groups."""
    g, (s, v, z, beta) = n - active + 1, RAMP[n, active]
    v, z, inside = float(steps(v)[0]), float(steps(z)[0]), lambda groups, held: np.array([[set(a) <= set(b) for b in held] for a in groups], float)
    P = inside(list(combinations(range(n - f), s)), list(combinations(range(n - f), g)))
    hidden = np.linalg.inv(np.eye(P.shape[1]) / v + P.T @ P / z).sum()
    groups, held = ([x for x in combinations(range(n), k) if 0 in x] for k in (s, g))
    b = np.array([beta[sum(j < active for j in x) - 1] for x in groups]) / 2**20
    rest = np.array([1 / sum(j < active for j in x) for x in held]) - b @ inside(groups, held)
    return hidden / float(RHO[0]), v * rest @ rest + z * b @ b


def by_subsets(n, active, cut=0):
    """True if sums over subsets modulo 2^64, one party at a time, give ShareAndRest of party 0 in every set, on large values."""
    g, (s, v, z, beta), keep, rng = n - active + 1, RAMP[n, active], left(n, active), np.random.default_rng(n)
    scale, small, total, plain = lcm(*keep), [m for m in range(1 << n - 1) if m.bit_count() < g], 0, []
    for size, var, weight in ((g - 1, v, [int(keep.get(g - j, 0) * scale * 2**20) for j in range(g)]), (s - 1, z, [-scale * b for b in beta[::-1]])):
        x = {m: int(rng.choice((-12, 12)) * sqrt(steps(var)[0])) for m in small if m.bit_count() == size}
        plain.append((x, weight))
        up = np.zeros(1 << n - 1, np.uint64)
        up[list(x)] = np.array(list(x.values())).astype(np.uint64)
        for p in range(n - 1):
            at = np.array([m for m in small if m >> p & 1])
            up[at ^ 1 << p] += up[at]
        step = [sum((-1)**(a - j) * comb(a, j) * weight[j] for j in range(a + 1)) % 2**64 for a in range(size + 1 - cut)] + [0] * g
        total = total + up * np.array(step, np.uint64)[np.minimum(np.bitwise_count(np.arange(1 << n - 1)), g)]
    for p in range(n - 1):
        at = np.array([m for m in small if m >> p & 1])
        total[at] += total[at ^ 1 << p]
    for idle in plain[0][0]:
        share = sum(scale // (g - (m & idle).bit_count()) * y for m, y in plain[0][0].items())
        acc = (share * 2**20 - sum(w[(m & idle).bit_count()] * y for x, w in plain for m, y in x.items())) // scale
        if -((2**19 - int(total.view(np.int64)[idle])) >> 20) != share - ((scale * acc + 2**19) >> 20):
            return False
    return True


if __name__ == "__main__":
    print("1. active of N, f | s | squared steps of a piece; of a noise | L | hidden pieces; groups | kept variance less 1 | least deviation, steps | log2 Lambda_emb | rest")
    for r in RAMPS:
        _, _, n, f, a, *_ = r
        g, (s, v, z, _), x = n - a + 1, RAMP[n, a], kept(n, f, a)
        least = min(1 / (1 / p + comb(g, s) / q) for p, q in zip(steps(v), steps(z)))
        theta = 1 - pi**2 * least / log(2)  # log2 of theta(least / 2), its first term
        emb = log2(2816) + np.logaddexp2(log2(3 * comb(n - f, g)) + theta, -112.8)
        rest = [float(p / h) for p, h in zip(rest_variance(n, a), RHO)]
        print(f"   {a} of {n}, {f} | {s} | {steps(v)[0]:,}, {steps(v)[1]:,}; {steps(z)[0]:,}, {steps(z)[1]:,} | {lcm(*range(1, min(g, a) + 1))} | {comb(n - f, g):,}; {comb(n - f, s)}"
              f" | {float(x[0] - 1):.1e}, {float(x[1] - 1):.1e} | {sqrt(least):.0f} | {emb:.1f} | {max(rest):.4f}")
        need(min(x) >= 1 and emb < -101 and theta < -4 and max(kept(n, f, a, Fraction(99, 100))) < 1 and s < g, f"the hidden sum at {name(r)}")
        need(max(rest) < 1.01 * best(a, a, n, f, range(2, min(g, 6))), f"one size of group at {name(r)}")
        if n <= 13:
            both = whole(n, f, a)
            need(abs(both[0] / x[0] - 1) < 1e-9 and abs(both[1] / rest_variance(n, a)[0] - 1) < 1e-9, f"the matrices at {name(r)}")
            need(by_subsets(n, a) and not by_subsets(n, a, 1), f"the sums over subsets at {name(r)}")
    print("   one size is within 1% of sizes 2 to 5 together; whole matrices agree up to 13 parties; control seen: with noise 1% narrower each row keeps under 1")

    print("   sums over subsets modulo 2^64 give all rests of a party exactly, up to 13 parties; control seen: not without their last term")

    with Pool(2) as pool:
        found = pool.map(divergence, sorted({(x, 1, 0) for _, v, z, _ in RAMP.values() for x in steps(v) + steps(z)}, reverse=True) + [(55500, 1, 2**70)], 1)
    top, most = max(x[0] for x in found[:-1]), max(comb(r[2] - r[3], r[2] - r[4] + 1) + comb(r[2] - r[3], RAMP[r[2], r[4]][0]) for r in RAMPS)
    print(f"2. Sample at {len(found) - 1} variances: at most 2^{top:.2f}; control 2^{found[-1][0]:.2f}; at most {most:,} vectors, Lambda_K 2^{log2(most * (2816 * 2**-92.43 + 2**-118.1)):.1f}")
    bits = max(2269 + 20 * sum(ladder(x, 1)) + 44 + 24 * (sum(ladder(y, 1)) - 1) for _, v, z, _ in RAMP.values() for x, y in (steps(v), steps(z)))
    reach = max(log2(2**20 * lcm(*range(1, min(n - a + 1, a) + 1)) * 12.7 * (sqrt(steps(v)[0]) * sum(comb(a - 1, k - 1) * comb(n - a, n - a + 1 - k) * abs(x) for k, x in left(n, a).items())
                + sqrt(steps(z)[0]) * comb(n - 1, s - 1) * max(beta) / 2**20)) for (n, a), (s, v, z, beta) in RAMP.items())
    print(f"   it reads at most {bits:,} of the 5,440 bits of a string, and a rest before its rounding stays under 2^{reach:.1f} for all draws")
    need(top <= -92.43 < found[-1][0] and bits <= 5440 and reach < 60, "the sampler")

    print("3. N | sets | worker sets; L; least holders of a piece, or the mean and largest variance of a rest in stock keys")
    covers = lambda sets, n, f: all(any(set(c) <= u for u in sets) for c in combinations(range(n), f))
    for kind, _, n, f, a, *_ in ROWS[11:]:
        if kind == "family":
            sets, work = workers(n, f)
            print(f"   {n} | {len(sets)} | {len(work)}; {lcm(*(len(w - b) for w in work for b in sets))}; {n - max(map(len, sets))}")
        else:
            sets, lack = [{i for i in range(n) if u >> i & 1} for u in COVERS[n]], covering(n, a)
            var = [((lack >> i & 1 == 0) / np.bitwise_count(m & ~lack)**2).sum() / 2816 for x in combinations(range(n), a) for m in [sum(1 << j for j in x)] for i in x]
            dark = [[int((lack & m == m).any(axis=1).sum()) for x in combinations(range(n), k) for m in [sum(1 << j for j in x)]] for k in (f, f + 1, f + 2)]
            print(f"   {n} | {len(sets)} | {np.mean(var):.3f}, {max(var):.3f}; coefficients that f, f + 1 and f + 2 stores lack: " + ", ".join(f"{min(x)} to {max(x)}" for x in dark))
            need(all(len(u) == a - 1 for u in sets) and len(set(COVERS[n])) == len(sets), "the sizes of a covering")
        need(covers(sets, n, f) and not covers(sets[1:], n, f), f"the cover at {n}")
    short = (6870, 1403, 6060, 3701, 6603, 7347, 5711, 2556, 999, 8024, 3818, 6207, 5589, 4857, 7526, 1950, 3981, 6963)
    lack = covering(13, 9, short)
    print(f"   13 | 18 | largest variance {max(((lack >> i & 1 == 0) / np.bitwise_count(sum(1 << j for j in x) & ~lack)**2).sum() / 2816 for x in combinations(range(13), 9) for i in x):.3f}")
    need(covers([{i for i in range(13) if u >> i & 1} for u in short], 13, 4), "the covering of 18 sets")
    for n, f, a in {(r[2], r[3], r[4]) for r in ROWS if r[2] <= 9}:
        lacks = [set(u) for u in combinations(range(n), a - 1)]
        for c in (set(x) for k in range(f + 1) for x in combinations(range(n), k)):
            exact = lambda hidden: all(any(not u & set(x) for u in hidden) == (not c & set(x)) for k in range(1, n - a + 2) for x in combinations(range(n), k))
            need(exact([u for u in lacks if c <= u]), "hidden seeds")
            need(not c or not exact(lacks), "the control on seeds")
    print("4. up to nine parties a group has a hidden seed exactly if it misses the corrupt set; control seen: not if the seeds that this set holds count as hidden")

    print("5. row | deviations of the whole key | share added to the variances of the summed nonces, in %")
    for r in ROWS:
        kind, _, n, f, a, *dev = r
        count = {"ramp": comb(n, a - 1), "stock": comb(n, f), "family": len(BLOCKS.get(n, [""])[0].split()), "cover": len(COVERS.get(n, ()))}[kind]
        var = [count * (x / 2**20 if kind == "ramp" else 20 / 3) for x in (steps(RAMP[n, a][1]) if kind == "ramp" else (0, 0))]
        print(f"   {name(r)} | {sqrt(var[0]):.0f}; {sqrt(var[1]):.0f} | {4900 * var[0] / dev[0]**2:.4f}; {4900 * var[1] / dev[1]**2:.4f}")
        need(max(49 * x / d**2 for x, d in zip(var, dev)) < 3e-4, f"the width of the key at {name(r)}")
    print("6. row | seeds in all; held | kB sent, mean and largest; received | kB of the record | additions of one party's key check")
    for r in ROWS:
        kind, _, n, f, a, *_ = r
        g, dealt = n - a + 1, np.zeros(n)
        for m, u in enumerate(combinations(range(n), g)):
            dealt[u[m % g]] += 1
        carried = dealt if kind == "stock" else np.zeros(n)
        if kind == "family" and n > 5:
            for m, b in enumerate(workers(n, f)[0]):
                carried[sorted(set(range(n)) - b)[m % (n - len(b))]] += 1
        opening = 4416 * carried + 64 if carried.any() else np.full(n, 4416 + 3520 * (kind == "ramp") + 64)
        up = 64 + 1600 * (n - 1) + 32 * (g - 1) * dealt + 64 + 32 * (n - 1) + 64 + opening + 4627
        down = 64 * n + 1600 * (n - 1) + 32 * (comb(n - 1, g - 1) - dealt) + 64 * n + 32 * (n - 1) + 64 * n + opening.sum() + 4627 * n
        adds = 2 * 2816 * sum(comb(n - 1, k) * k for k in range(g))
        print(f"   {name(r)} | {comb(n, g):,}; {comb(n - 1, g - 1):,} | {up.mean() / 1e3:,.0f}, {up.max() / 1e3:,.0f}; {down.max() / 1e3:,.0f} | {(4 * 64 + 32 + 4416 + 3520 * (kind == 'ramp') + 4627 * n) / 1e3:.0f}"
              + (f" | {adds:.1e}" if kind == "ramp" else ""))
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
