"""The conditions that the lemma on keys in proofs/glaze-helpers-whole.md asks of each row, and the bytes of key generation.

Run: python3 helped_keys_rows.py   (about five minutes on two cores)

1. Gaussian keys: the variance that the hidden sum keeps, in exact fractions, the least variance of a piece, Lambda_emb and the
   variance of a rest. Controls: both from whole matrices, and noises (or pieces, where no estimate stands) that are 1% narrower.
2. Sample at each variance of a piece or noise, against 2^-92.43, and Lambda_K. Control: 2^-34 of mass moved.
3. Levels of seeds, teams, pairs and a triangle, on all corrupt sets. Controls: a level too high, and one piece left out.
4. The width of what the challenge multiplies, with and without the centre noise.
5. Bytes and streams of key generation. Control: the row 3 of 5 returns the base's bytes.
6. The narrower words of proofs/pingo-fixed.md, as shared_fixed_bounds.py counts them. Control: a range twice as wide passes a word.
"""
import importlib
import sys
from math import log2, pi, sqrt
from multiprocessing import Pool
from pathlib import Path

from _helped_rows import *

sys.path[:0] = [str(Path(__file__).absolute().parents[1] / x) for x in ("rime", "atlas")]
divergence, ladder, best = (getattr(importlib.import_module(x), y) for x, y in (("_divergence", "divergence"), ("sampler", "ladder"), ("_rests", "rest")))
KEYS, failed = list({(r[0], r[2], r[4]): r for r in ROWS}.values()), []
GAUSS = [r for r in KEYS if r[0] != "stock"]
need = lambda ok, what: failed.extend([] if ok else [what])
theta = lambda x: 1 - pi**2 * x / log(2)  # log2 of the first term of theta(x / 2)
drawn = lambda r: [key(r)[0]] + [w for w, _ in key(r)[1].values()] + [key(r)[2]] * bool(key(r)[2])


def words(row, first=128, second=32):
    """The values that grow with the row, for a rest within first D and second D, with the bits that each may take."""
    (var, reserve, _), D, top = widths(row), key(row)[6] << 10 * (row[0] != "stock"), 24.03
    part = 1280 * first**2 / var[0], 1536 * second**2 / var[1]
    gamma = (256 * sum(part) + 2**-100) * 2.0**120
    goal = sqrt(gamma * (SCALE**2 / (1 - reserve) + 1) / 2**56) + 1
    hint, pull = [1280 * first * D * 13 * sqrt(var[0]), 1536 * second * D * 13 * sqrt(var[1])], 2**10 * (top + 13 * sqrt(2816)) * 2.0**80 * 1.001
    return {"a coefficient of the rest": (first * D, 31), "a part of F_0": (max(part) * 2.0**120, 120), "F_0": (sum(part) * 2.0**120, 127), "G": (gamma, 127),
            "a sum in Roots(F)": (gamma * 2.0**120 * 257 / 256, 255), "the square of goal": (goal**2, 127), "kappa before its test": (goal / 2**32 + 130, 63),
            "a sum in Back(goal)": (129 * goal * 2.0**120, 255), "X^T n0": (max(hint), 63), "D V": (D * max(var), 62), "its dividend": (max(hint) * 2.0**48, 124),
            "w": (sum(x / D / y for x, y in zip(hint, var)) * 2.0**96, 116), "the rest times 26 bits of pull": (256 * first * D * 2.0**26, 63),
            "the rest times pull": (D * sqrt(var[0]) * pull / 2**10, 127)}


def dealt(n, g):
    """The number of seeds that each party deals."""
    out = np.zeros(n)
    for m, u in enumerate(combinations(range(n), g)):
        out[u[m % g]] += 1
    return out


def matrices(row):
    """The kept variance and that of the rest of party 0 in the first set, from matrices over all pieces and groups."""
    n, f, a = row[2:5]
    g, (v, sizes, centre) = n - a + 1, RAMP[n, a]
    inside = lambda groups, held: np.array([[set(x) <= set(y) for y in held] for x in groups], float)
    hidden, held = list(combinations(range(n - f), g)), [x for x in combinations(range(n), g) if 0 in x]
    precision, rest, noise = np.eye(len(hidden)) / float(steps(v)[0]), np.array([1 / sum(j < a for j in x) for x in held]), 0
    for s, (w, beta) in sizes.items():
        P, groups = inside(list(combinations(range(n - f), s)), hidden), [x for x in combinations(range(n), s) if 0 in x]
        b = np.array([beta[sum(j < a for j in x) - 1] for x in groups]) / 2**20
        precision, rest, noise = precision + P.T @ P / float(steps(w)[0]), rest - b @ inside(groups, held), noise + float(steps(w)[0]) * b @ b
    if centre:
        precision += 1 / ((n - f) * float(steps(centre)[0]))
    return np.linalg.inv(precision).sum() / float(RHO[0]), float(steps(v)[0]) * rest @ rest + noise


if __name__ == "__main__":
    print("1. Key | squared steps of a piece | size: of a noise | L | hidden pieces; groups | kept variance less 1 | least deviation, steps | log2 Lambda_emb | rest; over the best of all sizes")
    for r in GAUSS:
        kind, _, n, f, a = r[:5]
        (v, sizes, centre, _, hidden, g, L, _), (x, least) = key(r), kept(r)
        emb = log2(2816) + np.logaddexp2.reduce([log2(3 * hidden) + theta(least), -112.8] + ([log2(6 * (n - f)) + theta(steps(centre)[1])] if centre else []))
        rest = max(float(p / h) for p, h in zip(rest_variance(r), RHO))
        over = rest / best(a, a, n, f, range(1, g)) if kind == "ramp" else 1
        print(f"   {name(r)} | {steps(v)[0]:,}, {steps(v)[1]:,} | " + "; ".join(f"{s}: {steps(w)[0]:,}, {steps(w)[1]:,}" for s, w in [(s, w) for s, (w, _) in sizes.items()] + [("centre", centre)] * bool(centre))
              + f" | {L} | {hidden}; {sum(comb(n - f, s) for s in sizes)} | {float(x[0] - 1):.1e}, {float(x[1] - 1):.1e} | {sqrt(least):.0f} | {emb:.1f} | {rest:.4f}" + (f"; {over:.3f}" if kind == "ramp" else ""))
        need(min(x) >= 1 and emb < -101 and theta(least) < -4 and max(kept(r, Fraction(99, 100))[0]) < 1 and all(s < g for s in sizes) and over < 1.025, f"the hidden sum at {name(r)}")
        if kind == "ramp" and n <= 17:
            both = matrices(r)
            need(abs(both[0] / x[0] - 1) < 1e-9 and abs(both[1] / rest_variance(r)[0] - 1) < 1e-9, f"the matrices at {name(r)}")
    print("   whole matrices agree up to 17 parties; control seen: 1% narrower, each key keeps under 1")

    jobs = sorted({(x, 1, 0) for r in GAUSS for w in drawn(r) for x in steps(w)}, reverse=True) + [(55500, 1, 2**70)]
    with Pool(2) as pool:
        found = pool.map(divergence, jobs, 1)
    top, wide = max(x[0] for x in found[:-1]), max(x[1] for x in found[:-1])
    most = max(key(r)[4] + sum(comb(r[2] - r[3], s) for s in key(r)[1]) + (r[2] - r[3]) * bool(key(r)[2]) for r in GAUSS)
    used = max(2269 + 20 * sum(ladder(x, 1)) + 44 + 24 * (sum(ladder(y, 1)) - 1) for r in GAUSS for w in drawn(r) for x, y in [steps(w)])
    def reach(r, on):  # for all draws: L times a sum of pieces under the weights on(k), in units of 2^-20, with all noises
        (n, a), (v, sizes, _) = (r[2], r[4]), RAMP[r[2], r[4]]
        return log2(key(r)[6] * 12.7 * (2**20 * sqrt(steps(v)[0]) * sum(comb(a - 1, k - 1) * comb(n - a, n - a + 1 - k) * abs(on(k, x)) for k, x in left(n, a).items())
                                        + sum(sqrt(steps(w)[0]) * comb(n - 1, s - 1) * max(map(abs, beta)) for s, (w, beta) in sizes.items())) + 1)
    far = [max(reach(r, on) for r in GAUSS if r[0] == "ramp") for on in (lambda k, x: x, lambda k, x: Fraction(1, k) - x)]
    centre = 2**31 / sqrt(comb(17, 8) * steps(RAMP[17, 9][0])[0] + 17 * steps(RAMP[17, 9][2])[0])
    print(f"2. Sample at {len(found) - 1} variances: at most 2^{top:.2f}, within {wide:.1f} deviations; control 2^{found[-1][0]:.2f}; at most {most:,} hidden draws, Lambda_K 2^{log2(most * (2816 * 2**-92.43 + 2**-118.1)):.1f}")
    print(f"   it reads at most {used:,} of the 5,440 bits of a string; for all draws a rest before its rounding stays under 2^{far[0]:.1f} and L times the weighted estimates under 2^{far[1]:.1f};"
          f" D is at most 2^{log2(1024 * max(key(r)[6] for r in KEYS)):.1f}; at 9 of 17 the centred sum wraps {centre:.0f} deviations out")
    need(top <= -92.43 < found[-1][0] and wide <= 12.7 and used <= 5440 and max(far) < 63 and most <= 24990 and centre > 100, "the sampler")

    for n, f, g in {(r[2], r[3], level(r)) for r in ROWS if r[2] <= 11} | {(9, 4, 2), (9, 2, 5)}:
        served = lambda g: all(any(set(x) <= set(u) and not c & set(u) for u in combinations(range(n), g)) == (not c & set(x))
                               for c in map(set, combinations(range(n), f)) for k in range(1, g + 1) for x in combinations(range(n), k) if 0 in x)
        need(served(g) and not served(n - f + 1), f"the level at {n}")
    for f in (2, 3, 4, 5, 6, 8):
        pieces = [{2 * i, 2 * i + 1} for i in range(f - 1)] + [set(x) for x in combinations(range(2 * f - 2, 2 * f + 1), 2)]
        hides = lambda some, k: all(any(not set(c) & p for p in some) for c in combinations(range(2 * f + 1), k))
        need(hides(pieces, f) and not hides(pieces[1:], f) and not hides(pieces[:-1], f), f"pairs and a triangle at {f}")
    need(all(sum(x) == n and len(x) == a for (n, a), x in TEAMS.items()) and all(2 <= level(r) <= r[2] - r[3] for r in ROWS), "teams and levels")
    print("3. Up to eleven parties a group of at most g has a seed that f parties lack exactly if it misses them, and any f lack a piece of pairs and a triangle; controls seen: not at g = N - f + 1, and not with a piece left out")

    print("4. Row | deviations of what the challenge multiplies | share added to the variances of the summed nonces, in %")
    for r in ROWS:
        x = whole(r)
        print(f"   {name(r)} | {sqrt(x[0]):.0f}; {sqrt(x[1]):.0f} | {4900 * x[0] / r[5]**2:.3f}; {4900 * x[1] / r[6]**2:.3f}")
        need(max(49 * y / d**2 for y, d in zip(x, r[5:7])) < 3e-3, f"the width at {name(r)}")
    bare = [comb(17, 8) * float(y) / 2**20 for y in steps(RAMP[17, 9][0])]
    print(f"   control, 9 of 17 with no centre: {sqrt(bare[0]):.0f}; {sqrt(bare[1]):.0f} | {4900 * bare[0] / 127500**2:.1f}; {4900 * bare[1] / 23250**2:.1f}")

    print("5. Key | g | seeds in all; held | kB sent, mean and largest; received | kB of the record | MB of streams for pieces and noises; hashed for their roots; for the set seeds of one S; for its pair keys and the own seed")
    for r, size in [(r, 4) for r in KEYS] + [(ROWS[-1], x) for x in (1, 2, 6)]:
        kind, t, n, f, a = r[:5]
        (_, sizes, centre, _, _, holders, *_), g = key(r), level(r, size)
        made = dealt(n, g)
        opening = 4416 + 3520 * (kind != "stock") + 11264 * bool(centre) + 64
        up = 64 + 1600 * (n - 1) + 32 * (g - 1) * made + 64 + 32 * (n - 1) + 64 + opening + 4627
        down = 64 * n + 1600 * (n - 1) + 32 * (comb(n - 1, g - 1) - made) + 64 * n + 32 * (n - 1) + 64 * n + n * opening + 4627 * n
        held = [(holders, comb(n - 1, holders - 1) if kind == "ramp" else 2 if kind != "teams" else 1)] + [(s, comb(n - 1, s - 1)) for s in sizes] + [(1, 1)] * bool(centre)
        small = min(TEAMS[n, a]) if kind == "teams" else holders
        roots = sum(k * comb(n - (small if s == holders else s), g - (small if s == holders else s)) for s, k in held)
        sets = 0 if "d" in r[10] else comb(t - 1, f) * comb(n - t + f, g - t + f)
        print(f"   {name(r)} | {g} | {comb(n, g):,}; {comb(n - 1, g - 1):,} | {up.mean() / 1e3:,.0f}, {up.max() / 1e3:,.0f}; {down.max() / 1e3:,.0f}"
              f" | {(4 * 64 + 32 + 4416 + 3520 * (kind != 'stock') + 11264 * bool(centre) + 4627 * n) / 1e3:.0f} | {sum(k for _, k in held) * (43520 if kind != 'stock' else 2600) / 1e6:.3g}; {32 * roots / 1e6:.3g}; {32 * sets / 1e6:.3g}; {32 * ((t - 1) * comb(n - 2, g - 2) + comb(n - 1, g - 1)) / 1e6:.3g}")
        need(r != ROWS[0] or (round(up.max() / 1e3), round(down.max() / 1e3)) == (20, 71), "the base's bytes")
    print("   MB hashed for the root of the own piece on the dealt key, at a = 1 to 12: " + ", ".join(f"{32 * comb(24, level(ROWS[-1], x) - 1) / 1e6:.3g}" for x in range(1, 13)))
    sizes = [words(r) for r in ROWS]
    room = min(c * 2**10 / sqrt(x) for r in GAUSS for c, x in zip((128, 32), rest_variance(r)))  # a rest on stock pieces is at most 6
    over = [k for k, (x, m) in words(ROWS[19], 256).items() if x >= 2.0**m]
    print("6. Narrower words, the largest size; the bits allowed: " + ", ".join(f"{k} 2^{log2(max(x[k][0] for x in sizes)):.2f}; {m}" for k, (_, m) in sizes[0].items()))
    print(f"   the two ranges lie {room:.1f} deviations of a rest out or more; control, a range of 256 D at 9 of 17 passes its word in: {', '.join(over)}")
    need(all(x < 2.0**m for s in sizes for x, m in s.values()) and room > 11.5 and over, "the narrower words")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
