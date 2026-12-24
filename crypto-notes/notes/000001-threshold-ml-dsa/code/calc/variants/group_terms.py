"""Lemma E2's grid step and its map's sampler for estimates held by groups (proofs/rime-wider.md, section 7).

Run: python3 group_terms.py   (about five minutes)
For the rows of Rime with group estimates, Glaze and Rime on a ramp it prints the estimates that hold the hidden part, the
factor of Lemma E2 of proofs/rime-variants.md summed over all coefficients, the largest true log-ratio of masses, the rate of
the map's sampler, its error when every draw is made in each trial and when each class of equal noises is drawn through its
sum, and the share of the noise in the sampler's term. A sum of equal-noise estimates of one piece is one estimate of the
sum's variance: it holds the piece with the summed weight, and the differences between the estimates are free of the piece.
Control: the same code on the pair rows of suite 7 returns the values that grid_map.py prints, and with the gap cut to
1/64 or 1/4096 of its value the true log-ratio must exceed the factor. Far from the centre the true log-ratio is a difference of large terms, and a value
under the floor of the arithmetic there is printed as under it. A row with no estimates needs no step from the grid, since its premise is the hidden part itself.
"""
import importlib
import itertools
import json
import sys
from hashlib import shake_256
from math import ceil, comb, exp, log, log1p, log2, pi, sqrt
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

# The map and the sampler's divergence are Rime's own (code/calc/rime), loaded from that folder.
sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
gm = importlib.import_module("grid_map")
divergence = importlib.import_module("_divergence").divergence
SETS, TABLES, bare, rows = (getattr(importlib.import_module("_variant_rows"), x) for x in ("SETS", "TABLES", "bare", "rows"))

N1, N2 = 1280, 1536
DRAW = 2 * exp(-22**2 / 2) + 2.0**(14 - 448)  # one draw of the map: cut at 22 deviations, 448-bit coins
NONCE = 2816 * 2**-92.43 + 2**-118.1  # one vector of the protocol's sampler in Lambda_s (proofs/rime.md, Appendix C)


class Map(gm.Map):
    """grid_map.Map with classes of equal terms: given holds (weight, variance, count)."""

    def __init__(self, prior, given, scale=1.0):
        self.prior = prior
        self.star = star = 1 / (1 / prior + sum(c * g * g / v for g, v, c in given))
        cls = sorted(((g * star / v, v, c) for g, v, c in given), reverse=True) + [(1 - star / prior, prior, 1)]
        self.terms, self.counts = [(w, v) for w, v, _ in cls], [c for _, _, c in cls]
        self.gap = gap = max(cls[0][0] ** 2, 2**-10) * scale**2
        self.base, acc, self.printed, self.w = star - gap, gap, 0.0, []
        for weight, v, c in cls:
            for _ in range(c):
                self.w.append(1 / (1 / v + weight**2 / acc))
                self.printed, acc = self.printed + log1p(gm.vartheta(self.w[-1])), acc + weight**2 * v
        self.printed += log1p(gm.vartheta(acc)) + log1p(gm.vartheta(4096 * self.base)) - log1p(-gm.vartheta(star)) \
            - log1p(-min(gm.vartheta(4096 * self.base * gap / star), 1 - 1e-9))
        k = np.arange(1, ceil(1.7 / sqrt(gap)))
        chars = np.array([np.prod([gm.character(v, 2 * pi * (x * w % 1)) ** c for (w, v), c in zip(self.terms, self.counts)])
                          for x in k]) * np.exp(-2 * pi * pi * gap * k * k)
        self.total = 1 + 2 * (np.cos(2 * pi * np.outer(np.arange(64) / 64, k)) * chars).sum(axis=1)
        self.norm = gm.normal(self.base, gm.span(4096 * self.base) / 64).sum()


def measure(parts, draws, sums, vectors):
    """parts: (prior, given) for the two parts, in units of Z. draws: draws a trial when each is made; sums: draws a trial
    when each class is drawn through its sum (the rest is drawn once, after the trial)."""
    maps = [Map(p, g) for p, g in parts]
    printed = N1 * maps[0].printed + N2 * maps[1].printed
    true = N1 * maps[0].worst() + N2 * maps[1].worst()
    control = max(N1 * Map(*parts[0], k).worst() + N2 * Map(*parts[1], k).worst() for k in (1 / 8, 1 / 64))
    rate = min(sqrt(2 * pi * m.gap) * m.total.min() / 1.3 for m in maps)
    top = max(sqrt(2 * pi * m.gap) * (1 + gm.vartheta(m.gap)) for m in maps)
    miss = (N1 + N2) * (1 - rate) ** 4096
    each = (N1 + N2) * (draws + 2) * DRAW / rate + miss
    through = (N1 + N2) * ((sums + 2) * DRAW / rate + draws * DRAW) + miss
    noise = vectors * NONCE / log(2)  # bits added to Lambda_s by the exact draws of these vectors
    need = log2(2**-20 * log(2) / (vectors * 2816)) if vectors else float("nan")
    # Far out the log-ratio is a difference of terms near star / (2 gap^2), so longdouble leaves an error of about eps times that.
    # The norms are doubles, whose error remains where longdouble is wider.
    floor = sum(n * (8 * float(np.finfo(np.longdouble).eps) * m.star / (2 * m.gap**2) + 2 * np.finfo(float).eps) for n, m in zip((N1, N2), maps))
    ok = (true <= printed or true < floor) and printed < control and top <= 1.3 and max(each, through) <= 2.0**-307
    return dict(grid=printed, true=true, floor=floor, control=control, rate=rate, each=log2(each), through=log2(through),
                noise=noise, need=need, ok=ok)


def line(name, n, r):
    true = f"under {r['floor']:.0e}" if r["true"] < r["floor"] else f"{r['true']:.1e}"
    return (f"  {name} | {n} | {r['grid']:.3g} (log2 {log2(r['grid']):.1f}) | {true} | {r['control']:.2g} | {r['rate']:.4f}"
            f" | {r['each']:.1f} | {r['through']:.1f} | 2^{log2(r['noise']):.1f} | 2^{r['need']:.1f}")


def drawn(T, N, g, M):
    """The family that code/rime-wider draws for a row (specs/rime-wider.md, section 10), as rows of zeros and ones."""
    stream = iter(shake_256(b"rime-wider/groups" + bytes([T, N, g]) + M.to_bytes(4, "little")).digest(64 * M * g))
    G = np.zeros((M, N), np.float32)
    for r in range(M):
        held = set()
        while len(held) < g:
            b = next(stream)
            if b < 256 - 256 % N:
                held.add(b % N)
        G[r, list(held)] = 1
    return G


def worst_count(T, N, g, M, seed=0):
    """The largest number of groups that miss one set of T - 1 parties, for the crate's family where it has the row, and
    for a random family elsewhere."""
    if (T, N) in ((3, 25), (3, 64), (5, 25)):
        G = drawn(T, N, g, M)
    else:
        rng = np.random.default_rng(seed)
        G = np.zeros((M, N), np.float32)
        for r in range(M):
            G[r, rng.choice(N, g, replace=False)] = 1
    C = np.zeros((comb(N, T - 1), N), np.float32)
    for k, c in enumerate(itertools.combinations(range(N), T - 1)):
        C[k, list(c)] = 1
    miss = np.zeros(len(C))
    for a in range(0, M, 1000):
        miss += ((G[a:a + 1000] @ C.T) == 0).sum(0)
    return int(miss.max())


def shares(T, N, sizes, f=None):
    """The split of the hidden part's precision between its prior and each size of estimate, at the least variance of a
    signer's rest, for f = T - 1 (every group of a size) or f < T/2."""
    if f is None:
        f, m = T - 1, N - T + 1
        A = [a for a in range(T) if 0 <= f - a <= N - T]
        cnt = np.array([comb(T - 1, a) * comb(N - T, f - a) for a in A], float)
        M = np.array([1 / (T - a) for a in A])
        feats = []
        for t, g in enumerate(sizes):
            for gs in range(g):
                go = g - 1 - gs
                if gs <= T - 1 and go <= N - T:
                    feats.append((t, np.array([comb(T - 1 - a, gs) * comb(N - T - (f - a), go) for a in A], float),
                                  comb(T - 1, gs) * comb(N - T, go)))
        cost = np.array([comb(m, g) for g in sizes], float)

        def val(x):
            p = np.exp(x - x.max()); p /= p.sum(); gam = min(1 / p[0], 1e9); v = cost / np.maximum(p[1:], 1e-12)
            F = np.array([n for _, n, _ in feats]); R = np.diag([s * v[t] for t, _, s in feats])
            sq = np.sqrt(gam * cnt); Am = np.vstack([(F * sq).T, np.sqrt(R)]); y = np.concatenate([M * sq, np.zeros(len(feats))])
            sc = np.linalg.norm(Am, axis=0); w = np.linalg.lstsq(Am / sc, y, rcond=None)[0]
            return ((Am / sc @ w - y) ** 2).sum()
        runs = [minimize(val, np.random.default_rng(s).normal(size=len(sizes) + 1), method="Nelder-Mead",
                         options=dict(xatol=1e-6, fatol=1e-9, maxiter=20000)) for s in range(6)]
    else:
        g, u, n = N - T + 1, N - T, N - f
        k = np.arange(0, min(u, g - 1) + 1)
        w = np.array([comb(u, j) * comb(T - 1, g - 1 - j) for j in k], float) / comb(n, g); x = 1 / (g - k)
        F, S, ti = [], [], []
        for t, s in enumerate(sizes):
            for a in range(s):
                b = s - 1 - a; sz = comb(T - 1, a) * comb(u, b)
                if sz:
                    F.append([comb(g - 1 - j, a) * comb(j, b) for j in k]); S.append(sz); ti.append(t)
        F = np.array(F, float); cost = np.array([comb(g, s) ** 2 / comb(n, s) for s in sizes])

        def val(y):
            p = np.exp(y - y.max()); p /= p.sum(); gam = 1 / p[0]; n2 = cost / np.maximum(p[1:], 1e-300)
            G = gam * (F * w) @ F.T + np.diag([s * n2[t] for s, t in zip(S, ti)]); c = gam * (F * w) @ x; d = np.sqrt(np.diag(G))
            return gam * (w * x * x).sum() - (c / d) @ np.linalg.solve(G / d / d[:, None], c / d)
        runs = [minimize(val, np.random.default_rng(s).normal(size=len(sizes) + 1), method="Nelder-Mead",
                         options=dict(xatol=1e-5, fatol=1e-10, maxiter=6000)) for s in range(4)]
    best = min(runs, key=lambda r: r.fun)
    p = np.exp(best.x - best.x.max()); p /= p.sum()
    return best.fun, p


def main():
    failed, out, noise, needs = [], {}, {}, []
    printed = {tuple(map(int, l.split("|")[0].split())): l for l in open(Path(__file__).resolve().parents[1] / "rime" / "grid_map.out")
               .read().split("suite 8")[0].splitlines()[1:] if l.strip()}
    s = SETS[TABLES[7][0]]
    print("control, suite 7 with pair estimates: T N | Lambda_grid, this code; grid_map.out | rate; error, this code; grid_map.out")
    for r in rows(7):
        parts = [(r["vp1"] / 256, [(g, v, 1) for g, v in bare(r, 0)]), (r["vp2"] / 256, [(g, v, 1) for g, v in bare(r, 1)])]
        maps = [Map(*p) for p in parts]
        lam = s["n1"] * maps[0].printed + s["n2"] * maps[1].printed
        rate = min(sqrt(2 * pi * m.gap) * m.total.min() / 1.3 for m in maps)
        err = (s["n1"] + s["n2"]) * ((1 - rate) ** 4096 + (len(bare(r, 0)) + 2) * DRAW / rate)
        ref = printed[(r["T"], r["N"])].split("|")
        want_lam, want_rate, want_err = float(ref[1]), float(ref[6].split(";")[0]), float(ref[6].split(";")[1])
        ok = abs(lam / want_lam - 1) < 2e-3 and abs(rate - want_rate) < 6e-5 and abs(log2(err) - want_err) < 0.06
        failed += [] if ok else [f"control {r['T']} of {r['N']}"]
        print(f"  {r['T']} {r['N']} | {lam:.4g}; {want_lam:.4g} | {rate:.4f}; {log2(err):.1f}; {ref[6].strip()}")

    head = " T of N | estimates of the hidden part | Lambda_grid, all coefficients | true largest log-ratio | control at a smaller gap | rate" \
        " | log2 error, every draw in each trial | log2 error, through sums | noise's term in Lambda_s, bits | divergence a coefficient that keeps it under 2^-20 bits"
    rho2 = (7.2**2, 1.475**2)
    print("\nRime with group estimates, rho = (7.2, 1.475), worst set of T - 1 parties, gamma from 2 to 14:\n" + head)
    out["few"] = []
    for T, N, g, M, att in ((2, 25, 16, 112, 3.5), (2, 100, 66, 450, 3.5), (3, 10, 5, 0, 5.5), (3, 25, 12, 1725, 8.7), (3, 64, 32, 3906, 10.2),
                            (4, 16, 6, 3640, 24.6), (4, 32, 13, 11064, 31.0), (5, 16, 6, 10920, 97.5), (5, 25, 9, 29516, 114.3)):
        n = comb(N - T + 1, g) if M == 0 else worst_count(T, N, g, M)
        worst = None
        for gam in (2, 4, 14):
            v = n / (1 - 1 / gam)
            noise.setdefault("group estimates", []).extend(v * x for x in rho2)
            r = measure([(gam * x, [(1, v * x, n)]) for x in rho2], n, 1, 1 + n); failed += [] if r["ok"] else [f"{T} of {N}, gamma {gam}"]
            if worst is None or r["grid"] > worst["grid"]:
                worst = r
        failed += [] if worst["ok"] else [f"{T} of {N}"]
        needs.append(worst["need"])
        print(line(f"{T} of {N}", n, worst), flush=True)
        out["few"].append(dict(T=T, N=N, att=round(2 * att, 1), grid=worst["grid"] / log(2), nV=1 + n))

    print("\nGlaze, rho = (7.2, 1.475), groups of every size under m (recentred rows add one estimate of variance 100):\n" + head)
    out["glaze"] = []
    for T, N in ((5, 7), (6, 9), (7, 10), (8, 12), (9, 13), (11, 15), (13, 19), (14, 20)):
        m = N - T + 1
        sizes = list(range(1, m))
        e, p = shares(T, N, sizes)
        scale = 0.99 if T >= 13 else 1.0
        given = [(1, comb(m, g) / (scale * p[1 + i]), comb(m, g)) for i, g in enumerate(sizes) if p[1 + i] > 1e-9] + \
            ([(1, 100.0, 1)] if T >= 13 else [])
        n = sum(c for _, _, c in given)
        noise.setdefault("Glaze", []).extend(b * x for _, b, _ in given for x in rho2)
        r = measure([(x / (scale * p[0]), [(a, b * x, c) for a, b, c in given]) for x in rho2], n, len(given), 1 + n)
        failed += [] if r["ok"] else [f"Glaze {T} of {N}"]
        needs.append(r["need"])
        print(line(f"{T} of {N} (rest {e / scale:.2f})", n, r), flush=True)
        out["glaze"].append(dict(T=T, N=N, grid=r["grid"] / log(2), nV=1 + n))

    rho2 = (7.04**2, 1.403**2)
    print("\nRime on a ramp, rho = (7.04, 1.403): the hidden sum, each size of estimate drawn through its sum (Lemma 3); pairs get no share of the precision:\n" + head)
    out["ramp"] = []
    for T, N, f, sizes, att, tab in ((7, 10, 3, [2, 3], 10.6, 0), (13, 19, 6, [2, 3], 21, 2.0), (17, 25, 8, [2, 3], 49, 2.0)):
        g, n = N - T + 1, N - f
        H = comb(n, g)
        p = shares(T, N, sizes, f)[1] if sizes else np.array([1.0])
        used = [(i, s_) for i, s_ in enumerate(sizes) if p[1 + i] > 1e-9]  # a size with no share of the precision is not drawn
        given = [(comb(g, s_), comb(g, s_) ** 2 / p[1 + i], 1) for i, s_ in used]
        singles = sum(comb(n, s_) for _, s_ in used)
        noise.setdefault("the ramp, in steps of 2^-10", []).extend(2**20 * x * comb(g, s_) ** 2 / (comb(n, s_) * p[1 + i])
                                                                    for i, s_ in used for x in rho2)
        r = measure([(x / p[0], [(a, b * x, c) for a, b, c in given]) for x in rho2], H + singles, 1 + len(given), H + singles)
        failed += [] if r["ok"] else [f"ramp {T} of {N}"]
        needs.append(r["need"])
        print(line(f"{T} of {N}, f = {f}", f"{H} pieces, {singles} estimates", r), flush=True)
        out["ramp"].append(dict(T=T, N=N, f=f, att=round(2 * att, 1), grid=r["grid"] / log(2), nV=H + singles, tab=tab))

    print(f"\nSample of specs/rime.md at the least and largest variance of one noise coefficient, against the 2^{min(needs):.1f} that all rows need:")
    for name, vs in noise.items():
        for v in (min(vs), max(vs)):
            if round(v) > 496 * 4**12:
                print(f"  {name}: variance {round(v)}: beyond the ladder of Sample, whose J stops at 12")
                continue
            bits, wide = divergence((round(v), 1, 0))
            failed += [] if bits <= min(needs) else [f"sampler at {v:.0f}"]
            print(f"  {name}: variance {round(v)}: divergence 2^{bits:.2f}, range {wide:.1f} deviations")
    if len(sys.argv) > 1:
        json.dump(out, open(sys.argv[1], "w"), indent=1)
    print("failed: " + ", ".join(failed) if failed else "all bounds and controls hold")
    return bool(failed)


if __name__ == "__main__":
    sys.exit(main())
