"""Larger groups and chained seeds for Rime with earned responses at 17 of 25 (proofs/rime-earned-nearer.md): classes, stores, key generation, widths, unequal rests and prices.

Run: python3 earned_nearer_larger_groups.py   (about four minutes). The classes are stored in _earned_larger_groups.json, which python3 _earned_larger_groups.py writes.
"""
import json
import sys
from itertools import combinations
from math import ceil, comb, exp, lcm, log2
from pathlib import Path

import numpy as np

import _earned_larger_groups as L
import _earned_nearer as NR
import _group_keys as GK
import _rime_earned as RE
import group_keys_key as gk
from _group_keys import Fr, Key

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
PAIRS = (((.7, .45), 222.1), ((.7, .43), 220.2), ((.7, .42), 217.8), ((.6, .42), 217.8))      # printed prices; the third is a floor
def m0(k, T): w = k.weights(T); return ceil(1000*max(sum(c*w[p]**2*Fr(k.steps(p[0], r), 1024)/Fr(str(r))**2 for p, c, _ in k.terms(T)[1]) for r in (.7, .6, .45, .43, .42)))/1000
def ranked(T, N, h, top, lam, move=True, turns=30):
    """Weights that read the rank of the signer, up to top other signers and the count of absent parties. Gives (mean of the cube roots of the variances)^3, the least and largest variance, and the share on copies of several signers."""
    m, k, rng = N - T + 1, Key(T, N, h, 1), np.random.default_rng(1); var = [(i, B, w) for i in range(T) for b in range(top + 1) for B in combinations([j for j in range(T) if j != i], b) for w in range(m - b)]
    who, zs, at, rows = np.array([v[0] for v in var]), np.array([1 + len(v[1]) + v[2] for v in var]), {}, []; d0 = np.array([comb(m - 1, w)*k.kappa[z]*comb(m, z)*k.omega[z] for (i, B, w), z in zip(var, zs)], float)
    for n, (i, B, w) in enumerate(var): at.setdefault(tuple(sorted((i,) + B)), []).append(n)
    for t in range(1, m + 1):
        dim = sum(comb(T, j) for j in range(min(top + 1, t) + 1)); sets = list(combinations(range(T), t)) if comb(T, t) <= 3*dim else [tuple(sorted(rng.choice(T, t, replace=False))) for _ in range(2*dim)]; M = np.ones((len(sets), len(var) + 1)); M[:, :-1] = 0
        for r, A in enumerate(sets):
            for U in (U for u in range(1, min(top + 1, t) + 1) for U in combinations(A, u)):
                for n in at[U]: M[r, n] = comb(m - t, var[n][2])*k.kappa[zs[n]]
        _, s, V = np.linalg.svd(M, full_matrices=False); rows.append(V[s > 1e-9*s[0]])
    R = np.vstack(rows); A, b, share = R[:, :-1], R[:, -1], np.full(m + 1, 1/m)
    for _ in range(turns):
        d = d0/share[zs]; D = d*lam[who]; G = (A/D) @ A.T; s = np.sqrt(np.diag(G)); w = A.T @ (np.linalg.solve(G/np.outer(s, s) + 1e-13*np.eye(len(s)), b/s)/s)/D
        n = np.bincount(who, w*w*d, T); part = np.sqrt(share*np.bincount(zs, w*w*D, m + 1)); share = np.maximum(part/part.sum(), 1e-9); lam = n**(-2/3) if move else lam
    return (n**(1/3)).mean()**3, n.min(), n.max(), (w*w*d)[[len(v[1]) > 0 for v in var]].sum()/n.sum()
if __name__ == "__main__":
    K = {(h, t): L.Stored(h, t) for t in L.MIX for h in range(5, 10)}; div = {}; bits = lambda v: div.setdefault(v, 2.0**gk.divergence(v)); worst = []
    print("1. h, tuned for | alpha_1 .. alpha_9 | m_0 at 17 to 25 signers | budget, worst width | copies in a rest at 17; inner; all | log2: draws of the key, Lambda_emb, a weighted sum")
    for (h, t), k in K.items():
        _, one, every, inner, _ = k.counts(); unit = 2**24*2520*lcm(*k.kappa.values()); own = 8192*81
        draws = max(9*(3840*bits(own) + 2**-118.1) + sum(comb(9, z)*k.omega[z]*(1792*bits(k.steps(z, a)) + 2048*bits(k.steps(z, b)) + 2**-118.1) for z in k.alpha) for (a, b), _ in PAIRS)
        top = max(sum(c*abs(k.weights(T)[p])*unit*gk.most(k.steps(p[0], .7)) for p, c, _ in k.terms(T)[1]) for T in range(17, 26)); whole = all((x*unit).denominator == 1 for T in range(17, 26) for x in k.weights(T).values())
        x = (float(max(k.budget(r) for r in (.7, .6, .45, .43, .42))), log2(draws), log2(3840*(inner + 18)*2.001*gk.theta(4)), log2(top), one, inner, -min(k.steps(z, .42) for z in k.alpha), not whole); worst.append(x)
        print("  %d, %s | %s | %s | %.5f | %d; %d; %s | %.1f, %.1f, %.1f" % (h, t, k.data["alpha"], " ".join("%.3f" % m0(k, T) for T in range(17, 26)), x[0], one, inner, f"{every:,}", *x[1:4]))
    w = [max(c) for c in zip(*worst)]; check("budgets under 1, draws under 2^-71.5, Lambda_emb under 2^-89, sums under 2^52, at most 892 and 1,758 copies, each over %d squared steps, and whole weights at each size" % -w[6], w[0] < 1 and w[1] < -71.5 and w[2] < -89 and w[3] < 52 and w[4] <= 892 and w[5] <= 1758 and not w[7])
    check("control: the class for five returns m_0 = %.3f (2.737); with halved variances the budget is %.2f (seen to fail)" % (m0(K[5, "17"], 17), 2*K[7, "17"].budget()), m0(K[5, "17"], 17) == 2.737 and 2*K[7, "17"].budget() > 1)
    more = [(sum(x[1] for x in k.terms(T)[1]) <= k.counts()[1]) for k in K.values() for T in range(18, 26)]; check("at each size from 18 to 25 a rest reads no more copies than at 17", all(more))
    old = {**{x: GK.KEYS[x] for x in GK.KEYS if x[0] in (13, 17)}, **{(7, 10, h): Key(7, 10, h) for h in (2, 3)}}
    for (h, a) in ((2, "18.52 18.52 52.38 8.728"), (3, "19.78 16.22 18.13 19.47")): old[7, 10, h].alpha = dict(enumerate(map(Fr, a.split()), start=1))      # as proofs/glaze-groups.md prints them
    x = {j: (float(max(k.budget(r) for r in (.7, .45))), min(k.steps(z, .45) for z in k.alpha), log2(k.m*(3840*bits(8192*k.m**2) + 2**-118.1) + sum(comb(k.m, z)*k.omega[z]*(1792*bits(k.steps(z, .7)) + 2048*bits(k.steps(z, .45)) + 2**-118.1) for z in k.alpha))) for j, k in old.items()}
    print("  the classes of K2 at (0.7, 0.45): budget, least squared steps, log2 of the price of draws:", "; ".join("%d of %d, %d: %.5f, %d, %.1f" % (*j, *v) for j, v in sorted(x.items())))
    check("there budgets lie under 1, copies have over 1,800 squared steps and draws cost under 2^-71.5", all(v[0] < 1 and v[1] > 1800 and v[2] < -71.5 for v in x.values()))
    print("2. h | seeds stored: one for each set of h; chained | store, kB, with no file and no public strings | key generation with no file, kB sent; received | MB hashed into links | hidden strings of a deal | after a lasting seed: some link opens; share of inner roots that open")
    got, sent = L.loads(25, 9); fixed, opening = 24*1664 + 8*4480, 736*8 + 32; flat, chain = {}, {}
    for h in range(3, 10):
        g, s, n = got[2:h + 1].sum(0).max(), sent[2:h + 1].sum(0).max(), comb(24, h - 1); d = L.flat(25, h); flat[h] = 192 + fixed + 32*(h - 1)*d.max() + opening + 4627, 4800 + fixed + 32*(n - d.min()) + 25*(opening + 4627)
        chain[h] = 192 + fixed + 32*s + opening + 4627, 4800 + fixed + 32*g + 25*(opening + 4627)
        print("  %d | %s; %s | %.0f; %.0f | %.0f; %.0f against %.0f; %.0f | %.0f | %d | %.2f; %.2f" % (h, f"{n:,}", f"{g:,}", (32*(25 + n) + 4592)/1e3, (32*(25 + g) + 4592 + 1600)/1e3,
              *(x/1e3 for x in chain[h] + flat[h]), 24*32*sum(comb(23, z - 2) for z in range(2, h + 1))/1e6, 2*sum(comb(9, z) for z in range(1, h + 1)) + 36 + 30, *L.opened(25, 9, h, 40000)))
    ran = [r for r in map(json.loads, (Path(__file__).resolve().parent/"../../../benchmarks/rows/rime-earned.jsonl").read_text().splitlines())]; at = lambda what, row: next(r["value"] for r in ran if r["what"] == what and r["setting"].get("row") == row)
    less = lambda row: (at("bytes-keygen", row), at("in-bytes-keygen", row) - at("file-bytes", row))      # the row on bytes received counts the delivery of the file
    check("control: one seed for each set of five sends %.0f kB and receives %.0f, and for each set of three %.0f and %.0f, to the byte as the benchmark rows of rows 14 and 17 less the file" % tuple(x/1e3 for x in flat[5] + flat[3]), (flat[5], flat[3]) == (less(14), less(17)))
    check("each group of up to nine among 25 is sent to one member and has its dealer inside", got[2:].sum() == sent[2:].sum() == sum(comb(25, z) for z in range(2, 10)) and all(L.dealer(G, 8) in G and L.out_of(G, 8) != L.dealer(G, 8) for z in range(2, 6) for G in combinations(range(8), z)))
    print("3. first width | largest mass | log2 of the chance of a zero polynomial among 63:", "; ".join("%.1f | %.3f | %.1f" % (r, p, log2(63) + 256*log2(p)) for r in (.7, .6, .5) for p in [1/(1 + 2*sum(exp(-x*x/(2*r*r)) for x in range(1, 9)))]))
    print("4. T of N, h, other signers that a weight may name | equal start; starts that rise by rank, with one heavy signer, with half | one heavy signer kept: value, least and largest variance | share on copies of several signers")
    for T, N, h, top in ((7, 10, 2, 3), (7, 10, 4, 3), (17, 25, 7, 1)):
        r = np.arange(T); x = [ranked(T, N, h, top, s) for s in (np.ones(T), 1.5**r, np.where(r == 0, .01, 1), np.where(r < T//2, .05, 1))]; y = ranked(T, N, h, top, np.where(r == 0, .01, 1), False)
        print("  %d of %d, %d, %d | %s | %.3f, %.2f, %.2f | %.3f" % (T, N, h, top, "; ".join("%.4f" % v[0] for v in x), *y[:3], x[0][3])); check("each start ends at the equal split, and a heavy signer loses", max(abs(v[0] - x[0][0]) for v in x) < 1e-3 and y[0] > x[0][0])
    check("control: the equal split returns the least factor 1.86 at 7 of 10 on fours", abs(ranked(7, 10, 4, 3, np.ones(7))[0] - 1.86) < .006)
    print("5. kB sent; received (attempts; M; K; D) at 17 of 25, at two bits lost and at the level | by the formulas, bits lost on MLWE")
    def row(m, how, pr, P, lost):
        k = dict(check="none", filters=RE.FILTERS[3:4], admit=(.96,)) if not how else dict(check="sample", n=how, filters=RE.FILTERS[3:4], admit=(.987,))
        return min((NR.price(87, 17, 25, 44, ((pr, lost),), P, m0=m, wide=320, only=(s1, 42000, 21000 if how else 22000, 65000, 41), fine=200 if how else 180, **k) for s1 in (118000, 121000)), key=lambda r: r["kB"])
    show = lambda r: "%.0f; %.0f (%.0f; %.3f; %d; %d)" % (r["kB"], r["down"], r["attempts"], exp(r["lm"]), r["K"], r["D"]); over = []
    for how in (0, 10**7):
        for h, (pr, P) in [(h, PAIRS[0]) for h in range(5, 10)] + [(7, x) for x in PAIRS[1:]]:
            x = [row(m0(K[h, "17"], 17), how, pr, P, lost) for lost in (2.0, round(P - 205.3, 1))]; e = [RE.exact(r, eps=(-1500, -60))["mlwe"] for r in x]; over += [a - r["L"] for a, r in zip(e, x)]
            print("  %s, h = %d, %s: %s and %s | %.1f, %.1f" % ("10^7 samples" if how else "no check", h, pr, *map(show, x), *e), flush=True)
            if (how, h, pr) == (0, 5, (.7, .45)): check("control: row 14 returns %.0f kB (511)" % x[0]["kB"], abs(x[0]["kB"]/511 - 1) < .01)
    print("6. h = 7, no check, two bits, each response seen alone: kB sent on the class for 17 and on the class for a mix:", "; ".join("%d signers %s" % (T, " and ".join("%.0f" % NR.price(87, T, 25, 44, (((.7, .45), 2.0),), 222.1, m0=m0(K[7, t], T), wide=320, g=9, check="none", filters=RE.FILTERS[3:4], admit=(.96,), only=o, fine=180)["kB"] for t, o in zip(L.MIX, os)))
          for T, os in ((17, ((121000, 42000, 22000, 65000, 41), (124000, 42000, 22000, 65000, 41))), (18, ((121000, 42000, 22000, 65000, 41),)*2), (19, ((118000, 40000, 21000, 65000, 34), (121000, 38000, 21000, 65000, 34))), (21, ((118000, 40000, 21000, 65000, 41),)*2))))
    print("7. h = 7, m_0 at 17, 19 and 21 signers and copies in a rest, if copies of up to g_0 parties serve several signers:", "; ".join("%d: %s; %d" % (g0, ", ".join("%.3f" % k.variance(T) for T in (17, 19, 21)), k.counts()[1]) for g0 in (3, 4, 5) for k in [L.Tuned(7, {17: 1}, g0)]))
    check("by the formulas no row loses over %.2f bit more than it aims at" % max(over), max(over) < .1)
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
