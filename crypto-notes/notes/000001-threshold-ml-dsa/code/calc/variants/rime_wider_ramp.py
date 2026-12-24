"""Rows of Rime on a ramp (proofs/rime-wider.md, sections 4 and 5): piece and noise variances and the weights of the
rest, for pair and triple estimates, over all holder sets or a random family of them.

Run: python3 rime_wider_ramp.py   (seconds; the family row runs a local search, and its lines number parties from 1)

Units: the hidden sum, given all estimates, keeps the variance of one hard key, 7.04^2 on s1 and 1.403^2 on s2. A
piece has variance v and an estimate of a group of s parties noise of variance n_s, both in those units. A party in a
signer set S subtracts from its share, for each of its groups of type (s, a), with a = the other members in S, the
weight beta[s, a] times the group's estimate. The weights minimise the variance e of what is left (the rest). Rust
reads v, n_s and beta as integers: variances of each part in squared steps of the grid 2^-10, and weights times 2^20.
Controls: e returns the values that rime_wider_ramp_matrices.py forms from explicit matrices, which this script reads
from its output: at f = T - 1 with pairs, and on the ramp with pairs. With pairs beside triples it returns the lesser
of the values that the matrices give for pairs alone and for triples alone.
A search for the split of precision stops within about 10^-7 of the optimum, at a point that moves with the rounding of
the processor. So the rows read the stored splits of SPLIT, and a control tests these against the search.
"""
import hashlib
import re
from math import comb, ceil
from pathlib import Path

import numpy as np
from scipy.optimize import minimize


def types(N, T, sizes):
    """The types (s, a) of a party's groups, how many it has of each, and F[type][j]: how many groups of that type lie
    inside a piece that has j holders outside S (i in S)."""
    g, u = N - T + 1, N - T
    ks = np.arange(0, min(u, g - 1) + 1)
    out = []
    for s in sizes:
        for a in range(s):
            b = s - 1 - a
            count = comb(T - 1, a) * comb(u, b)
            if count:
                out.append(((s, a), count, [comb(g - 1 - j, a) * comb(j, b) for j in ks]))
    return ks, out


# The share of precision that pieces take at the optimum. The largest groups take the rest, and pairs beside triples 10^-14.
SPLIT = {(7, 5, 2, 2): 0.7862195267, (10, 7, 3, 2): 0.3841727585, (25, 17, 8, 2): 0.1598968267, (10, 7, 3, 2, 3): 0.1699216688,
         (13, 9, 4, 2, 3): 0.1240588166, (19, 13, 6, 2, 3): 0.0842367091, (25, 17, 8, 2, 3): 0.0716199648}


def optimum(N, T, f, sizes, seeds=4, split=SPLIT):
    """v, n_s, beta and e for all holder sets, at the stored split if there is one."""
    g, u, n = N - T + 1, N - T, N - f
    hidden = comb(n, g)
    ks, ty = types(N, T, sizes)
    w = np.array([comb(u, j) * comb(T - 1, g - 1 - j) for j in ks], float) / hidden
    x = 1 / (g - ks)
    F = np.array([t[2] for t in ty], float)
    cnt = np.array([t[1] for t in ty], float)
    place = [sizes.index(t[0][0]) for t in ty]
    cost = np.array([comb(g, s) ** 2 / comb(n, s) for s in sizes])

    def parts(p):
        gam, noise = 1 / p[0], cost / np.maximum(p[1:], 1e-300)
        G = gam * (F * w) @ F.T + np.diag([cnt[r] * noise[place[r]] for r in range(len(ty))])
        c = gam * (F * w) @ x
        beta = np.linalg.solve(G, c)
        return gam, noise, beta, gam * (w * x * x).sum() - c @ beta

    if (N, T, f, *sizes) in split:
        share = split[N, T, f, *sizes]
        p = np.array([share] + [1e-14] * (len(sizes) - 1) + [1 - share])
    else:
        shares = lambda y: np.exp(y - y.max()) / np.exp(y - y.max()).sum()
        p = shares(min((minimize(lambda y: parts(shares(y))[3], np.random.default_rng(s).normal(size=len(sizes) + 1),
                                 method="Nelder-Mead", options=dict(xatol=1e-6, fatol=1e-12, maxiter=8000))
                        for s in range(seeds)), key=lambda r: r.fun).x)
    gam, noise, beta, e = parts(p)
    return dict(v=gam / hidden, noise=dict(zip(sizes, noise)), beta={t[0]: b for t, b in zip(ty, beta)}, e=e)


def family(N, T, m):
    """m holder sets of g parties, from SHAKE256 on the name of the row: each set takes the first g distinct values
    below N of the stream of bytes, reading each byte below 256 - 256 mod N."""
    g = N - T + 1
    stream = hashlib.shake_256(b"rime-wider/family" + bytes([T, N]) + m.to_bytes(4, "little")).digest(64 * m * g)
    top, at, out = 256 - 256 % N, 0, []
    for _ in range(m):
        held = []
        while len(held) < g:
            b = stream[at]
            at += 1
            if b < top and b % N not in held:
                held.append(b % N)
        out.append(sorted(held))
    return out


def on_family(N, T, f, sets, tries=6, seed=1):
    """Pair estimates on a family: weights from the symmetric optimum, then the piece and noise variances scaled so
    that the worst corrupt set found (fewest hidden pieces, then the hidden variance given all estimates) keeps one
    hard key. No certificate over all corrupt sets: a local search finds the worst. e is the largest rest that a local
    search finds among the signer sets of the first party."""
    rng = np.random.default_rng(seed)
    g, u, n = N - T + 1, N - T, N - f
    B = np.zeros((len(sets), N), bool)
    for r, s in enumerate(sets):
        B[r, s] = True
    sym = optimum(N, T, f, [2])
    gam = sym["v"] * comb(n, g)
    mean_hidden = len(sets) * comb(n, g) / comb(N, g)
    v, n2 = gam / mean_hidden, sym["noise"][2]

    def hidden_variance(C):
        hid = B[~B[:, C].any(1)]
        keep = [j for j in range(N) if j not in C]
        X = hid[:, keep].astype(np.float64)
        iu = np.triu_indices(n, 1)
        P = X[:, iu[0]] * X[:, iu[1]]
        c = P.sum(0) * v
        G = (P.T @ P) * v + n2 * np.eye(len(c))
        return len(hid) * v - c @ np.linalg.solve(G, c)

    def search(score, size, pool, sign):
        best = None
        for _ in range(tries):
            cur = list(rng.choice(pool, size, replace=False))
            s = score(cur)
            moved = True
            while moved:
                moved = False
                for a in range(size):
                    for b in pool:
                        if b not in cur:
                            c2 = cur[:a] + [b] + cur[a + 1:]
                            s2 = score(c2)
                            if sign * s2 > sign * s:
                                cur, s, moved = c2, s2, True
            if best is None or sign * s > sign * best[0]:
                best = (s, cur)
        return best

    count = lambda C: int((~B[:, C].any(1)).sum())
    least, worst = search(count, f, list(range(N)), -1)
    pv = hidden_variance(worst)
    ks = np.arange(g)
    X = np.stack([g - 1 - ks, ks], 1).astype(float)
    ab = np.array([sym["beta"][(2, 1)], sym["beta"][(2, 0)]])
    r2 = (1 / (g - ks) - X @ ab) ** 2
    noisy = ab[0] ** 2 * (T - 1) * n2 + ab[1] ** 2 * u * n2
    own = B[B[:, 0]]
    rest = lambda A: v * r2[own[:, A].sum(1)].sum() + noisy
    rmax, _ = search(rest, u, list(range(1, N)), 1)
    return dict(v=v / pv, noise={2: n2 / pv}, beta={(2, 1): ab[0], (2, 0): ab[1]}, e=rmax / pv,
                least_hidden=least, mean_hidden=mean_hidden, worst_set=sorted(worst))


def hidden_of(N, T, f, sets, r, C):
    """The hidden sum's variance, in hard keys, for the corrupt set C under the row r of on_family."""
    g, n = N - T + 1, N - f
    B = np.zeros((len(sets), N), bool)
    for k, s in enumerate(sets):
        B[k, s] = True
    v, n2 = r["v"], r["noise"][2]
    hid = B[~B[:, C].any(1)]
    keep = [j for j in range(N) if j not in C]
    X = hid[:, keep].astype(np.float64)
    iu = np.triu_indices(n, 1)
    P = X[:, iu[0]] * X[:, iu[1]]
    c = P.sum(0) * v
    G = (P.T @ P) * v + n2 * np.eye(len(c))
    return len(hid) * v - c @ np.linalg.solve(G, c)


def integers(r, scale=1.0):
    """v and the noises of each part in squared steps of the grid 2^-10, and the weights times 2^20. The piece variances are
    rounded up, so that the hidden sum keeps its full variance; scale multiplies piece and noise variances alike,
    which leaves the weights as they are."""
    hard = (7.04 ** 2, 1.403 ** 2)
    grid = 2 ** 20
    parts = lambda x, up: [(ceil if up else round)(x * scale * h * grid) for h in hard]
    return dict(v=parts(r["v"], True), noise={s: parts(x, False) for s, x in r["noise"].items()},
                beta={k: round(b * 2 ** 20) for k, b in r["beta"].items()})


def control(text, got, want):
    same = len(got) == len(want) > 0 and all(abs(a - b) < 0.00006 for a, b in zip(got, want))
    print(f"control, {text}:", ", ".join(f"{a:.4f}" for a in got), "as from the matrices" if same else "DIFFERENT from the matrices")


matrices = Path(__file__).with_name("rime_wider_ramp_matrices.out").read_text()
rows = [[float(x) for x in m] for m in re.findall(r"^(\d+) of (\d+), f = (\d+) \|.*\| [\d.]+, ([\d.]+), ([\d.]+)$", matrices, re.M)]
control("f = T - 1 with pairs", [optimum(N, T, T - 1, [2])["e"] for T, N in ((3, 5), (4, 7), (5, 9), (7, 10))],
        [float(x) for x in re.search(r"7 of 10: ([\d., ]+);", matrices)[1].split(",")])
control("the ramp with pairs", [optimum(int(N), int(T), int(f), [2])["e"] for T, N, f, *_ in rows], [r[3] for r in rows])
control("the ramp with pairs beside triples", [optimum(int(N), int(T), int(f), [2, 3])["e"] for T, N, f, *_ in rows],
        [min(r[3:]) for r in rows])
found = {k: optimum(*k[:3], list(k[3:]), split={}) for k in SPLIT}
near = lambda split: [abs(r["e"] - found[k]["e"]) < 1e-11 and abs(r["v"] / found[k]["v"] - 1) < 1e-6 for k in SPLIT for r in [optimum(*k[:3], list(k[3:]), split=split)]]
print(f"control, stored splits that meet the search (e within 10^-11, v within 10^-6): {sum(near(SPLIT))} of {len(SPLIT)},",
      f"and {sum(near({k: x + 1e-5 for k, x in SPLIT.items()}))} if each moves by 10^-5" + ("" if all(near(SPLIT)) else ": MISSED"))
for T, N, f, sizes in ((5, 7, 2, [2]), (7, 10, 3, [2]), (7, 10, 3, [2, 3]), (9, 13, 4, [2, 3]), (13, 19, 6, [2, 3]),
                       (17, 25, 8, [2, 3])):
    r = optimum(N, T, f, sizes)
    print(f"{T} of {N}, f = {f}, sizes {sizes}: e {r['e']:.4f}; v {r['v']:.6g}; noise "
          + ", ".join(f"{s}: {x:.6g}" for s, x in r["noise"].items()) + "; beta "
          + ", ".join(f"{k}: {b:.6g}" for k, b in sorted(r["beta"].items())))
    print("   integers", integers(r))
# The local search does not certify the family row. The listing of all 1,081,575 corrupt sets in rime_wider_checks.py
# finds four whose hidden sum keeps a variance below 1, the least at parties 4, 9, 12, 16, 18, 19, 21 and 22 (numbered
# from 1); scaling every variance by 1.011 lifts it. The lines below check that set.
FAMILY_SCALE = 1.011
for T, N, f, m in ((17, 25, 8, 30000),):
    sets = family(N, T, m)
    r = on_family(N, T, f, sets)
    print(f"{T} of {N}, f = {f}, family of {m} holder sets, pairs: e {r['e']:.4f} (the largest that a local search finds for party 1,"
          f" before the factor {FAMILY_SCALE}; rime_wider_checks.py has all parties); hidden pieces: mean {r['mean_hidden']:.0f},"
          f" least found by local search {r['least_hidden']} at parties {[int(c) + 1 for c in r['worst_set']]}")
    worst = [3, 8, 11, 15, 17, 18, 20, 21]
    x = hidden_of(N, T, f, sets, r, worst)
    print(f"   listed worst set {[c + 1 for c in worst]}: hidden variance {x:.5f}, times {FAMILY_SCALE}: "
          f"{FAMILY_SCALE * x:.5f}")
    print("   integers", integers(r, FAMILY_SCALE))
