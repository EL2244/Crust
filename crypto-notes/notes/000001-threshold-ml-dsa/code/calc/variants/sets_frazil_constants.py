"""Constants, tables, the test and the loss of Frazil on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-frazil.md).

Run:  python3 sets_frazil_constants.py   (about four minutes)

The sums are those of moulin_tables_constants.py. An entry of c s is an integer of size at most beta and tables are even, so section 3
runs over all shifts that can occur. The rows for ML-DSA-65 take the same two levers, and the controls return the figures of that file.
Section 9 gives the small terms in the proofs of Lemmas 5 and C and in the paragraph on sibling forms.
"""
import importlib.util
import sys
from math import ceil, comb, lcm, lgamma, pi

from _sets import Set
from _sets_frazil import FILTER, HOEFF, LEVELS, MAIN2, MAIN3, PRIME, ROW, SMOOTH
from _sets_frazil_math import *
from _sets_profile import BY_SET

bad, SETS, rng = [], {n: Set(n) for n in (44, 65, 87)}, np.random.default_rng(5)


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def factors(n):
    out, p = set(), 2
    while p * p <= n:
        while n % p == 0:
            out.add(p)
            n //= p
        p += 1
    return out | ({n} if n > 1 else set())


lucas = lambda P: next((g for g in range(2, 200) if pow(g, P - 1, P) == 1 and all(pow(g, (P - 1) // r, P) != 1 for r in factors((P - 1) // q) | {q})), None)
g0 = lambda r: (PRIME[r["set"]] - 1) // (2 * lcm(r["k1"], r["k"]) * q)
print("1. Primes, key tests and filters")
P = PRIME[44]
check(f"P = {(P - 1) // q:,} q + 1 has the primitive root {lucas(P)}; 3 and 5 each divide P - 1 once, and 2 lcm(k_1, k_2) q divides it on all rows; 17 strings of eight bytes all miss with 2^{17 * log2((2 ** 64 - 1) % P / 2 ** 64):.0f}",
      lucas(P) and all((P - 1) % d == 0 and (P - 1) // d % d for d in (3, 5)) and all((P - 1) % (2 * lcm(r["k1"], r["k"]) * q) == 0 for r in ROW.values()))
check("control: the test refuses P + 2 q", not lucas(PRIME[44] + 2 * q))
for name, S in SETS.items():
    G1, G2 = correlations(S, rng)
    for (a, b), (x, y), nu in {(r["weights"], r["caps"], r["nu"]) for r in ROW.values() if r["set"] == name}:
        g = a * G1 + b * G2
        rate = float(((g[:, 0] <= x) & ((g[:, 1:] ** 2).sum(1) <= y)).mean())
        y1 = S.ETA ** 2 * 256 * (a * S.L + b * S.K)
        check(f"ML-DSA-{name}, weights {a} and {b}: caps {x:,} and {y:,} give nu_0 = {nu:,}, and {rate:.3f} of stock keys pass; Y_1 <= {y1:,}, Y_2 < 2^{log2(127 * y1 * y1):.1f}",
              rate > 0.987 and S.TAU * x + 2 * sqrt(FILTER[name] * y) <= a * nu * nu and 127 * y1 * y1 < PRIME[name])
    c = np.zeros((100000, 1, 256))
    np.put_along_axis(c[:, 0], np.argsort(rng.random((100000, 256)), 1)[:, :S.TAU], rng.choice([-1.0, 1.0], (100000, S.TAU)), 1)
    cc = np.concatenate([auto(c[i:i + 20000]) for i in range(0, 100000, 20000)])[:, :128]
    gam, fair, skew = auto(np.rint(2 * np.cos(np.pi * 5 * np.arange(256) / 256))[None])[:128], (cc[:, 1:] ** 2).sum(1) <= FILTER[name], cc[:, 1] > 0
    mean = lambda keep: float((S.TAU * gam[0] + 2 * cc[keep, 1:] @ gam[1:]).mean() / (S.TAU * gam[0]))
    check(f"   {fair.mean():.3f} of challenges are admitted, and 16 all miss with {(1 - fair.mean()) ** 16:.0e}; on one tone the mean of |c s|^2 is {mean(fair):.3f} times tau |s|^2, and {mean(skew):.3f} under a filter that the Galois group does not keep (control)",
          abs(mean(fair) - 1) < 0.012 and abs(mean(skew) - 1) > 0.05)

print("\n2. Tables on half-integers: variance, t, index bits | leading bits kept, last magnitude with mass, log2 of the rest | gates, and rounds with the place for u, in one block")
Wire, draw, seen = V["Wire"], V["draw"], set()
for r in ROW.values():
    for i in (0, 1):
        key = (r["t"][i], r["var"][i], r["m"][i], r["idx"][i], 1)
        if key in seen:
            continue
        seen.add(key)
        (m, bits, lead, _), (t, var, w, idx, _) = rows_table(*key), key
        rows, V["IDX"][0], n = deal(m, t, 2 ** idx), idx, r["n"]
        Wire.gates, sg = 0, Wire(rng.integers(0, 2, 4000, dtype=np.uint8))
        res, true = draw(rows, t, w, 1, 4000, sg)
        junk = lambda e: rng.integers(0, 8, 4000) << e      # a lift modulo 2^e is known up to multiples of 2^e
        x = 1 + sum((b.v.astype(np.int64) + junk(n - j)) << (j + 1) for j, b in enumerate(res)) - ((sg.v.astype(np.int64) + junk(n - w)) << (w + 1))
        want, norm = (2 * true + 1) * (1 - 2 * sg.v.astype(np.int64)), sum(mexp(-(x_ + mpf(1) / 2) ** 2 / (2 * frac(var))) for x_ in range(-200, 201))
        exact = [2 * mexp(-(j + mpf(1) / 2) ** 2 / (2 * frac(var))) / norm * 2 ** bits for j in range(len(m))]
        old = sum((b.v.astype(np.int64) + junk(n - j)) << j for j, b in enumerate(res)) - (2 ** w - 1) * (sg.v.astype(np.int64) + junk(n - w))
        check(f"{var}, {t}, {idx} | {lead}, {max(j for j, y in enumerate(m) if y)}, {float(mp.log((m[0] - exact[0]) / 2 ** bits, 2)):.1f} | {Wire.gates}, {max(b.r for b in res) + 1}",
              ((x - want) % 2 ** (n + 1) == 0).all() and back(rows, t, len(m)) == list(m) and Wire.gates == gates(t, w, idx) and all(a <= b for a, b in zip(m[1:], exact[1:]))
              and not ((old - true * (1 - 2 * sg.v.astype(np.int64))) % 2 ** n == 0).all())
print("   each line also holds the control: on integers, a sign that is lifted to these few bits gives false values")
ripple = {k: sum(c * 4.01 * exp(-2 * pi * pi * v) for c, v in zip((256 * SETS[k[0]].L, 256 * SETS[k[0]].K), r["v"])) for k, r in ROW.items()}
check("the factor on Chernoff's bounds exceeds 1 by at most 2^%.1f" % log2(max(ripple.values())), max(ripple.values()) < 2.0 ** -40)

print("\n3. The tables under the test. row | log2 of psi / nu^2 for the wide and the narrow part | log2 of |N - 1|, of the largest sum of psi, of Xi in the mean and of Xi for each c")
x = both(SETS[65], MAIN3[0], (256,), (1, 98, 147, 196))
y = [log2(x[0][1][256]), log2(x[1][1][256])] + [log2(v) for v in xi(SETS[65], MAIN3[0], x, 256)]
check("control: row 3 of the main file gives %.1f, %.1f | %.1f, %.1f, %.1f, its printed -82.8, -81.1 | -53.0, -59.6, -61.5" % tuple(y), all(abs(u - v) < 0.06 for u, v in zip(y, (-82.8, -81.1, -53.0, -59.6, -61.5))))
PART, done = {}, {}
for k, r in ROW.items():
    S, o, key = SETS[k[0]], r["alpha"], (k[0], r["k"], r["var"])
    PART[k] = done[key] = done.get(key) or both(S, r, (o,), range(1, S.BETA + 1), reach=90)
    off, most, avg = xi(S, r, PART[k], o)
    check(f"{r['row']}, order {o} | {log2(PART[k][0][1][o]):.2f}, {log2(PART[k][1][1][o]):.2f} | {log2(off):.2f}, {log2(most):.2f}, {log2(avg):.2f}, {log2(xi(S, r, PART[k], o, False)[2]):.2f}", off < 2.0 ** -46)

print("\n4. The test. row | steps | g_0 | B | circle in nats and over B | level | log2 of the lack, of the coin's error | for 4, 715, 24,310, 31,824, 1,081,575 and 5,200,300 seeds: margin, log2 of the chance below the far end, mean pass, log2 eps_t | bits lost")
SIZES, EPS = (4, 715, 24310, 31824, 1081575, 5200300), {}
geo = lambda r, n0, **k: geometry(SETS[r["set"]], r, n0, PRIME[r["set"]], FILTER[r["set"]], HOEFF[r["set"]], **k)
g = geometry(SETS[65], MAIN3[0], 1081575, 60392640 * q + 1, 1250, 10.9)
e = coin(g["L"], 128, 4) + g["hid"]
check("control: row 3 of the main file among 1,081,575 seeds: %.4f, %.0f, %.3f, %.1f and %.3f bits at 2^-192, its printed 0.0040, -164, 0.582, -42.5 and 0.919" % (g["eta"], g["wrap"], g["mean"], log2(e), lost(g["p0"], g["lack"], e, *xi(SETS[65], MAIN3[0], x, 256)[::2], 256, 192)),
      abs(g["mean"] - 0.582) < 6e-4 and abs(lost(g["p0"], g["lack"], e, *xi(SETS[65], MAIN3[0], x, 256)[::2], 256, 192) - 0.919) < 0.01)
for k, r in ROW.items():
    gs = [geo(r, n0, p2=101) for n0 in SIZES]
    g, err, o = gs[0], coin(gs[0]["L"], r["G"], r["k0"]), r["alpha"]
    EPS[k] = eps = max(err + v["hid"] for v in gs)
    off, _, avg = xi(SETS[k[0]], r, PART[k], o)
    a, b = (max(lost(v["p0"], v["lack"], eps, off, avg, o, lv) for v in gs) for lv in LEVELS[k[0]])
    check(f"{r['row']} | {g['d1']:.0f}, {g['d2']:.0f} | {g0(r):,} | {g['B']:.5f} | {g['L']:.4f}, {g['L'] / g['B']:.1f} | {g['top']:.4f} | {log2(max(v['lack'] for v in gs)):.2f}, {log2(err):.1f} | "
          + "; ".join(f"{v['eta']:.4f}, {v['wrap']:.0f}, {v['mean']:.3f}, {log2(err + v['hid']):.1f}" for v in gs) + f" | {a:.3f} at 2^-{LEVELS[k[0]][0]}, {b:.3f} at 2^-{LEVELS[k[0]][1]}; largest pass {g['p0']:.3f}; W_0^2 {g['W2']:,}, sizes {g['W1']:.0f}",
          max(v["wrap"] for v in gs) < -160 and b < 1)
# the bounds as the text prints them: |N - 1|, Xi, its mean, the lack, eps_t, the far end, the largest pass, and the two losses
SAID = {(44, 3): (48.1, 59.7, 60.2, 67.9, 43.1, 177, .672, .85, .94), (44, 2): (52.3, 58.5, 59.4, 67.9, 41.9, 162, .671, .83, .90), (44, "2f"): (52.3, 58.5, 59.4, 67.9, 41.9, 234, .671, .83, .90),
        (87, 3): (46.3, 58.8, 59.45, 69.2, 42.2, 339, .658, .79, .96), (87, 2): (46.3, 58.8, 59.45, 69.2, 40.9, 163, .658, .80, .96), (87, "2f"): (46.3, 58.8, 59.45, 69.2, 40.9, 237, .658, .80, .96),
        (65, 3): (49.1, 61.5, 62.0, 67.8, 41.2, 700, .589, .69, .94), (65, 2): (49.1, 61.5, 62.0, 67.8, 39.9, 370, .589, .70, .95), (65, "2f"): (49.1, 61.5, 62.0, 67.8, 39.9, 510, .589, .70, .95)}
SAID.update({(n, x): SAID[n, 2][:4] + (42.2, far) + SAID[n, 2][6:] for n in (44, 87) for x, far in (("3s", 280), ("3u", 200))})
for k, (n1, x1, x2, la, et, far, p0, a, b) in SAID.items():
    r, gs = ROW[k], [geo(ROW[k], n0, p2=101) for n0 in SIZES]
    off, _, avg = xi(SETS[k[0]], r, PART[k], r["alpha"])
    got = [lost(p0, 2 ** -la, 2 ** -et, 2 ** -n1, 2 ** -x2, r["alpha"], lv) for lv in LEVELS[k[0]]]
    check(f"{r['row']}: the printed bounds hold, with the far end at 2^{max(v['wrap'] for v in gs):.1f}, and they lose {got[0]:.3f} and {got[1]:.3f} bit",
          off <= 2 ** -n1 and xi(SETS[k[0]], r, PART[k], r["alpha"], False)[2] <= 2 ** -x1 and avg <= 2 ** -x2 and max(v["lack"] for v in gs) * 1.0001 <= 2 ** -la and EPS[k] <= 2 ** -et
          and max(v["wrap"] for v in gs) < -far - 0.01 and gs[0]["p0"] < p0 and got[0] <= a and got[1] <= b)
print("   two rounds at p' = 101, 151 and 211 among 1,081,575 seeds, mean pass and far end:", {k[0]: ["%.3f, %.0f" % (v["mean"], v["wrap"]) for p in (101, 151, 211) for v in [geo(r, 1081575, p2=p)]] for k, r in ROW.items() if k[1] == 2})
print("   Hoeffding's bound over 2^19 items, log2:", {n: round(1 - 2 * h * h / log(2) + 19, 1) for n, h in HOEFF.items()})

print("\n5. What a further saving loses, on the rows in three rounds and five sizes of an entry: bits at the higher level, at the best of five orders (the last cell at the order of the row)")
for name in (44, 87):
    r, S = ROW[name, 3], SETS[name]
    g, few, orders, res = geo(r, 1081575), (1, S.BETA // 2, 3 * S.BETA // 4, 7 * S.BETA // 8, S.BETA), (192, 256, 320, 384, 512), {}
    for label, new, kw in (("as printed", {}, {}), ("no mean over c", {}, dict(mean=False)), ("t_1 - 2", dict(t=(r["t"][0] - 2, r["t"][1])), {}), ("t_2 - 2", dict(t=(r["t"][0], r["t"][1] - 2)), {}),
                           ("s_2 - 0.1", dict(s=(r["s"][0], round(r["s"][1] - 0.1, 2))), {}), ("t_2 - 12", dict(t=(r["t"][0], r["t"][1] - 12)), {}), ("s_2 - 0.4", dict(s=(r["s"][0], round(r["s"][1] - 0.4, 2))), {})):
        row = dict(r, **new)
        parts = both(S, row, orders, few, reach=90)
        res[label] = min((lost(g["p0"], g["lack"], EPS[name, 3], xi(S, row, parts, o)[0], xi(S, row, parts, o, **kw)[2], o, LEVELS[name][1]), o) for o in orders)
    h = geo(r, 1081575, level=r["level"] - 0.2)
    print(f"   ML-DSA-{name}: " + "; ".join("%s %.3g (%d)" % (a, *b) for a, b in res.items()) + "; the level less 0.2 B %.3g, at a pass of %.3f for %.3f" % (lost(h["p0"], h["lack"], EPS[name, 3], *xi(S, r, PART[name, 3], r["alpha"])[::2], r["alpha"], LEVELS[name][1]), h["mean"], g["mean"]))
    check("   controls: twelve bits fewer in the narrow table, or a hidden variance that is 0.4 lower, lose over five bits", min(res["t_2 - 12"][0], res["s_2 - 0.4"][0]) > 5)

print("\n6. Matrices, the coin and the challenge")
spec = importlib.util.spec_from_file_location("rime_renyi", HERE.parent / "rime" / "_renyi.py")
sys.path.insert(0, str(HERE.parent / "rime"))
renyi = importlib.util.module_from_spec(spec)
spec.loader.exec_module(renyi)
rime = importlib.import_module("_mldsa").SETS
SHARE = 0.06      # a lower bound on the share of admitted challenges, checked in section 9
for name, S in SETS.items():
    w = {44: 930, 65: 1183, 87: 941}[name]
    mean, cell = renyi.log2_dual_mean(rime[name], w, SMOOTH[name][0] // w ** 2), S.CELLS * (256 if name == 44 else 1024)
    short = (2 * (2 * S.G2 + 2 * q / cell) + 1) / q
    hit = np.logaddexp2(256 - 128 * S.L * log2(9), 128 * S.K * log2(short))
    ways = S.TAU + (lgamma(257) - lgamma(S.TAU + 1) - lgamma(257 - S.TAU)) / log(2)
    over = log2(max(xi(S, r, PART[k], r["alpha"], False)[2] for k, r in ROW.items() if k[0] == name)) + log2(2 / SHARE) + log2(322 * log(2) / 2) / 2 - 4 * S.CT
    check(f"ML-DSA-{name}: a matrix is not good with 2^{mean + 111:.0f}; two shifts collide with 2^{hit:.0f}, so the largest mass is 2^{hit / 2:.0f} in the mean; two offsets agree with 2^{30 + 256 * S.K * log2(short):.0f}; "
          f"2^{ways:.1f} challenges; over the table of the hash on {S.CT} bytes the mean of Xi moves by under 2^{over:.0f}, but for 2^-320; short entries are a share of {short:.4f}", mean + 111 < -217 and over < -178 and hit / 2 < -640 and (name != 65 or -890 < hit / 2 < -880))

print("\n7. Noise. row; h | wide part Chain(m; a), deviation | narrow part")
keys = (HERE / "moulin_cores_keys.py").read_text()
exec("chain = [1, 6]" + keys.split("chain = [1, 6]")[1].split("worst, holds")[0])
for name, S in SETS.items():
    w1 = w2 = draws = m1 = m2 = 0
    holds = True
    for k, r in ROW.items():
        if k[0] != name:
            continue
        g, n = geo(r, 715, p2=101), r["n"] + 1
        for h in range(1, 25):
            a, b = (fit(2 ** n * sqrt((s * d * d + v) / h)) for s, d, v in zip(r["s"], (g["d1"], g["d2"]), SMOOTH[name]))
            w1, w2, holds, draws, m1, m2 = max(w1, a[3]), max(w2, b[3]), holds and a[4] and b[4], max(draws, 256 * (S.L * (a[0] + 1) + S.K * (b[0] + 1))), max(m1, a[0]), max(m2, b[0])
            if h in (1, 5) and name != 65:
                print(f"   {r['row']}; {h} | ({a[0]}; {a[1]:,}), {a[2] / 2 ** n:.0f} | ({b[0]}; {b[1]:,}), {b[2] / 2 ** n:.0f}")
    one = 256 * (S.L * w1 + S.K * w2)
    check(f"ML-DSA-{name}: all chains for h = 1 to 24 meet the conditions, with m <= {m1} and {m2}; at most {draws:,} draws; one party's noise costs 2^{log2(one):.2f}, and that of 25 over 2^65 attempts 2^{log2(25 * one) + 65:.1f} nat", holds and one < 2.0 ** -87.9 and m1 <= 11 and m2 <= 10)

print("\n8. Key generation: a digit on five values from a fifth power")
P = PRIME[44]
e5, zeta = pow(5, -1, (P - 1) // 5), pow(lucas(P), (P - 1) // 5, P)
value = {0: 0, 1: 1, 4: -1, 2: 2, 3: -2}
lam = [pow(5, -1, P) * sum(value[i] * pow(zeta, -i * j % 5, P) for i in range(5)) % P for j in range(5)]
got, joint = [], {}
for _ in range(20000):
    a = int(rng.integers(1, P))
    y = pow(a, 5, P)
    c = pow(y, e5, P)
    s = sum(lam[j] * pow(a, j, P) * pow(c, -j, P) for j in range(1, 5)) % P
    got.append(s if s < 3 else s - P)
y = pow(12345, 5, P)
fibre = sorted((sum(lam[j] * pow(12345 * pow(zeta, i, P), j, P) * pow(pow(y, e5, P), -j, P) for j in range(1, 5)) + 2) % P - 2 for i in range(5))
check(f"c = y^{e5:,}; zeta = {zeta:,}; lambda_1 = {lam[1]:,}, lambda_2 = {lam[2]:,}, lambda_0 = 0, lambda_3 = -lambda_2 and lambda_4 = -lambda_1; counts {[got.count(v) for v in range(-2, 3)]}; the five roots of one y give {fibre}",
      lam[0] == 0 and (lam[1] + lam[4]) % P == 0 == (lam[2] + lam[3]) % P and fibre == [-2, -1, 0, 1, 2] and all(abs(got.count(v) - 4000) < 240 for v in range(-2, 3)))
check("control: modulo q no fifth root of unity but 1 exists", (q - 1) % 5 != 0)
top = P >> 40
six = {d: next(c for c in range(2, 99) if all(pow(c, (P - 1) // r, P) != 1 for r in factors(d))) for d in (4, 6)}
print(f"   P' = {top} 2^40; six candidates of nine bits hold fewer than two under {top} with {(1 - top / 512) ** 6 + 6 * top / 512 * (1 - top / 512) ** 5:.0e}; X^4 - {six[4]} and X^6 - {six[6]} are irreducible; the factor:",
      {n: "%.4f" % exp(256 * (S.L + S.K) * log(1 + 2 * S.ETA / 2 ** 26) + 2 * log(PRIME[n] / ((PRIME[n] >> 40) << 40))) for n, S in SETS.items()})

print("\n9. Small terms. Lemma 5: row | log2 of the gap from g_0 / P = (1 - 1/P) / 2 lcm(k_1, k_2) q, as a share of the circle and in nats | log2 of the largest sum of hidden errors in nats, in two rounds on the smaller primes")
hidden = lambda r, g, primes=SMALL: g["L"] * (2.0 ** -22 + (g["W1"] / prod(primes) if r["form"] == 2 else (SETS[r["set"]].TAU + 1) / 2 / PRIME[r["set"]]))
for k, r in ROW.items():
    g = geo(r, 4, p2=101)
    gap = r["weights"][0] * r["nu"] ** 2 / (2 * lcm(r["k1"], r["k"]) * q) / PRIME[k[0]]
    check(f"{r['row']} | {log2(gap):.1f}, {log2(gap * g['L']):.1f} | {log2(hidden(r, g)):.1f}", gap * max(1, g["L"]) < 2.0 ** -55 and hidden(r, g) < 2.0 ** -15)
check("control: on four of the five primes the hidden errors pass 2^-15 on each row in two rounds", all(hidden(r, geo(r, 4, p2=101), SMALL[1:]) > 2.0 ** -15 for r in ROW.values() if r["form"] == 2))
print("   Lemma C: the mean of the sum that the filter caps is binom(tau, 2) (1 - 1/255), since a pair of places at distance 128 adds nothing and other pairs add 1 in the mean")
for name, S in SETS.items():
    c = np.zeros((40000, 1, 256))
    np.put_along_axis(c[:, 0], np.argsort(rng.random((40000, 256)), 1)[:, :S.TAU], rng.choice([-1.0, 1.0], (40000, S.TAU)), 1)
    sums, mean = (np.concatenate([auto(c[i:i + 20000]) for i in (0, 20000)])[:, 1:128] ** 2).sum(1), comb(S.TAU, 2) * (1 - 1 / 255)
    err = sums.std() / sqrt(len(sums))
    check(f"ML-DSA-{name}: {mean:.1f}, and {sums.mean():.1f} +- {err:.1f} on 40,000 challenges; Markov's bound admits {1 - mean / FILTER[name]:.4f} under the cap {FILTER[name]:,}; control: tau^2 / 2 is missed",
          abs(sums.mean() - mean) < 4 * err and abs(sums.mean() - S.TAU ** 2 / 2) > 4 * err and 1 - mean / FILTER[name] >= SHARE)
print("   on ML-DSA-44 a stop at a call on one of 16 hash values over 2^65 attempts would cost 2^%d for a call, beside 2^%d in Lemma 3" % (4 + 65 - 8 * SETS[44].CT, 2 - BY_SET[44].ell))
print("   Sibling forms. Few signers: a kit costs two values of K and one of the field over P, a coin one of K, a blind three and one. Outside signers at 2^67 items: the terms in P^4 and in K")
for name, said in ((65, 252), (44, 188), (87, 252)):
    ell, P = BY_SET[name].ell, PRIME[name]
    d = BY_SET[name].degree(P)      # the degree over F_P, as in Table 1
    few, four, two = 6 * 2.0 ** -ell + 2 * float(P) ** -d, 2.0 ** 67 / (float(P) ** 4 - 2.0 ** 67), 2.0 ** 68 / (2.0 ** ell - 2.0 ** 67)
    check(f"ML-DSA-{name}: 2^{log2(few):.1f}, under 2^-{said} | 2^{log2(four):.1f} and 2^{log2(two):.1f}", few < 2.0 ** -said and four < 2.0 ** -128)
check("control: at the sizes of ML-DSA-44 the term of few signers passes 2^-252", 6 * 2.0 ** -BY_SET[44].ell > 2.0 ** -252)
sys.exit(1 if bad else 0)
