"""The key test, the tables, the test and the loss of Serac on ML-DSA-44 and ML-DSA-87 (proofs/other-sets-serac.md).

Run:  python3 sets_serac_table.py   (about six minutes)

Units and method are those of moulin_cores_table.py, whose functions this script takes. Section 3 runs over all shifts that can occur.
"""
import importlib
import sys
from math import ceil, floor, log2, sqrt
from pathlib import Path

from _sets_serac_table import P, SETS, TABLES, alias, challenges, keys, loss, moments, mpf, row, sums, table

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "rime"))
FORMS, log2_dual_mean = importlib.import_module("_mldsa").SETS, importlib.import_module("_renyi").log2_dual_mean

bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


print("1. The key test, the filter and good matrices: caps a on Gamma_0 and b on the sum of Gamma_i^2, with tau a + 2 sqrt(limit b) <= nu^2")
for name, s in SETS.items():
    (g0, g2), cc, (a, b) = keys(s["l"], s["eta"], 40000, 1), challenges(s["tau"], 400000, 2), s["caps"]
    rate, admit, mean = float(((g0 <= a + 0.5) & (g2 <= b + 0.5)).mean()), float((cc <= s["limit"]).mean()), log2_dual_mean(FORMS[name], s["w"], s["ratio"])
    check(f"{name}: nu {s['nu']}, a {a:,}, b {b:,}, limit {s['limit']:,}: {rate:.3f} of keys pass, {admit:.4f} of challenges; at ({s['ratio']} w^2, w^2), w = {s['w']}, a matrix is not good at 2^-111 with 2^{mean + 111:.1f}",
          s["tau"] * a + 2 * sqrt(s["limit"] * b) <= s["nu"] ** 2 and rate > 0.985 and abs(admit - s["admit"]) < 0.001)

print("\n2. Rows at the level 9.05 B: set, table, n, k | step | g | B | circle, nats and over B | log2 lambda_0 | far end, log2 of the chance below it | mean and largest pass | log2 of the error of a tail of E, of eps_t, of the known offset")
rows = {}
for name, s in SETS.items():
    for kind, n, scales in s["rows"]:
        for k in scales:
            r = rows[name, kind, n, k] = row(s["nu"], s["tau"], n, k, TABLES[kind]["var"], 9.05, P)
            print(f"   {name}, {kind}, {n}, {k} | {r['step']:.0f} | {330 * 2 ** 16 // k:,} | {r['B']:.5f} | {r['L']:.4f}, {r['L'] / r['B']:.1f} | {log2(r['lack']):.1f} | {r['far']:.1f} B, {r['wrap']:.0f} | {r['mean']:.3f}, {r['top']:.3f} | "
                  f"{log2(r['tail']):.1f}, {log2(r['eps']):.1f}, {log2(r['known']):.1f}")
            assert 330 * 2 ** 16 % k == 0 and r["known"] < 2.0 ** -17

print("\n3. All shifts 1 to beta: set, table, n, k | the largest order | log2 Xi at the order 2 and at this one | x with Xi <= a^2 2^-x up to this order | log2 |N - 1| | bits lost at two advantages (order)")
for kind, t in TABLES.items():
    w, rest = table(t["m"], t["t"], t["var"])
    check(f"{kind} table: the alias rule returns the masses; the remainder at 0 is 2^{log2(rest):.1f}, and the last magnitude with mass is {max(j for j, x in enumerate(w) if x)}", alias(w, t["t"])[2] == w)
found, most = {}, lambda name, kind, k: 512 if name == 44 and k < 64 else 2048 if (name, kind) == (87, "short") else 1024
for (name, kind, n, k), r in rows.items():
    s, t, top = SETS[name], TABLES[kind], most(name, kind, k)
    shifts = [mpf(x) / mpf(r["step"]) for x in range(1, s["tau"] * s["eta"] + 1)]
    xi, off = sums(s["nu"], r["step"], moments(t["m"], t["t"], t["var"], t["s"], shifts, (2, top)), shifts)
    x = -log2(xi[top] / (top * (top - 1)) + xi[2] / 2)
    a, b = (loss(r, {o: o * o * 2.0 ** -x for o in range(64, top + 1, 64)}, off, level) for level in s["levels"])
    found[name, kind, n, k] = x, off
    print(f"   {name}, {kind}, {n}, {k} | {top} | {log2(xi[2]):.1f}, {log2(xi[top]):.1f} | {x:.2f} | {log2(off):.1f} | {a[0]:.2f} ({a[1]}) at 2^-{s['levels'][0]}, {b[0]:.2f} ({b[1]}) at 2^-{s['levels'][1]}", flush=True)
check("control: on 65 at k = 320 the printed 81.6 and -69.7 return", abs(found[65, "long", 17, 320][0] - 81.6) < 0.06 and abs(log2(found[65, "long", 17, 320][1]) + 69.7) < 0.06)

print("\n4. One bound for all rows of a set with one largest order, rounded to half bits: x, log2 |N - 1|, log2 lambda_0, log2 eps_t, far end, largest pass | bits lost (order)")
for name, top, kinds in ((44, 1024, "long short"), (44, 512, "long"), (65, 1024, "long"), (65, 1024, "short"), (87, 2048, "short"), (87, 1024, "long")):
    s, mine = SETS[name], [key for key in rows if key[0] == name and most(name, key[1], key[3]) == top and key[1] in kinds]
    up = lambda v: ceil(2 * v) / 2
    x, off, lack, eps = floor(2 * min(found[k][0] for k in mine)) / 2, up(max(log2(found[k][1]) for k in mine)), up(max(log2(rows[k]["lack"]) for k in mine)), up(max(log2(rows[k]["eps"]) for k in mine))
    worst = dict(eps=2 ** eps, lack=2 ** lack, top=max(rows[k]["top"] for k in mine))
    res = [loss(worst, {o: o * o * 2.0 ** -x for o in range(64, top + 1, 64)}, 2 ** off, level) for level in s["levels"]]
    check(f"{name}, {kinds}, orders to {top}: {x}, {off}, {lack}, {eps}, {ceil(max(rows[k]['wrap'] for k in mine))}, {worst['top']:.3f} | " + ", ".join(f"{v:.4f} ({o}) at 2^-{level}" for (v, o), level in zip(res, s["levels"])), res[1][0] < 0.55)

print("\n5. Other choices for the short table on 87 at k = 220, on five shifts: variance, t, s | bits lost at 2^-256 (order)")
s, got = SETS[87], {}
for var, t, hid, drawn in (("3.2", 52, "2.4", None), ("3.2", 48, "2.4", None), ("3.2", 44, "2.4", None), ("3.2", 52, "2.2", None), ("3.2", 52, "1.8", None), ("3.6", 52, "2.4", None), ("4", 52, "2.4", None), ("3.2", 52, "2.4", "3.2001")):
    r = row(s["nu"], s["tau"], 16, 220, mpf(var), 9.05, P)
    shifts = [mpf(x) / mpf(r["step"]) for x in (7, 30, 60, 90, 120)]
    got[var, t, hid, drawn] = x = loss(r, *sums(s["nu"], r["step"], moments(4, t, mpf(var), mpf(hid), shifts, sorted({round(2 ** (i / 2)) for i in range(2, 23)}), drawn and mpf(drawn)), shifts), 256)
    print(f"   {var}, {t}, {hid}" + (f", a table at the variance {drawn}" if drawn else "") + " | %.3g (%d)" % x, flush=True)
main = got["3.2", 52, "2.4", None][0]
check("controls: a hidden variance of 1.8, a variance of 4 on sixteen magnitudes and a table at another variance lose over ten times the %.2f bit of the main case" % main,
      min(got["3.2", 52, "1.8", None][0], got["4", 52, "2.4", None][0], got["3.2", 52, "2.4", "3.2001"][0]) > 10 * main)
s, t, r = SETS[44], TABLES["long"], rows[44, "long", 16, 40]
x = sums(385, r["step"], moments(5, 60, t["var"], t["s"], [78 / mpf(r["step"])], (1024,)), [78 / mpf(r["step"])])[0][1024]
check("control: on 44 at k = 40 the order 1,024 is too large, with Xi at 2^%.0f" % log2(x), x > 2.0 ** -40)
r = row(843, 49, 16, 320, mpf("3.2"), 9.05, P)
check("control: on 65 a ring of 16 bits leaves the far end at %.1f B, with chance 2^%.0f" % (r["far"], r["wrap"]), r["wrap"] > -110)
sys.exit(1 if bad else 0)
