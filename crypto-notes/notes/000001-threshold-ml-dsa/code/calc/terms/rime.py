#!/usr/bin/env python3
"""Terms and side figures in the proofs for Rime: adaptive-rime, rime-answered, rime-deterministic, rime-earned, rime-earned-names and rime-earned-nearer.
Run, from code/: python3 calc/terms/rime.py      (under a minute; it imports earned_nearer_menus.py and so needs its packages)

Rows, losses and prices are read from the outputs and stores named at each part, or typed with their page. Nothing is priced here.
Each line ends with ok if the value meets the figure that the page prints."""
import importlib
import json
import re
import sys
from math import ceil, comb, e as E, exp, floor, log2, prod
from multiprocessing import Pool
from pathlib import Path

CALC, held = Path(__file__).resolve().parent.parent, []
find = lambda name: next(CALC.glob("*/" + name))
read = lambda name: find(name).read_text(encoding="utf-8")
num = lambda s: [float(x) for x in re.findall(r"-?\d+\.?\d*", s)]
def show(label, text, printed=None, holds=None):
    """printed: the page's figure, equal to text. holds: a test in its place."""
    ok = text == printed if holds is None else bool(holds); held.append(ok); print(f"  {label}: {text}  {'ok' if ok else 'MISSED'}")
span = lambda xs, f="%.1f": f % min(xs) + " to " + f % max(xs)
def gates(name):
    x = next(l for l in (CALC/"margins"/"tables.out").read_text(encoding="utf-8").splitlines() if l.startswith("| " + name + " |")); return float(x.split("|")[-4 if "unknowns" in x else -3])
P = {"rated": gates("Piece under two counts, width 5.19"), "stock": gates("ML-DSA-65, MLWE"), "stock 87": gates("ML-DSA-87, MLWE"),
     "wider": gates("Glaze's key on ML-DSA-87, late form†"), "narrower": gates("Glaze's narrower key, late form†")}
ST = {65: gates("ML-DSA-65, SelfTargetMSIS"), 87: 275.0}      # 275.0: rime-earned.md, under Tables 6 and 7
P42, LEVEL = 217.8, P["stock"]      # the widths (0.6, 0.42): glaze-narrower-key.md, section 4
print("Prices in gates (tables.out of calc/margins):", ", ".join(f"{k} {v}" for k, v in P.items()), f"| SelfTargetMSIS {ST[65]}, {ST[87]} | widths (0.6, 0.42) {P42}")

print("adaptive-rime.md, Theorem 4 (a): bits of P^E and of (sum over f < T of C(N, f))^E")
below = lambda T, N: sum(comb(N, f) for f in range(T))
show("3 of 5, released win: factor; bits at E = 2, 4", "%d; %.0f, %.0f" % (below(3, 5), 2*log2(below(3, 5)), 4*log2(below(3, 5))), "16; 8, 16")
show("4 of 7, E = 2: factors; bits", "%d, %d; %.1f, %.0f" % (comb(7, 3), below(4, 7), 2*log2(comb(7, 3)), 2*log2(below(4, 7))), "35, 64; 10.3, 12")

print("rime-answered.md, section 5: the answered win at 3 of 5 and 2^64 sessions (rime-answered.out; NIST's lines from margins.md, Table 9)")
out = read("rime-answered.out"); line = re.search(r"3 of 5\n.*\n  answered, 2\^64: gates (\S+) .*2\^64: (\S+); (\S+) ", out); g, d40, d64 = map(float, line.groups())
plateau = float(re.search(r"3 of 5, answered, 2\^64, the count: \S+ \| (\S+);", out).group(1))
show("bits over 143", "%.1f" % (g - 143), "0.8")
show("at the depths 2^40 and 2^64, between 117 and 181, and 93 and 157", f"{d40}, {d64}", holds=117 < d40 < 181 and 93 < d64 < 157)
show("adaptive, at the factor C(5, 2): bits; level", "%.1f; %.1f" % (log2(comb(5, 2)), g - log2(comb(5, 2))), "3.3; 140.5")
show("level at Q_g = 2^24; log2 of the runs at which the second plateau passes 1", "%.1f; %d" % (g - 24, ceil(-plateau)), "119.8; 20")

print("rime-answered.md, section 6: decoy flags on the 19 rows (M, c and K from rows.out of calc/rime; chance of a pick 0.9885 from rime-variants.md; a response has 3,680 bytes)")
names, rows = set(re.findall(r"^  (\d of \d) \|.*\|.*\|.*\|.*\|", out, re.M)), {}
mean = lambda K, p, f: sum(comb(K, j)*p**j*(1 - p)**(K - j)*f(j) for j in range(K + 1))
for l in (CALC/"rime"/"rows.out").read_text().splitlines():
    x = l.split(" | ")
    if x[0] == "65" and len(x) == 13 and x[1] in names:
        T, M, c, K = int(x[1][0]), float(x[3]), float(x[4]), int(x[12].split(",")[0]); own = 8/(M + 7); p, q = .9885/M**T, .9885*((M + 7)/(8*M))**T
        rows[x[1]] = dict(all=own**T, old=mean(K, p, lambda j: min(4, j)), new=own*mean(K, q, lambda j: min(8, j)),
                          f0=mean(K, p, lambda j: (1 - c)**min(4, j)), f1=mean(K, q, lambda j: (1 - c*own**T)**min(8, j)))
r = rows["3 of 5"]; show("rows", str(len(rows)), "19")
show("all can answer: 3 of 5; over the rows", "%.2f; %s" % (r["all"], span([x["all"] for x in rows.values()], "%.2f")), "0.64; 0.30 to 0.87")
show("responses of a signer at 3 of 5: with decoys, without; kB more", "%.1f, %.1f; %.1f" % (r["new"], r["old"], (r["new"] - r["old"])*3.68), "3.2, 2.3; 3.4")
show("ratio over the rows", span([x["new"]/x["old"] for x in rows.values()]), "1.1 to 2.1")
show("a session fails, without and with: 5 of 6; 4 of 7", "; ".join("%.2f, %.2f" % (rows[k]["f0"], rows[k]["f1"]) for k in ("5 of 6", "4 of 7")), "0.14, 0.16; 0.14, 0.19")
rise = max(x["f1"] - x["f0"] for k, x in rows.items() if k not in ("5 of 6", "4 of 7")); show("largest rise on the other rows, under 0.01", "%.3f" % rise, holds=rise < .01)

print("rime-deterministic.md: the premises, and the cost of a statement (320 calls for a nonce and 2 more: randomness-stateless-counts.out)")
show("least s with 2^(128 - s) <= 2^-101; log2 of the pairs of 2^128 calls over 2^512", "%d; %.0f" % (128 + 101, log2(comb(2**128, 2)) - 512), "229; -257")
show("calls at 5 of 5, K = 244", f"{320*244 + 2:,}", "78,082")
ntt = (5 + 6)*128*8 + 30*256; show("products modulo q for an image: 5 + 6 transforms of 1,024 butterflies and 30 of 256 products; cells", f"{ntt:,}; {6*256:,}", holds=round(ntt, -3) == 19000)

print("rime-earned.md, Tables 6 and 7 (rime_earned_costs.out, rows found by their M; shares of fit values from Table F2 of rime-earned-premises.md)")
print("  row | log2 calls | log2 plateau: MLWE, ST | at the mean number of calls: MLWE, ST | log2 of 2^-200 under the exponent")
costs, R6 = read("rime_earned_costs.out").splitlines(), {}
for no, M in enumerate("1.3969 1.4450 1.4845 1.5418 1.5305 1.6052 1.3978 1.3643 1.2129 1.1453 1.1490 1.2635 1.2985 1.3208 1.2938 1.4080".split(), 1):
    (x,) = [l.split(" | ") for l in costs if f" | {M} | " in l]; key = max((k for k in P if x[0].strip().startswith(k)), key=len); fm = 65 if key in ("rated", "stock") else 87
    T, N = num(x[0].split(",")[1]); G, (a, R, _), (lost, st) = num(x[3])[4], num(x[10]), num(x[11]); share = .0205 if fm == 65 else .0074 if "0.95" in x[3] else .0246
    inv = 1/(a*(1 - 1/R)); calls = lambda n: log2((2*G + n)*(N - T + 1)) + 44; at = lambda n: [y + (1 - inv)*(calls(n) + 18) for y in (lost - P[key], st - ST[fm])]
    R6[no] = r = dict(calls=calls(2**19), cap=at(2**19), mean=at(2/share), lift=lost - P[key]*(inv + 2**-14) - 200*(1 - inv), inv=inv, lost=lost)
    print("  %d | %.1f | %.1f, %.1f | %.1f, %.1f | %.0f" % (no, r["calls"], *r["cap"], *r["mean"], r["lift"]))
col = lambda f, keep=lambda n: True: [f(r) for n, r in R6.items() if keep(n)]
show("calls", "2^%.0f to 2^%.1f" % (min(col(lambda r: r["calls"])), max(col(lambda r: r["calls"]))), "2^63 to 2^66.2")
show("MLWE, rows 1 to 6", span(col(lambda r: r["cap"][0], lambda n: n < 7), "%.0f"), "-123 to -121")
x = max(col(lambda r: r["cap"][0], lambda n: n > 6)); show("MLWE, rows 7 to 16, under -124", "%.1f" % x, holds=x < -124)
show("SelfTargetMSIS, largest; at the mean number of calls, largest of both", "%.0f; %.0f" % (max(col(lambda r: r["cap"][1])), max(col(lambda r: max(r["mean"])))), "-126; -128")
x = max(col(lambda r: r["lift"], lambda n: n != 8)); show("2^-200 in the released win: row 8; the others, at most -165", "%.0f; %.1f" % (R6[8]["lift"], x), holds=round(R6[8]["lift"]) == -145 and x <= -165)

print("rime-earned.md, section 5: fewer corrupt parties")
classes = ((7, 10), (13, 19), (17, 25)); room = P["narrower"] - R6[14]["lost"] - LEVEL
show("log2 C(N - f, T - 1 - f) at f = 0", ", ".join("%.1f" % log2(comb(N, T - 1)) for T, N in classes), "7.7, 15.6, 21.0")
show("room on row 14; largest f at which the sum passes it", "%.1f; %d" % (room, max(f for f in range(17) if log2(comb(25 - f, 16 - f)) > room)), "16.3; 6")
show("Lemma S4, largest ceil((N - f)/g)", str(max(ceil(N/(N - T + 1)) for T, N in classes)), "3")

print("rime-earned-names.md, Theorem 1 (earned_names_costs.out, with its exponent and two bits; the second term is 2^55 W over the price)")
first = {int(n): (int(N), float(a), float(b)) for n, N, a, b in re.findall(r"row (\d+), \d+ of (\d+):.*ideal game 2\^(\S+), with the exponent and two bits 2\^(\S+)", read("earned_names_costs.out"))}
sums = [b + log2(N) for N, _, b in first.values()]; show("sums over all 13, 17 and 25 parties, at most -43, -39, -42", ", ".join("%.1f" % s for s in sums), holds=[ceil(s) for s in sums] == [-43, -39, -42])
show("log2 of the work at which the second term passes the first, sets 2 and 10", "%.0f, %.0f" % (first[2][1] - 55 + P["stock"], first[10][1] - 55 + P["stock 87"]), "100, 167")
show("the bound on set 2 at 2^128 gates", "%.0f" % (log2(2**first[2][1] + 2**(55 + 128 - P["stock"]))*(1 - R6[2]["inv"])*(1 - 2**-14) + 2), "-19")

print("rime-earned-nearer.md, checks on several rows (earned_nearer_menus.out and _earned_menus_rows.json)")
S = json.loads(read("_earned_menus_rows.json")); sys.path[:0] = [str(find("earned_nearer_menus.py").parent), str(CALC)]; EM = importlib.import_module("earned_nearer_menus")
menu = lambda c, key: EM.menu(c, "sample", key, "level")
def wide(j): return EM.MP.lost([EM.lifted(r) for r in menu(*j[:2])], j[2], 1024)["mlwe"]
for key, a, price, page, runs in (("0.45", 32, P["narrower"], "17.4 to 17.5", (1, 3)), ("0.42", 48, P42, "13.0 to 13.3", (1, 2))):
    with Pool(3) as pool: new = pool.map(wide, [(c, key, a) for c in EM.CLASSES], 1)
    six = map(float, re.findall(r"sample, %s, level:.*\| (\S+);" % key, read("earned_nearer_menus.out")))
    left = [[price - LEVEL - y - log2(prod(r["pp"] for r in menu(c, key))) for y in x] for c, *x in zip(EM.CLASSES, six, new, strict=True)]      # Q_g stands for one over the chance to pass
    show(f"second width {key}, order {a}, bits lost at R = 1,024", ", ".join("%.2f" % x for x in new), holds=span(new) == page)
    show(f"second width {key}, bits of room for runs at R = 6; at 1,024; runs", "%s; %s; %d, %d" % (*(span(v) for v in zip(*left)), *runs), holds=all(tuple(floor(2**x) for x in v) == runs for v in left))
four = [prod(r["pp"] for r in menu(c, "0.45")) for c in EM.CLASSES]
show("two runs fail at 0.84 each; three runs fail on four checks", "%.3f; %s" % (.16**2, span([(1 - p)**3 for p in four], "%.2f")), "0.026; 0.13 to 0.13")
hours = [25*comb(24, 16)*n*150e-9/3600*(.3*.96 + .04) for n in (1e6, 1e7)]      # the two classes of earned_nearer_sets_check.py
show("core-hours of a dealer for 25 parties", "%.0f, %.0f" % tuple(hours), holds=[round(hours[0], -1), round(hours[1], -2)] == [250, 2500])

print("rime-earned-nearer.md, condition (F0) of rime-earned-premises.md (_earned_nearer_rows.json; the first menu from _earned_menus_rows.json)")
slack = lambda r: r["pick"][0]*exp(r["lm"]*r["low"]) - r["pick"][1]
value = lambda r, x: (2**x - 1)//r["G"]*slack(r)
meets = lambda r, x=19: value(r, x) >= 1 and exp(r["lm"]) - 1 > 1/(E*(2**x - 1))
near = json.loads(read("_earned_nearer_rows.json")); late = [k for k, r in near.items() if not meets(r)]; r = near[late[0]]
show(f"rows among {len(near)} that need over 2^19 draws", ", ".join(late), "42|two|6|10000000.0")
show("its pick; M; k M - g; the left side at 2^19, 2^20, 2^21", "%d of %d; %.5f; %.4f; %s" % (*r["pick"], exp(r["lm"]), slack(r), ", ".join("%.2f" % value(r, x) for x in (19, 20, 21))), "9 of 11; 1.22252; 0.0027; 0.34, 0.69, 1.38")
show("log2 of the solver's calls at 2^21 and 2^19", ", ".join("%.0f" % (log2((2*r["G"] + 2**x)*9) + 44) for x in (21, 19)), "68, 66")
one = [S[f"6|17|{s}|none|0.45|two"] for s in (17, 18, 19, 20, 21, 23, 25)]; show("the first menu, least left side at 2^19", "%.1f" % min(value(r, 19) for r in one), holds=all(map(meets, one)))

print(f"{sum(held)} of {len(held)} figures are met"); sys.exit(0 if all(held) else 1)
