"""Figures of five lifts under copies that their own scripts do not print: proofs/resets-lift-graupel.md, -moulin-unaided.md, -ramp.md, -rime.md and -seeds.md.

Run: python3 lift_graupel.py
All figures are base-2 logarithms unless a label says otherwise. The terms are the functions of the pages' scripts in security/, taken from their source.
A search for one value of 32 bytes is priced at 4u^2 = DQ 2^-254 and the search over challenges at DQ 2^-225 (4DQ 2^-225 on the ramp), as on the pages.
"""
import ast
import re
import sys
from decimal import getcontext
from math import comb, log, log1p, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
getcontext().prec, getcontext().Emin, getcontext().Emax = 60, -10**7, 10**7
missed = []


def take(name, *wanted):
    """The named top-level definitions of security/NAME.py, with its imports from math and decimal."""
    named = lambda n: {n.name} if hasattr(n, "name") else {x.id for t in getattr(n, "targets", []) for x in ast.walk(t) if isinstance(x, ast.Name)}
    tree = ast.parse((CALC / "security" / name).read_text())
    tree.body = [n for n in tree.body if isinstance(n, ast.ImportFrom) and n.module in ("math", "decimal") or named(n) & set(wanted)]
    env = {}
    exec(compile(tree, name, "exec"), env)
    return env


def read(name, pattern):
    return [float(x.replace("+", "")) for x in re.search(pattern, (CALC / name).read_text()).groups()]


def show(label, values, page, digits=1):
    """Prints the values, and checks that they round to the figures of the page at the digits that the page gives."""
    print(f"  {label}: " + ", ".join(f"{v:.{digits}f}" for v in values))
    if len(values) != len(page) or any(f"{v:.{len(p.partition('.')[2])}f}" != p for v, p in zip(values, page)):
        missed.append(label)


def holds(label, ok):
    print(f"  {label}: {'yes' if ok else 'no'}")
    if not ok:
        missed.append(label)


def add(*t):
    return max(t) + log2(sum(2.0 ** (x - max(t)) for x in t))


def crossing(f, lo, hi):
    """The point at which the rising function f passes 0."""
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(mid) >= 0 else (mid, hi)
    return hi


sets = lambda N, f: sum(comb(N, j) for j in range(f + 1))

print("resets-lift-graupel.md, after Table 1")
sizes, rows = ((3, 5), (17, 25), (67, 100)), ((64, 40), (64, 64), (96, 64), (128, 40), (128, 64))
show("ciphertexts of one key generation, nobody corrupt, N(N - 1)", [N * (N - 1) for T, N in sizes], ["20", "600", "9900"], 0)
show("the same beside T - 1 corrupt parties", [(N - T + 1) * (N - T) for T, N in sizes], ["6", "72", "1122"], 0)
show("Q_ct KEM at Q_ct = 2^38 and 4u^2 each, five rows", [38 + Q + D - 254 for Q, D in rows], ["-112", "-88", "-56", "-48", "-24"])
show("keys at 4u^2 that weigh as the search over challenges", [254 - 225], ["29"])
print("resets-lift-graupel.md, Theorem 4, at 255 ciphertexts for each of 2^64 histories")
ct = log2(255) + 64
show("the constant with Q_ct^2 2^-256", [add(log2(255) + 64 + add(ct, 0) - 256, 2 * ct - 256, -179)], ["-111"])
show("failures of ML-KEM at 2^-174.8 each; bits that ML-KEM-1024 loses", [ct - 174.8, ct], ["-102.8", "72"])
reserve = read("margins/tables.out", r"### Reserves[^#]*?ML-KEM-1024 \| (\S+) \| (\S+) \| (\S+) \|")
show("least and largest classical reserve of ML-KEM-1024 (margins/tables.out)", [min(reserve), max(reserve)], ["58.6", "71.4"])
holds("the loss exceeds each of them", ct > max(reserve))

print("resets-lift-moulin-unaided.md, after Table 1, at Q_ct = 2^38, n_K = 2^17, D = 2^30 and 2^54")
m = take("resets-lift-moulin-unaided.py", "lsum", "weak", "terms", "void")
kw = dict(n=90, run=64, steps=72, ct=38, nk=17)
show("all terms with KEM = 4u", [m["terms"](128, d, kem=38 + 2 + d + 128 - 256, **kw)["query"] for d in (30, 54)], ["-51.2", "-25.6"])
show("void from", [m["void"](d, True, **kw) for d in (30, 54)], ["179.2", "153.7"])
show("Kem", [38 + 2 + d + 128 - 256 for d in (30, 54)], ["-58.0", "-34.0"])
meet = lambda c: [2 * log2(m["weak"](d)) + c - 2 for d in (30, 54)] + [c - log2(5)]
show("rise of the three crossings from Q_ct = 2^25.9", [a - b for a, b in zip(meet(38), meet(25.9))], ["12"] * 3)
print("resets-lift-moulin-unaided.md, section 7, caps")
(one,) = read("security/resets-lift-moulin-unaided.out", r"one key, no advantage (\S+)")
show("ciphertexts of a start among 9 honest keys (count); Q_kg under the cap 2^38", [9 * 8, 38 - log2(72)], ["72", "31.8"])
show(f"statistical part, {one} for one key, at this Q_kg and at 2^64", [one + 38 - log2(72), one + 64], ["-33.5", "-1.3"])

print("resets-lift-ramp.md, Table 2, at Q = 2^128 and D = 2^64")
one = 2 + 64 + 128 - 225
show("R from which the last column passes 1, 7 of 10 and 17 of 25", [-one - log2(sets(N, f)) for N, f in ((10, 3), (25, 8))], ["23.5", "10.2"])
need = 2**-one / sets(25, 8)
holds(f"R = min(R_1, 25 R_0) passes {need:.0f} at R_0 = 48, R_1 = 1200, and not at R_0 = 47", min(1200, 25 * 48) > need > 25 * 47)
show("last row, R = 25 * 2^10: with C(25, 8) and with the sum over sizes", [one + log2(25) + 10 + log2(x) for x in (comb(25, 8), sets(25, 8))], ["3.7", "4.4"])

print("resets-lift-rime.md, remarks, 3 of 5 at Q = 2^128, D = 2^40 and 2^64")
r = take("resets-lift-rime.py", "two", "P", "lg", "rt", "PI", "terms", "void_from")
total = lambda lD, run: max(r["lg"](r["terms"](5, 3, f, 75, 128, lD, 90, run)["total"]) for f in range(3))
show("bits of the sum under the search at Q' = 1, Q_run = 2^24", [lD + 128 - 225 - total(lD, 24) for lD in (40, 64)], ["1.7"] * 2)
show("Q_run / Q' from which the sum passes it, Q' = 1 and 2^10",
     [crossing(lambda x: total(lD, g + x) - (g + lD + 128 - 225), 0, 40) for lD in (40, 64) for g in (0, 10)], ["26"] * 4)
show("Q_run^2 / Q' from which 4DQ Q_run^2 2^-256 passes it; Q_run at which it reaches 1", [254 - 225] + [(254 - 128 - lD) / 2 for lD in (40, 64)], ["29", "43", "31"])
print("resets-lift-rime.md, Table 1, last two rows, n = 2^90 against n = 2^103")
def entries(T, K, lD, ln):
    f = max(range(T), key=lambda f: r["terms"](5, T, f, K, 128, lD, ln, 24)["total"])
    t = r["terms"](5, T, f, K, 128, lD, ln, 24)
    x2 = (t["xo2"].sqrt() + t["xp2"].sqrt()) ** 2
    return [r["lg"](v) for v in (t["Z"] + t["e"], t["col"], t["hid"], x2, t["total"])] + [r["void_from"](5, T, f, K, lD, ln, 24)]
pairs = [(entries(T, K, lD, 90), entries(T, K, lD, 103)) for lD in (40, 64) for T, K in ((3, 75), (5, 244))]
show("Z + e at 2^103", [b[0] for a, b in pairs], ["-125"] * 4)
holds("all other entries move by under 0.01 bit", all(abs(x - y) < 0.01 for a, b in pairs for x, y in zip(a[1:], b[1:])))

print("resets-lift-seeds.md, Q = 2^128")
s = take("resets-lift-seeds-terms.py", "q", "DEL", "add", "root", "hc", "luck", "col", "theta", "c_d", "LQ", "CALL", "TREE", "LINK", "N_", "THETA",
         "readings", "Setting", "yedoma")
S, Y, rows = s["Setting"], s["yedoma"], ((3, 1), (5, 2), (17, 8), (25, 12), (25, 8))
seal = [add(1 + (D + 128) / 2 - 128, s["N_"] - 256) for D in (64, 40)]
show("Theorem Q (a): 2u + n 2^-256 at D = 2^64 and 2^40", seal, ["-31", "-43"])
holds("it lies above all static terms of Table 3", all(x > Y(S(N, f, D))[0] for x, D in zip(seal, (64, 40)) for N, f in rows))
plain, both = ([S(N, f, 64, priced=True, summed=v, noted=v) for N, f in rows] for v in (False, True))
late = [Y(x)[2] for x in plain]
gain = [a - Y(b)[2] for a, b in zip(late, both)]
holds(f"Table 3, D = 2^64: the two variants gain at most {max(gain):.2f} bit on pads set late in brackets, under 0.1, and x_K^2 lies within 0.5 bit of the bound", max(gain) < 0.1 and all(a - 2 * x.xk < 0.5 for a, x in zip(late, plain)))
base = 64 + 128 - 225 + s["THETA"]
guess = [base + log2(sets(N, f)) for N, f in rows]
show("the search among challenges, times theta^Q = 1.07 and the factor of the guess", guess, ["-31", "-29", "-17", "-9", "-12"])
holds("above each entry of that column", all(g > Y(S(N, f, 64, **k))[1] for g, (N, f) in zip(guess, rows) for k in ({}, {"named": False}, {"priced": True})))
show("the same with the factor P = N/(N - f) of carriers", [base + log2(N / (N - f)) for N, f in rows], ["-32"] * 5)
(delta,) = read("variants/exact_seeds_rates.out", r"\[26, 17, 15\] 77 ; (\S+);")
bits = (log1p(2**delta / 4) - log1p(-2**delta)) / log(2)
show(f"names of key generation: n_key, and Q_a at delta = 2^{delta}, from which the search reaches 1", [225 - 64 - 128, log2(33 / bits)], ["33", "75"])
runs = lambda R: Y(S(17, 8, 64, R=R, priced=True))[2]
show("links: days for 2^13 runs at one an hour (count)", [2**13 / 24], ["341"])
holds("pads set late, priced, 8 of 17, D = 2^64: they pass -33 at 2^13 runs and not at 2^12", runs(13) > -33 > runs(12))
show("runs at which they reach 1", [crossing(runs, 30, 50)], ["45"])

print("control: a figure that is off by a tenth is refused")
before = len(missed)
show("control", [-102.8], ["-102.7"])
caught = len(missed) == before + 1
del missed[before:]
holds("it is caught", caught)
print("MISSED: " + "; ".join(missed) if missed else "all figures are met")
sys.exit(bool(missed))
