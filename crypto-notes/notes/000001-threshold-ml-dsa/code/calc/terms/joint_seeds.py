"""Figures in proofs/lower-bounds/joint-seeds.md (section 3) and proofs/kept-pieces.md (sections 2 and 5) that no other output prints.

Run: python3 joint_seeds.py
Rows and costs come from rime/constants.py. The parameters of Table 2 and the counts of proofs are read from variants/kept_pieces_costs.out,
and four functions are taken from the text of the scripts that define them. The labels and the code say how each figure is rounded.
"""
import ast
import importlib
import math
import re
import sys
from functools import cache
from math import ceil, exp, floor, log, log2
from pathlib import Path

CALC = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(CALC / "rime"))
C = importlib.import_module("constants")
C.row = cache(C.row)
checks = []
up = lambda x, d: ceil(x * 10**d) / 10**d
down = lambda x, d: floor(x * 10**d) / 10**d


def check(name, ok):
    checks.append(bool(ok))
    print("ok  " if ok else "FAIL", name)


def take(path, names, **known):
    """The named functions of a script, without the rest of it."""
    body = [n for n in ast.parse((CALC / path).read_text()).body if isinstance(n, ast.FunctionDef) and n.name in names]
    exec(compile(ast.Module(body, []), path, "exec"), known)
    return [known[n] for n in names]


print("joint-seeds.md, section 3: a helper with free seeds, on ML-DSA-65 (q, n = 1,280, gamma_1 = 2^19, beta = 196)")
q, n, g1, beta = 8380417, 1280, 2**19, 196
side, short = 2 * (g1 - beta) - 1, (q - 1) // 8  # w', and the shortest of the eight arcs; one arc has a point more
factor, reach = (side / short)**n, (short + 1) // 2 + beta
free, ranged = take("bounds/joint-seeds.py", ("free", "ranged"), math=math, N=n, WP=side)
check(f"C = (w' / shortest arc)^n = ({side:,} / {short:,})^{n} <= {up(factor, 3)}, under 2.17; at arcs shorter by 10 points it is not (control)", factor < 2.17 < (side / (short - 10))**n)
check(f"a response has |z| <= {reach:,}, under gamma_1 - beta = {g1 - beta:,}", 7 * short + short + 1 == q and reach < g1 - beta)
x = [down(f / n, 1) for p in (.19, 1) for f in (free(p, 2.17), ranged(p, 2.17, 4 * beta, side))]
check("at C = 2.17 Theorems 11 and 8 would ask %s and %s bits per coordinate at p = 0.19, %s and %s at p = 1, over the helper's 3" % tuple(x), min(x) > 3)

print("\nkept-pieces.md, Theorem 1: the ten rows of suite 1 at K b = K of suite 1, where Lambda and Q_a Gamma_3 are largest (both are linear in K b)")
three, zero = take("variants/kept_pieces_costs.py", ("three", "zero"), importlib=importlib, exp=exp, log2=log2)
print("  T of N | M | M' | M e^(nu_max^2) | nu_max | Lambda + Q_a Gamma_3 | factor, weak; released")
rows, ok = {}, True
for line in next(iter(C.ROWS.values())).split("\n")[1:-1]:
    T, N, K, *rest = map(int, line.split())
    r, (lam, gam, nu) = C.row(T, N, K, *rest, 1), three(T, N, K, 1)
    M = float(r["M"])
    weak = exp((lam + gam) / C.A + .01) * (1 + 2**-34)  # e^(Lambda/a + Lambda_s) e_s^((T+2) Q_a), with the bounds after Theorem 1 of rime.md
    rows[T, N] = dict(K=K, M=M, M1=M * exp(-2**-15 - nu * nu / 2), top=M * exp(nu * nu), nu=nu, lam=lam + gam, weak=weak, rel=weak * float(1 + C.ES**2 / (r["M"] - 1)))
    ok &= bool(r["ok"])
    v = rows[T, N]
    print(f"  {T} of {N} | {M:.4f} | {down(v['M1'], 4):.4f} | {up(v['top'], 3):.3f} | {up(nu, 4):.4f} | {up(v['lam'], 1):,.1f} | {up(weak, 3):.3f}; {up(v['rel'], 2):.2f}")
over = lambda f, key: f(v[key] for v in rows.values())
check("the rows meet the premises of Rime's Lemma 10, and ln 6 < 2; M' > 1.59, M e^(nu_max^2) < 2.4, nu_max < 0.113", ok and log(6) < 2 and over(min, "M1") > 1.59 and over(max, "top") < 2.4 and over(max, "nu") < .113)
check("Lambda stays under 1,638 and the factors under 1.51 and 4.1; Rime's 1,635 is passed (control)", 1635 < over(max, "lam") < 1638 and over(max, "weak") < 1.51 and over(max, "rel") < 4.1)

text = (CALC / "variants/kept_pieces_costs.out").read_text()
table = [tuple(map(int, m)) for m in re.findall(r"STOCK_65, (\d) of (\d) \| (\d+),[^|]*\| (\d+), (\d+), (\d+),", text) if m[0] != "2"]
counts = [{int(k): tuple(map(int, v.split(", "))) for k, v in re.findall(r"(\d+): [\d.]+ \(([\d, ]+)\)", line)} for line in text.splitlines() if line.startswith(("proof, kB by slots", "a proof at 228 bits"))]


def products(slots, listed):
    """Products to test one leaf at extraction: eta combinations of the opened column, and eta polynomials evaluated at its point.
    Rows and degrees as in argument() of variants/_kept_pieces.py, for the long form."""
    m = min(k for k in listed if k >= slots)
    s, layers, _, opened, points, rho, eta = listed[m]
    columns = lambda d: -(-max(1, d + 1 - points) // s)
    total = (-(-(257 * m + 128) // s) - (-29 * m // s)) * columns(s + points - 1) + rho * (columns(s + 2 * points - 2) + columns(2 * s + points - 2))
    return eta * (layers * (s + points) - (-total // layers) + opened)


print("\nkept-pieces.md, the rows of Table 2 at 2^64 sessions, log2 but for the last two columns")
print("  T of N; b, n_w, K | added queries 37,296 b Q_a | calls of Steer 2,331 b Q_a | products for a leaf, 192; 228 bits | bound at nu_max = 0.2, 228 bits | flags of a lone host K(1 - (1 - 1/M')^b) | of a lone signer in suite 2, K/M")
got = []
for T, N, K0, b, nw, K in table:
    Qa, v = 2.0**64 * K * b, rows[T, N]
    got.append((log2(37296 * b * Qa), log2(2331 * b * Qa), *(log2(products(nw * b, c)) for c in counts), zero(T, N, Qa, .2, 228, 0), K * (1 - (1 - 1 / v["M1"])**b), K0 / v["M"]))
    print("  %d of %d; %d, %d, %d | %.2f | %.2f | %.1f; %.1f | %.2f | %.1f | %.1f" % (T, N, b, nw, K, *got[-1]))
col = list(zip(*got))
check(f"added queries, rounded up: 2^{up(min(col[0]), 1)} to 2^{up(max(col[0]), 1)} (2^85.4 to 2^89.2)", (up(min(col[0]), 1), up(max(col[0]), 1)) == (85.4, 89.2))
one = log2(2331 * over(max, "K")) + 64
check(f"calls of Steer under 2^85.2; suite 1 makes 2^{one:.2f} at its largest K, under 2^83.2", max(col[1]) < 85.2 and one < 83.2)
worst = max(col[2] + col[3])
check(f"extraction: 2^14 leaves at up to 2^{worst:.1f} products for each of 2^64 sessions, 2^{64 + 14 + worst:.1f} in all (about 2^13 and 2^91)", round(worst) == 13 and round(78 + worst) == 91 and all(c[k][2] == 14 for c in counts for k in c))
check(f"bound at nu_max = 0.2, to the nearest tenth: 2^{min(col[4]):.1f} to 2^{max(col[4]):.1f} (2^-68.7 to 2^-65.6)", (round(min(col[4]), 1), round(max(col[4]), 1)) == (-68.7, -65.6))
two = lambda xs: [float("%.2g" % x) for x in xs]
check("section 5: flags of a lone host 7.4, 13, 37, 49, and of a lone signer in suite 2 6.9, 12, 33, 44", two(col[5]) == [7.4, 13, 37, 49] and two(col[6]) == [6.9, 12, 33, 44])
print(f"{sum(checks)} of {len(checks)} checks hold")
sys.exit(0 if all(checks) else 1)
