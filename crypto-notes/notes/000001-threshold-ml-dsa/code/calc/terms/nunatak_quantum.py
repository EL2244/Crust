"""Terms on fixed functions, kept terms and small counts of four proofs on Nunatak.

Run: python3 nunatak_quantum.py

Pages: proofs/nunatak-quantum.md (section 4), nunatak-refresh.md, nunatak-resets.md and nunatak-wider.md. Each line gives the value, the figure
of the page and ok if the value gives it. Counts of terms come from the theorems that each line names. Other inputs come from
security/nunatak-quantum.out, variants/nunatak_leaders_costs.out and margins/tables.out, from FIPS 203 (failure rate of ML-KEM-1024) and FIPS 204
(q, public key of ML-DSA-87), and from "Five cost models" in security/margins.md. No lattice problem is priced here.
"""
import re
import sys
from fractions import Fraction
from math import ceil, comb, log2
from pathlib import Path

CALC = Path(__file__).resolve().parent.parent
Q_ML, KEM_FAILS, KEY_87 = 8380417, -174.8, 2592
NONE, bad = -1e9, []


def stored(name, pattern):
    return [float(x) for x in re.search(pattern, (CALC / name).read_text()).groups()]


def add(*t):
    m = max(t)
    return m + log2(sum(2.0 ** (x - m) for x in t))


def up(x, digits=1):
    return ceil(x * 10 ** digits - 1e-9) / 10 ** digits


def show(label, value, page, holds):
    print(f"  {label}: {value} | page {page} | {'ok' if holds else 'MISSED'}")
    if not holds:
        bad.append(label)


def least(test):
    n = 1
    while not test(n):
        n += 1
    return n


# Theta and luck of nunatak-quantum.md section 1, in base-2 logarithms, for key generation, n = 2^80 and N_b = 2^64.
N_CALLS, N_B, FIELD = 80, 64, 11 * log2(Q_ML)


def theta(q, d):
    return 2 * add(1 + (q + d) / 2, N_CALLS / 2)


def chain(q, d, eps, nu, n=N_CALLS):
    rho = (add(q, n) - 512) / 2
    a = add(1 + (q + d) / 2 + add(eps / 2, log2(nu * (nu + 1) + 2) / 2 + rho), n + log2(nu + 1) / 2 + rho)
    return 2 * add(a, add(n + eps, 1 + a + (n + eps) / 2) / 2)


def luck(q, d, runs):
    """luck of Theorem 4 at 2^runs runs."""
    w, eta = runs + 2 * N_B - 480, add(2 * runs - 256, 3 * runs + 6 * N_B - 930, N_B - 644)
    sw = add(q, N_CALLS) + w
    return 2 * add(add(chain(q, d, -FIELD, 2), chain(q, d, log2(30) - FIELD, 7), eta, sw) / 2, sw / 2)


search = lambda q, d: 2 + q + d - 256  # 4 D Q 2^-256
ROWS = ((96, 64, 0), (128, 40, 0), (128, 64, 0), (128, 64, 10), (128, 96, 0))

print("nunatak-quantum.md section 4, fixed functions at one search 4 D Q 2^-256 each (log2)")
for q, d, r in ROWS:
    kept = stored("security/nunatak-quantum.out", rf"Q 2\^{q}, D 2\^{d}, N_r 2\^{r}: .*luck4 (-[.\d]+)")[0]
    show(f"luck of Theorem 4 at Q 2^{q}, D 2^{d}, N_r 2^{r}, against the stored row", f"{luck(q, d, r):.2f}", kept, up(luck(q, d, r)) == kept)
# Theorem 3 at N_q = N_b: MAC in eps_1 (N_r N_b), MAC in eps'_2 (2 N_q + 3 N_b), fresh strings (2 N_b), the generator (N_b).
keys = lambda r: 2 ** r + 2 + 3 + 2 + 1
show("keys of the hybrid of Theorem 3 at one run, in units of N_b", keys(0), 9, keys(0) == 9)
for (q, d, r), page in zip(ROWS, (-26.8, -18.8, "trivial", "trivial", "trivial")):
    x = log2(keys(r)) + N_B + search(q, d)
    show(f"hybrid over these keys at Q 2^{q}, D 2^{d}, N_r 2^{r}", f"{x:.2f}", page, x >= 0 if page == "trivial" else up(x) == page)
for q, d in sorted({(q, d) for q, d, _ in ROWS}):
    m = least(lambda m: log2(3 * m * m) + search(q, d) > luck(q, d, log2(m)))
    show(f"least N_r at which 3 N_r^2 terms of ML-KEM pass luck, Q 2^{q}, D 2^{d}", m, 10, m == 10)
x = log2(3) + 20 + search(128, 64)
show("3 N_r^2 terms of ML-KEM in the fourth row", f"{x:.2f}", -40.4, up(x) == -40.4)
x = -(log2(3) + search(128, 64)) / 2
show("log2 N_r from which they are trivial at Q 2^128, D 2^64", f"{x:.2f}", 30.3, up(x) == 30.3)

print("nunatak-quantum.md section 4, terms with no query that Theorem 4 keeps from Theorem 3 (log2)")
Q_S = N_B + 6  # 64 attempts a batch
added = stored("security/nunatak-quantum.out", r"with no query, N_b = 2\^64: (-[.\d]+);")[0]
tags = lambda r: r + 1 + Q_S - 9 * log2(Q_ML)
kem = lambda r: log2(3) + 2 * r + KEM_FAILS


def others(r):
    """Theorems 1 to 3 of nunatak.md: the rest of the term for an attempt in the strong form (kappa_0 < 3.5, mean eps < 2^-395, L = 6), V_s <= n,
    32 checks and 9 N_r repeats a run, and eps < 2^-248 with 8 checks a batch."""
    attempt = add(log2(3.5 / 2) - 395, -299, log2(48) - 256, -18000)
    return add(r + Q_S + attempt, r + N_CALLS - 256, r + 5 - 256, 2 * r + log2(9) - 256, N_B + add(-248, 3 - 256))


show("2 N_r Q_s q^-9 at one run", f"{tags(0):.2f}", "under -135.9", up(tags(0)) == -135.9)
show(f"log2 N_r from which it passes {added}", f"{added - tags(0):.2f}", 15.2, up(added - tags(0)) == 15.2)
x = tags(0) - kem(0)
show("log2 N_r from which 3 N_r^2 delta_kem leads", f"{x:.2f}", 37.3, up(x) == 37.3)
show("3 N_r^2 delta_kem at N_r = 2^60", f"{kem(60):.2f}", -53.2, up(kem(60)) == -53.2)
gap = min(max(tags(r), kem(r)) - others(r) for r in range(61))
show("least gap in bits from the leading term to the sum of the other kept terms, N_r = 2^0 to 2^60", f"{gap:.1f}", "led by these two", gap > 0)

print("nunatak-refresh.md, Theorem B at N_m = 2^15 moves")
show("bits of the hybrid on ML-DSA-87 and on ML-KEM-1024, 3 terms a run", f"{log2(3) + 15:.2f}", 16.6, up(log2(3) + 15) == 16.6)
terms = 3 + 10 + 12  # own seeds, F, keys of MAC in eps_4
show("terms a run on keys of 32 bytes", terms, 25, terms == 25)
show("bits of the hybrid on a 256-bit key", f"{log2(terms) + 15:.2f}", 19.7, up(log2(terms) + 15) == 19.7)
x = log2(3) + 15 + KEM_FAILS
show("failures of ML-KEM, log2", f"{x:.2f}", -158, up(x, 0) == -158)
for q, d in sorted({(q, d) for q, d, _ in ROWS}):
    m = least(lambda m: log2(5 * m) + theta(q, d) - 256 > luck(q, d, 0))
    show(f"least N_m at which the five strings pass luck for one key generation, Q 2^{q}, D 2^{d}", m, 51, m == 51)
x = 2 * 3 * KEY_87
show("bytes of a birth, three link keys out and back", x, "15.6 kB", round(x / 1e3, 1) == 15.6)

print("nunatak-resets.md, Lemma 2.1 and Theorem 6.1 at Q = 2^128 and Q_p = 2^20 (log2)")
x = 2 * log2(2 ** 20 + 1)
show("factor for two written stores at 2^20 reads each", f"{x:.2f}", 40, round(x) == 40)
parts = (128 - 240, 5 + 128 + 20 - 256, 3 + 256 - 512)
show(f"terms for oracles in eps_kg, {parts[0]}, {parts[1]} and {parts[2]}", f"{add(*parts):.2f}", "about -103", round(add(*parts)) == -103)
worst = max(Fraction(2 * a * 2 * (p - a), p * p) for p in range(2, 200) for a in range(p + 1))
show("largest n_enc / Q_p^2 for a steps of round 0 and Q_p - a of round 1, Q_p < 200", worst, "at most 1, so 40 bits", worst <= 1)
x = 128 + log2(59) - log2(2 ** 256 - 2 ** 16)  # eps_r at degree 58, nunatak.md section 2
show("Q_h eps_r, alone and times N_n <= Q_p", f"{x:.2f}, {x + 20:.2f}", "-122, -102", (up(x, 0), up(x + 20, 0)) == (-122, -102))

print("nunatak-wider.md")
f = least(lambda f: comb(2 * f + 2, f + 1) >= 2 ** 42)
show("Table 2, largest f with C(N - 1, f) < 2^42 at N = 2f + 1, and log2 C at f and f + 1", f"{f}, {log2(comb(2 * f, f)):.1f}, {log2(comb(2 * f + 2, f + 1)):.1f}", 22, f == 22)
f = least(lambda f: comb(254, f + 1) >= 2 ** 42)
show("Table 2, the same at N = 255", f"{f}, {log2(comb(254, f)):.1f}, {log2(comb(254, f + 1)):.1f}", 6, f == 6)
r = 2 ** 64 % Q_ML
x = log2(r * (Q_ML - r)) - log2(Q_ML) - 64
show("Theorem 4, log2 distance from uniform of a 64-bit word modulo q", f"{x:.2f}", -43.3, round(x, 1) == -43.3)
small = Fraction(sum(abs(Fraction(sum(w % 13 == v for w in range(256)), 256) - Fraction(1, 13)) for v in range(13)), 2)
print(f"  control of the formula r(q - r)/(q 2^k), counted at q = 13, k = 8: {small} and {Fraction(256 % 13 * (13 - 256 % 13), 13 * 256)}")
assert small == Fraction(256 % 13 * (13 - 256 % 13), 13 * 256)
one, two, _, wide = (int(v) for v in stored("variants/nunatak_leaders_costs.out", r"\n   (-\d+), (-\d+); (-\d+), at most (-\d+) \|"))
show("Lemma A2, the first two terms at 2^128 calls", f"{one + 128}, {two + 128}", "-70, -61", (one + 128, two + 128) == (-70, -61))
gates, q40, q64 = (stored("margins/tables.out", rf"\| {m} \| ([.\d]+) \|")[0] for m in ("gates", "q40", "q64"))
level = lambda term: (18 - term, 29 - term - 40, 29 - term - 64)  # 2^18 gates a call; kappa + 29 less the depth
a, b, c = level(two)
show(f"second term in gates, against {gates}", a, "207, above 203.8", a == 207 and a > gates == 203.8)
show(f"second term at depths 2^40 and 2^64, against {q40} and {q64}", f"{b}, {c}", "178, 154, below 191.8 and 189.9", (b, c, q40, q64) == (178, 154, 191.8, 189.9))
_, b, c = level(wide)
show("the term in a field of 320 bits at these depths", f"{b}, {c}", "242, 218", (b, c) == (242, 218))

print("all figures are met" if not bad else f"{len(bad)} figures MISSED")
sys.exit(bool(bad))
