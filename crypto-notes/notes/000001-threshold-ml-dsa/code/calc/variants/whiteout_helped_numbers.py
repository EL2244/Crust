"""Helped Whiteout: constants of the theorem, rows of parameters, life of a key and bytes.

The constants and rows serve section 2 of proofs/whiteout-helped.md, and the lives and bytes serve the note. Widths are exact.
The two factors and the min-entropy are taken at the bounds that the theorem reads, and the worst deferral lies at the largest m of a row.
On rung 3 the budget comes from a level of _whiteout_helped.py, and lies within 0.003% of the rule for (8.48, 1.299).

Run: python3 whiteout_helped_numbers.py
"""
import importlib
import sys
from math import erfc, exp, log, log2, pi, sqrt
from pathlib import Path

from _whiteout_helped import ALL, BUD, LARGE, PRIME, bits, cells, life, limit, q, sent, unit, widths

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "short-keys"))
dual_sum = importlib.import_module("_theta").dual_sum
checks = []
def check(name, ok): checks.append(ok); print("ok  " if ok else "FAIL", name)
k9 = lambda a1, a2: exp(sum(n * log(1 + 2 * sum(exp(-2 * pi**2 * a * a * p * p / 81) for p in range(1, 9))) for a, n in ((a1, 1280), (a2, 1536))))   # Nilas's Lemma 5 (c)

for k, (B, a) in BUD.items():
    print(f"{k}: {B:,.0f} sessions at full noise, widths left ({a[0]:.2f}, {a[1]:.2f}), core-SVP {bits(*a):.1f}" + (f", K9 = {k9(*a):.3f}" if ALL[k][8] == 2 else ""))
check("control: Whiteout's Frugal budget, 270,000", abs(BUD["256 challenges, rung 2"][0] / 270000 - 1) < .01)
check("control: Whiteout's Narrow budget, 4.9 million, within half a bit of 182.7", abs(BUD["256 challenges, rung 3"][0] / 4.9e6 - 1) < .01 and abs(bits(7.5, 1.4) - 182.7) < .5)
check("control: Whiteout when all 25 sign, 1.7 million, and one set of 17, 31,000", abs(life("256 challenges, rung 3", 25, 16) / 1685393 - 1) < .03 and abs(life("256 challenges, rung 3", 17, 16, 25, 1) / 31000 - 1) < .03)
def allowed(N, f, m, budget, v1, v2):
    """Whiteout's allowance over the weight of m signers, by the integer rules of its specification."""
    rv = max(4**b // 12 for b in range(13) if 100 * m * (4**b // 12) <= 2 * v2)
    dilution = max(-(-1024 * v // (hide - 9)) for v, hide in ((v1, (v1 - 49 * 64**2) // m), (v2, (v2 - 49 * 8**2) // m - rv)))
    return (49 * budget - 9 * 392 * N * 3 // 2) // (N - f) * 1024 * (m - f)**2 / dilution
k = "256 challenges, rung 2"; spec = allowed(25, 16, 17, int(BUD[k][0]), 33000**2, 22000**2)
check("the split limit at 17 of 25 is Whiteout's allowance within 0.2%, and with no reserve it is not (control)", abs(limit(k, 17, 16, 25) / spec - 1) < .002 < unit(k, 17) / 9 / spec - 1)
check("control: Whiteout sends 6.1 kB at 17 of 25", round((192 * cells(17, 22000) + 48 + 3680) / .98 / 1e3, 1) in (6.1, 6.2))
check("the three moduli are prime, and the largest spans each response that the verifier accepts", all(all(p % d for d in range(2, 1100)) for p in PRIME.values()) and PRIME[20] // 2 >= 524091)
print("\nrow | makers | bits of a cell | widths of a piece | B | widths left | log2 of one deferral")
worst, low = -1e9, True
for k, row in ALL.items():
    top = 128 if row[8] == 3 else 100 if k in LARGE else 50
    for n in ([64, 100] if k in LARGE else [3, 5, 13, 25, top]):
        w, B = widths(row, n), unit(k, n); d = (dual_sum(*w) + 1) / 2 - 1; worst = max(worst, d)
        a = [(1 / row[2 + i]**2 + B / (w[i]**2 - 4))**-.5 for i in (0, 1)]
        low &= cells(n, row[1]) >= 11 and w[0] > 1700 and (row[8] == 3 or (a[0] >= 8.9 and a[1] >= 6 - 1e-9 and k9(*a) < 1.61))
        print(f"{k} | {n} | {cells(n, row[1])} | {w[0]:,.0f}, {w[1]:,.0f} | {B:,.0f} | {a[0]:.2f}, {a[1]:.2f} | {d:.0f}")
check("each deferral is under 2^-470", worst < -470)
check("each row has cells of 11 bits or more, a first width of a piece above 1,700, and on rung 2 widths left of (8.9, 6.0) and K9 under 1.61", low)
check("control: at a sixth of the widths the bound is void", dual_sum(28000 / 30, 18000 / 30) > 0)
ent = lambda b: 768 * log2((2 * int(523776 + q / 2**b + 1) + 1) / q)
print(f"min-entropy with 8,192 shifts and 128 counts of honest makers: 2^{ent(11) + 20:.1f}; control, Nilas's term at 9 bits: 2^{ent(9):.1f}")
check("the term is under 2^-2275, and the control is within 0.2 bit of 2^-2269.8", ent(11) + 20 < -2275 and abs(ent(9) + 2269.8) < .2)
print(f"eps0 at 2^128 calls and 2^64 steps: 2^{log2(2**-127 + 9 * 2**-256 + 2**-191):.1f}")
gap = lambda v: log2(4 * 2816) - 2 * pi**2 * v / log(2)   # Poisson summation at variance v, on each coefficient of the key
print(f"factor on rung 2, at widths left of (8.9, 6.0): {k9(8.9, 6):.4f}; on rung 3, where the key's variance exceeds what is left by 61: 1 + 2^{gap(61):.1f}")
check("the factors are under 1.61 and 1 + 2^-1700, and at a width of 5.99 and a gap of 60 they are not (controls)", k9(8.9, 6) < 1.61 < k9(8.9, 5.99) and gap(61) < -1700 < gap(60))
least = min(row[2 + i]**2 - (1 / row[2 + i]**2 + unit(k, n) / (widths(row, n)[i]**2 - 4))**-1 for k, row in ALL.items() if row[8] == 3 for n in range(2, 129) for i in (0, 1))
check(f"the rows on rung 3 keep a gap of 61 (the least is {least:.1f}), and not one of 63 (control)", 61 <= least < 63)
print(f"responses that wrap at 18 and 19 bits: {1280 * erfc(PRIME[18] / 2 / 28000 / sqrt(2)):.4f}, {1280 * erfc(PRIME[19] / 2 / 56000 / sqrt(2)):.4f}")

print("\nsetting | f | makers | life on rung 2, one and 256 challenges | on rung 3 | kB signer, helper, received by each (rung 2; rung 3) | group kB | lost batches of 64 that end the key")
names = lambda n: ["one challenge, rung 2, over 50 makers" if n > 50 else "one challenge, rung 2", None if n > 50 else "256 challenges, rung 2", "one challenge, rung 3", "256 challenges, rung 3"]
T1 = {}
for T, N, f, n, merge in [(2, 3, 1, 3, 1), (3, 5, 2, 5, 1), (4, 7, 3, 7, 1), (5, 9, 4, 9, 1), (7, 13, 6, 13, 1), (9, 17, 8, 17, 1), (13, 25, 12, 25, 1), (17, 25, 16, 25, 1), (67, 100, 66, 100, 1),
                          (5, 7, 2, 7, 1), (9, 13, 4, 13, 1), (17, 25, 8, 25, 1), (3, 5, 2, 4, 1), (7, 13, 6, 10, 1), (13, 25, 12, 19, 1), (17, 25, 16, 21, 1), (17, 25, 8, 17, 1),
                          (17, 17, 16, 17, 1), (17, 25, 16, 17, 0), (3, 5, 2, 3, 0)]:
    L = [life(k, n, f, N, 64 if merge and (n > T or f < T - 1) else 1, bool(merge)) if k else 0 for k in names(n)]
    a, b = sent(names(n)[0], n, T, N=N, f=f), sent(names(n)[2], n, T, N=N, f=f); T1[T, N, f, n] = L
    kb = lambda x: ", ".join(f"{v / 1e3:.2f}" for v in x); group = lambda x: (T * x[0] + (n - T) * x[1]) / 1e3
    print(f"{T} of {N} | {f} | {n} | {L[0]:,.0f}; {f'{L[1]:,.0f}' if names(n)[1] else 'no row'} | {L[2]:,.0f}; {L[3]:,.0f} | {kb(a)}; {kb(b)} | {group(a):.0f}; {group(b):.0f} | " +
          "; ".join(f"{limit(k, n, f, N, bool(merge)) // (64 * 640):,.0f}" for k in (names(n)[0], names(n)[2])))
check("256 challenges lengthen each life on both rungs, where a row serves that many makers", all(0 < L[2] < L[3] and (0 < L[0] < L[1] or names(n)[1] is None) for (_, _, _, n), L in T1.items()))
x, y, z = T1[17, 25, 16, 25], T1[17, 17, 16, 17], T1[17, 25, 16, 17]
print(f"17 of 25 with 16 corrupt, rungs 2 and 3: over one fixed set {x[0] / z[0]:.0f}, {x[2] / z[2]:.0f}; over sets in turn {x[0] / z[0] * 17 / 25:.0f}, {x[2] / z[2] * 17 / 25:.0f}; the count {y[0] / z[0]:.1f}, {y[2] / z[2]:.1f}; the noise {x[0] / y[0]:.1f}, {x[2] / y[2]:.1f}")
print(f"a batch of 64 with no report costs {64 * 640 / 49:.0f} sessions, {640 / 49:.0f} for each place")
check("the lift at 17 of 25 is 55 to 60 over one set", 55 < x[2] / z[2] <= x[0] / z[0] < 60)

print("\nhelpers lend the second noise only, rung 2: setting | first width, bits | life | kB signer, helper | one deferral")
for T, N, f in [(2, 3, 1), (7, 13, 6), (13, 25, 12), (17, 25, 16)]:
    k = "one challenge, rung 2"; w2 = widths(ALL[k], N)[1]; cap = (N - f) * (w2 * w2 - 4) * (1 / 36 - 1 / 4096)
    s1 = sqrt(cap * T / (T - f) / (1 / 8.9**2 - 1 / 4096) + 49 * 4096); nu = next(v for v in (18, 19, 20) if PRIME[v] / 2 / s1 >= 4.4 or v == 20)
    p = .979 * (1 - 1280 * erfc(min(PRIME[nu] / 2, 524092) / s1 / sqrt(2))); Q = (cap - 128 * 640) / 49; Q /= 1 + 2.6 / sqrt(Q); s, h = sent(k, N, T)[:2]
    print(f"{T} of {N} | {s1:,.0f}, {nu} | {Q * p:,.0f} | {(s * .975 + 160 * (nu - 18)) / p / 1e3:.1f}, {(h * .975 - 2880) / p / 1e3:.1f} | {(dual_sum(sqrt((s1**2 - 49 * 4096) / T), w2) + 1) / 2 - 1:.0f}")
level = bits(7.5, 1.40)
for T, N, f in [(2, 3, 1), (13, 25, 12)]:
    k = "one challenge, rung 3"; w2, w1 = widths(ALL[k], N)[1], sqrt((117000**2 - 49 * 4096) / T); lo, hi = 1e6, 1e9
    for _ in range(12):
        m = sqrt(lo * hi); lo, hi = (m, hi) if bits((1 / 4096 + m / ((T - f) * w1 * w1))**-.5, (1 / 64 + m / ((N - f) * w2 * w2))**-.5) >= level else (lo, m)
    print(f"the same on rung 3, {T} of {N}: {(lo - 128 * 640) / 49 * .97 / T1[T, N, f, N][2]:.2f} of the life")
print(f"\n{sum(checks)} of {len(checks)} checks hold"); sys.exit(0 if all(checks) else 1)
