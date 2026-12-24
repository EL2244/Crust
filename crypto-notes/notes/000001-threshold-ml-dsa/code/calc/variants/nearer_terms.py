"""The lift of Pingo under ML-DSA-87's verifier, the sizes of its key generation, and the terms of (R5) to (R7) in proofs/pingo-87.md.

Run: python3 nearer_terms.py   (under a minute; it reads _nearer_rows.json)
"""
import json

from _nearer import *

HERE = Path(__file__).absolute().parent
ROWS = json.loads((HERE / "_nearer_rows.json").read_text())
KEYS = {"lift 61": (2.7, 2.03), "lift 10": (3.0, 2.55), "lift 1": (3.6, 3.1), "rebalanced": (3.5, 0.9), "narrow": (1.0, 0.663)}


print("1. The lift in 87's format: second width | bits lost at 2^-249, order, log2 of the factor | with the first width 0.6 above the second")
for a in (1.8, 1.9, 2.0, 2.03, 2.1, 2.2, 2.4, 2.55, 2.7, 2.9, 3.1, 3.3):
    print(f"   {a} | " + ", ".join(f"{x:.2f}" for x in lift([(9, 1792), (a, 2048)], 5, 249)) + f" | {lift([(a + 0.6, 1792), (a, 2048)], 5, 249)[0]:.2f}")
x = np.arange(-40, 41)
direct = [5 * np.exp(-(x - 0.3)**2 / (2 * 2.03**2))[x % 5 == r].sum() / np.exp(-(x - 0.3)**2 / (2 * 2.03**2)).sum() for r in range(5)]
assert np.allclose(direct, classes(2.03, 5, 0.3), atol=1e-12) and not np.allclose(direct, classes(2.03, 5, 0.4), atol=1e-4)
fine = max(np.log((classes(2.03, 5, c)**7.74).mean()) for c in np.arange(4001) / 4000), max(np.log((classes(2.03, 5, c)**7.74).mean()) for c in np.arange(33) / 64)
print(f"   the series meets direct sums; the worst centre on 4,001 points raises the logarithm of the moment by the share {fine[0] / fine[1] - 1:.1e}")

print("2. Key generation: N, active | kB sent by the busiest party; GB of streams for a share")
for n, a in ((10, 4), (10, 7), (13, 7), (13, 9), (19, 13), (25, 17)):
    g, dealt = n - a + 1, np.zeros(n)
    for m, u in enumerate(combinations(range(n), g)):
        dealt[u[m % g]] += 1
    print(f"   {n}, {a} | {(192 + 1632 * (n - 1) + 32 * (g - 1) * dealt.max() + 5888 + 4800 + 32 + 4627) / 1e3:,.0f}; {comb(n - 1, g - 1) * 64 * 952 / 1e9:.2f}")
print("   teams on seeds of groups of nine: N, MB of seeds held, MB dealt:", "; ".join(f"{n}, {comb(n - 1, 8) * 32 / 1e6:.0f}, {comb(n, 9) / n * 8 * 32 / 1e6:.0f}" for n in (18, 25, 27)))
print("   the challenge times the whole key adds to the variance of the second part at 17 of 25:", ", ".join(f"{k}: {6000 * comb(25, 9) * 0.0005744 * KEYS[k][1]**2 / ROWS[k + ', 17 of 25, 17 active'][7]**2:.3f}%" for k in KEYS))
e = lambda m: 2.0**(bits(m, 17, 8, 43) - 1) + 17 * comb(16, 8) * 2.0**(m + 43) + 2.0**32
small, large = log2(1028 * (60 * e(14))**2), log2(257**2 * 60 * e(14) * 2**24.01 * e(9))
print(f"3. The largest B of a row is {max(r[3] for r in ROWS.values())}. At 17 signers the terms of (R5), (R6) sum to 2^{small:.1f} and those of (R7) to 2^{large:.1f}")
assert max(r[3] for r in ROWS.values()) <= 0.102 and log2(2**small + 2**large) < 191
