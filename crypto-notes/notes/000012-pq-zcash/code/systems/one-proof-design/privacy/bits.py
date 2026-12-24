"""The budgets in the section Bits of Appendix E, as logarithms."""
from math import floor, log2, sqrt

print("cells, keys: hash terms later | E4(a) later | E4(a) online | later, at d = 1, if a plaintext guards a key")
for cells, keys in ((10, 3), (40, 36), (46, 36)):
    e, n = 256 - 7 - cells, 256 - 2 - cells - keys        # -log2 of e = 2^7 p per cell, and of 4 N_s p
    print(f"2^{cells}, 2^{keys}: {e} / {floor(e / 2 - 1)} | {n} / {floor(n / 2)} | {n / 4:.1f} | {n / 3:.1f}")


def online(ns, c):
    """log2 T at which 4 T^2 N_s (T^2 + C) p = 1, for N_s = 2^ns and C = 2^c."""
    r, c = 2.0 ** (254 - ns), 2.0**c                      # T^2 is the positive root of u^2 + Cu - r
    return log2(2 * r / (c + sqrt(c * c + 4 * r))) / 2


for c in (74, 96):
    print(f"E4(a) online, charging 2^{c} classical calls:", ", ".join(f"{online(ns, c):.1f}" for ns in (13, 76, 82)))
print("tags declared unequal: 2^%d at 2^40 cells, 2^%d at 2^46" % (76 - 128, 82 - 128))
print(f"collisions online, quantum, beside 2^96 calls: {(256 - 96 - log2(12)) / 2:.1f}")
blocks = log2(10 * 365.25 * 86400 / 75)                   # a step stops with probability 2^-44.6: ../steps/refusals.out
print("aborts: 2^%d at 2^40 cells, 2^%d at 2^46; one packed step per block over ten years: 2^%.1f, or 2^%.0f with two attempts"
      % (40 - 58, 46 - 58, blocks - 44.6, blocks - 2 * 44.6))
print(f"one attempt of the block prover per block over ten years, at 2^-87 each: 2^{blocks - 87:.0f}")
