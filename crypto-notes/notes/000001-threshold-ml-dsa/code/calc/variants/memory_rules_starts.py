"""The count r_S of a set under records in memory sized for k starts (section 4 of proofs/lower-bounds/memory-rules.md), on the model of _memory_prices.py.
Copies for sets of up to three parties meet the budget only from r_S = 70.6 on (memory_rules_doors.py). The figures are estimates.
Run: python3 memory_rules_starts.py   (needs numpy, scipy and mpmath; under a minute)"""
from _memory_prices import *

rho, found = gs.TILT, {}
print("starts | least r_S of the two parts: groups of 9, triples (pools of 8,190)")
for k in (16, 20, 24):
    for h in (M, 3):
        _, r, _, n = settled(rho, lambda d: k * 8190 / d * np.ones(M), k * 8190.0 * SETS, h, pool=8190)
        found[k, h] = min(float(v) / (n[0] * 49 * (w / 1000) ** 2) for w, v in zip(rho, r.variances))
    print("%d | %.1f, %.1f" % (k, found[k, M], found[k, 3]), flush=True)
check(all(found[16, h] > 70.6 for h in (M, 3)), "at 16 starts both counts are over 70.6")
check(all(found[24, h] < 70.6 for h in (M, 3)), "at 24 starts both counts are under 70.6")
raise SystemExit(bool(failed))
