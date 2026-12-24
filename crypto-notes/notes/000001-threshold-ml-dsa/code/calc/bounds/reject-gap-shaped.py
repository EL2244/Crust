"""Figures for proofs/lower-bounds/reject-gap.md: rows (b), (c), (d) and (f).

Run: python3 reject-gap-shaped.py
"""
import math
from _gap_shaped import PS, XS, b0, best, every, mean, spectra

sample = spectra(1500, 1)
assert abs(sample.sum(axis=1) - 128).max() < 1e-6 and sample.max() < 16
print(f"b0 {b0:.6f}; h over its mean: mean {(PS * XS).sum():.6f}, deviation {math.sqrt((PS * XS ** 2).sum() - (PS * XS).sum() ** 2):.4f}")
for t in (3, 5, 7, 9, 13, 17):
    b2 = b0 * b0 * t
    b = math.sqrt(b2)
    print("T =", t)
    for name, f in (("every challenge", lambda kind, par, k: every(kind, par, k, b2)), ("uniform challenges", lambda kind, par, k: mean(kind, par, k, b2, sample)[0])):
        for kind in ("plain", "flat", "capped"):
            v, k, par = best(f, kind, b)
            print(f"   {name}, {kind}: {math.exp(t * v):.6g} (slope {v / b:.3f}, k {k}, parameter {par:.3f})", flush=True)
