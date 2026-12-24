"""Hints under more offsets and under less ranking, and the shares that tighter filters admit (proofs/glaze-pooled-levers.md).

Run: python3 pooled_levers_hints.py   (about four minutes)
The simulation of pooled_pick_hints.py with the number of offsets as an argument. Control: at 4,096 offsets it must return that script's rates within 0.025. Rates are for deviations from 23,000 (65) or 21,000 (87) in steps of 2,000.
"""
import numpy as np
from scipy.special import ndtr

G2 = 261888.


FORMS = ((128, 1024, 12), (128, 512, 11), (128, 256, 10), (128, 128, 8), (32, 256, 10), (32, 128, 9), (32, 64, 8), (32, 32, 6))      # kept, admissible strings, places


def rates(fmt, devs, blocks, rng):
    k, tau, om = (6, 49, 55) if fmt == 65 else (8, 60, 75)
    n, ct, out = 256 * (k - 1), np.sqrt(tau) * 8192 / np.sqrt(12), []
    r0, best = 2.4 * np.hypot(devs[len(devs) // 2], ct), None
    for _ in range(blocks):
        x = rng.random((512, n), dtype=np.float32) * (2 * G2) - G2
        score = (np.maximum(r0 - (G2 - np.abs(x)), 0) ** 2).sum(1)
        i = score.argmin()
        if best is None or score[i] < best[0]:
            best = (score[i], x[i].astype(float))
    x = best[1]
    for keep, n2, m in FORMS:
        near = np.argsort(-np.abs(x))[:m]
        X = np.repeat(x[None], n2, 0)
        X[:, near] -= ((rng.permutation(2 ** m)[:n2, None] >> np.arange(m)) & 1) * np.sign(x[near]) * 2 * G2
        y = X + ct * rng.standard_normal(X.shape)
        for d in devs:
            p = ndtr(-(G2 - y) / d) + ndtr(-(G2 + y) / d)
            lam, var, k3 = p.sum(1) + 0.85, (p * (1 - p)).sum(1) + 0.85, (p * (1 - p) * (1 - 2 * p)).sum(1) + 0.85
            t = (om + 0.5 - lam) / np.sqrt(var)
            out.append((ndtr(t) - np.exp(-t * t / 2) / np.sqrt(2 * np.pi) * k3 / var ** 1.5 / 6 * (t * t - 1))[np.argsort(lam)[:keep]].mean())
    return np.reshape(out, (len(FORMS), -1))


ok = True
for fmt, devs, seen in ((65, range(23000, 33001, 2000), (.998, .990, .956, .870, .716, .514)), (87, range(21000, 29001, 2000), (.999, .990, .948, .830, .623))):
    for blocks in (8, 32):
        rng = np.random.default_rng(3)
        got = np.mean([rates(fmt, list(devs), blocks, rng) for _ in range(24)], 0)
        ok = ok and (blocks > 8 or all(abs(a - b) < 0.025 for a, b in zip(got[0], seen)))
        for form, row in zip(FORMS, got):
            print("%d, %d offsets, best %d of %d: %s" % (fmt, 512 * blocks, form[0], form[1], ", ".join("%.3f" % x for x in row)))
rng = np.random.default_rng(2)
for tau in (49, 60):
    c = np.zeros((40000, 256))
    for r in c:
        r[rng.choice(256, tau, replace=False)] = rng.choice([-1, 1], tau)
    f = np.abs(np.fft.fft(c * np.exp(1j * np.pi * np.arange(256) / 256), axis=1))[:, 1:129] ** 2 / tau
    print("tau %d: admissible shares at caps (6, 1.05), (5, 1.0), (4, 0.9): %s" % (tau, ", ".join("%.3f" % ((np.sqrt(((f - 1) ** 2).mean(1)) <= s) & (f.max(1) <= t)).mean() for t, s in ((6, 1.05), (5, 1.0), (4, 0.9)))))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
