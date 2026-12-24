"""The chance that the hints pass for the best eighth of many challenges at one offset (proofs/glaze-pooled-pick.md, Prices).

Run: python3 pooled_pick_hints.py   (about four minutes)
A direct simulation: the best of 4,096 offsets by the distance to edges, strings that flip the places nearest an edge, ranked with c t0 known, beside a centred row.
Controls: with Glaze's rule (64 flips, one in five admissible, the best one but in one attempt of 16) it must return the measured rates within 0.03, and with no ranking it must miss them.
It also counts the share of challenges that the filter admits.
"""
import numpy as np
from scipy.special import ndtr, ndtri

G2 = 261888.


def trial(fmt, dev2, dev0, keep, m, n2, adm, rng, rank=True):
    k, tau, om = (6, 49, 55) if fmt == 65 else (8, 60, 75)
    n, ct = 256 * (k - 1), np.sqrt(tau) * 8192 / np.sqrt(12)
    r0, best = 2.4 * np.hypot(dev2, ct), None
    for _ in range(8):
        x = rng.uniform(-G2, G2, (512, n)).astype(np.float32)
        score = (np.maximum(r0 - (G2 - np.abs(x)), 0) ** 2).sum(1)
        i = score.argmin()
        if best is None or score[i] < best[0]:
            best = (score[i], x[i].astype(float))
    x = best[1]
    near = np.argsort(-np.abs(x))[:m]
    bits = (rng.permutation(2 ** m)[:n2, None] >> np.arange(m)) & 1
    X = np.repeat(x[None], n2, 0)
    X[:, near] -= bits * np.sign(x[near]) * 2 * G2
    stay = rng.random(n2) < adm
    X = X[stay] if stay.any() else X
    y = X + ct * rng.standard_normal(X.shape)
    p = ndtr(-(G2 - y) / dev2) + ndtr(-(G2 + y) / dev2)
    row = 0.7 + 0.6 * (dev0 - 40000) / 20000
    lam, var, k3 = p.sum(1) + row, (p * (1 - p)).sum(1) + row, (p * (1 - p) * (1 - 2 * p)).sum(1) + row
    t = (om + 0.5 - lam) / np.sqrt(var)
    ps = ndtr(t) - np.exp(-t * t / 2) / np.sqrt(2 * np.pi) * k3 / var ** 1.5 / 6 * (t * t - 1)
    return ps[np.argsort(lam)[:keep]].mean() if rank else ps.mean()


def run(*a, trials, rank=True):
    rng = np.random.default_rng(1)
    return float(np.mean([trial(*a, rng, rank) for _ in range(trials)]))


ok, gaps = True, []
for fmt, devs, seen in ((87, (25000, 27000, 29000), (.940, .822, .619)), (65, (27000, 29000, 31000), (.953, .867, .716))):
    best, flat = ([run(fmt, d, 40000, 1, 6, 64, .2, trials=200, rank=r) for d in devs] for r in (True, False))
    got = [(15 * x + y) / 16 for x, y in zip(best, flat)]
    gaps += [ndtri(x) - ndtri(y) for x, y in zip(got, seen)]
    ok = ok and all(abs(x - y) < 0.03 for x, y in zip(got, seen)) and abs(flat[-1] - seen[-1]) > 0.1
    print("control, %d: %s; measured %s; with no ranking %s" % (fmt, *(", ".join("%.2f" % x for x in v) for v in (got, seen, flat))))
print("gap to the measured rates, in deviations: mean %.3f, largest %.3f" % (np.mean(gaps), max(gaps)))
for fmt, devs in ((65, range(23000, 33001, 2000)), (87, range(21000, 29001, 2000))):
    print("%d, best 128 of 1,024, centred row at 45,000: %s" % (fmt, ", ".join("%d %.3f" % (d, run(fmt, d, 45000, 128, 12, 1024, 1.0, trials=24)) for d in devs)))
rng = np.random.default_rng(2)
for tau in (49, 60):
    c = np.zeros((20000, 256))
    for r in c:
        r[rng.choice(256, tau, replace=False)] = rng.choice([-1, 1], tau)
    f = np.abs(np.fft.fft(c * np.exp(1j * np.pi * np.arange(256) / 256), axis=1))[:, 1:129] ** 2
    print("tau %d: admissible share %.2f" % (tau, ((np.sqrt(((f - tau) ** 2).mean(1)) <= 1.05 * tau) & (f.max(1) <= 6 * tau)).mean()))
print("ok" if ok else "FAIL")
raise SystemExit(0 if ok else 1)
