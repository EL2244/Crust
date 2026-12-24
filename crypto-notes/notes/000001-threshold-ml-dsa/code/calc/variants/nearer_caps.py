"""The thresholds on challenges and the caps of the key check in _nearer.py, for the shapes of ML-DSA-87 and ML-DSA-44.

Run: python3 nearer_caps.py   (about four minutes)

As in pingo_cap.py: the value that mean + r sd of the weighed energy at 128 roots passes with chance 10^-1 to 10^-10, by multilevel splitting.
The control runs the shape of ML-DSA-65 against its stored caps.
"""
import numpy as np

from _nearer import CAP

SHAPE = {44: (4, 4, 39, 35.5), 65: (5, 6, 49, 44.76), 87: (7, 8, 60, 54.9)}


def admissible(tau, bound, count=40000):
    rng, c = np.random.default_rng(1), np.zeros((count, 256))
    for r in c:
        r[rng.choice(256, tau, replace=False)] = rng.choice((-1, 1), tau)
    return ((abs(np.fft.fft(c * np.exp(1j * np.pi * np.arange(256) / 256), axis=1))**2).std(axis=1) <= bound).mean()


def split(name, load, seed, count=800, moves=8):
    l, k, tau, bound = SHAPE[name]
    rng = np.random.default_rng(seed)

    def statistic(x):
        p = (x**2).sum(axis=3) / 2
        g = load * p[:, :, :l].mean(axis=2) + (1 - load) * p[:, :, l:].mean(axis=2)
        return g.mean(axis=1) + bound / tau * g.std(axis=1)
    x = rng.standard_normal((count, 128, l + k, 2), dtype=np.float32)
    s, out, step = statistic(x), [], 0.25
    for _ in range(10):
        out.append(np.quantile(s, 0.9))
        keep = rng.choice(np.flatnonzero(s >= out[-1]), count)
        x, s = x[keep], s[keep]
        for _ in range(moves):
            y = np.float32(np.sqrt(1 - step**2)) * x + np.float32(step) * rng.standard_normal(x.shape, dtype=np.float32)
            t = statistic(y)
            ok = t >= out[-1]
            x[ok], s[ok] = y[ok], t[ok]
            step *= 1.1 if ok.mean() > 0.4 else 0.9
    return np.array(out)


print("share of challenges that are admissible:", {n: round(float(admissible(*SHAPE[n][2:])), 3) for n in SHAPE}, "; control, 65's bound at tau = 60:", admissible(60, 44.76))
for name, loads in ((87, CAP[87]), (44, CAP[44]), (65, (0.3,))):
    for load in loads:
        got = (split(name, load, 1) + split(name, load, 2)) / 2
        stored = np.array(CAP[name][load]) if load in CAP[name] else np.array([np.interp(load, sorted(CAP[name]), [CAP[name][x][i] for x in sorted(CAP[name])]) for i in range(10)])
        print(name, load, " ".join(f"{x:.3f}" for x in got), f"| largest gap to the stored caps {abs(got - stored).max():.3f}", flush=True)
        assert abs(got - stored).max() < 0.02
