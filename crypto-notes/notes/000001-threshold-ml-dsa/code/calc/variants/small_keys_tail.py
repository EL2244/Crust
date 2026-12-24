"""The tail of the key check (proofs/glaze-small-keys.md, Lemma Y1), beside samples.

Run: python3 small_keys_tail.py            (about three minutes)
     python3 small_keys_tail.py --write    also writes _small_keys_tails.json, which the search for rows reads
"""
import json
import sys
from pathlib import Path

from _pingo import CAPS
from _small_keys import *

GRID, LOADS = np.arange(1.3, 3.01, 0.1), (0.04, 0.1, 0.2, 0.3, 0.4, 0.5)
print("1. log2 of the bound at the caps", GRID[::2].round(1).tolist())
table = {f"{n} {x}": [round(tail(n, c, x), 2) for c in GRID] for n in SHAPE for x in LOADS}
for k, v in table.items():
    print("  ", k, v[::2])
path = Path(__file__).absolute().parent / "_small_keys_tails.json"
if "--write" in sys.argv:
    path.write_text(json.dumps(table))
assert table == json.loads(path.read_text())

print("2. Samples of whole rests in the ring: cap | rate | bound | control, the chance with the deviation left out")
rng, twist = np.random.default_rng(3), np.exp(-1j * np.pi * np.arange(256) / 256)
def mean_only(l, k, load, cap, step=1e-4):
    """log2 of the chance that the mean over 128 roots passes cap: a sum of two gamma variables, weighted by the load."""
    u, a, b = np.arange(step / 2, cap, step), load / (128 * l), (1 - load) / (128 * k)
    return log2(step * gamma.pdf(u, 128 * l, scale=a) @ gamma.sf(cap - u, 128 * k, scale=b) + gamma.sf(cap, 128 * l, scale=a))
for name, load in ((65, 0.3), (87, 0.1)):
    l, k, tau, theta = SHAPE[name]
    s = []
    for _ in range(200):
        p = abs(np.fft.fft(rng.standard_normal((1000, l + k, 256)) * twist)[..., :128])**2 / 256
        g = load * p[:, :l].mean(axis=1) + (1 - load) * p[:, l:].mean(axis=1)
        s.append(g.mean(axis=1) + theta / tau * g.std(axis=1))
    s = np.concatenate(s)
    for cap in (1.35, 1.4, 1.45):
        rate = (s > cap).mean()
        print(f"   {name}, load {load}: {cap} | 2^{log2(max(rate, 1e-9)):.1f} | 2^{tail(name, cap, load):.1f} | 2^{mean_only(l, k, load, cap):.0f}")
        assert 2**mean_only(l, k, load, cap) < rate <= 2**tail(name, cap, load)
        assert abs(mean_only(l, k, l / (l + k), cap) - gamma.logsf(128 * (l + k) * cap, 128 * (l + k)) / log(2)) < 0.01  # equal weights give one gamma variable
print("3. Beside multilevel splitting (pingo_cap.py), load 0.3: chance | cap found there | the bound at this cap")
for j in (2, 5, 8):
    print(f"   2^{-(j + 1) * log2(10):.1f} | {CAPS[0.30][j]} | 2^{tail(65, CAPS[0.30][j], 0.3):.1f}")
    assert tail(65, CAPS[0.30][j], 0.3) > -(j + 1) * log2(10) - 1
theta = np.pi * (2 * np.arange(128) + 1) / 256
most = 0.5 + abs(np.cos(np.outer(theta, np.arange(1, 128)))).sum(axis=1).max()
print(f"4. Rounding 128 coefficients moves a root by at most {most:.1f}, and by {sqrt(255 / 4):.2f} in root mean square")
assert most < 82
c = np.zeros((20000, 256))
for r in c:
    r[rng.choice(256, 49, replace=False)] = rng.choice((-1, 1), 49)
p = abs(np.fft.fft(c * twist))**2
print(f"5. A filter on peaks: {(p.max(axis=1)[p.std(axis=1) <= 44.76] <= 245).mean():.2f} of the admissible challenges have no root above 5 tau")
x, m, beyond = law(65, 0.3)
def peak(cap, L=2.5, a=0.45, mu=1.06, grid=0.03, r=44.76 / 49):
    y, base = np.minimum(x + 2 * STEP, L), mu - a / (2 * r)
    size = int(128 * (cap - r * a / 2 - base) / grid) + 1
    one = np.bincount(np.minimum(np.ceil((y + r * (y - mu)**2 / (2 * a) + 5 * np.maximum(x + 2 * STEP - L, 0) - base) / grid).astype(int), size - 1), m, size)
    for _ in range(7):
        w = np.convolve(one, one)
        one = np.append(w[:size - 1], w[size - 1:].sum())
    return log2(one[-1])
for bits in (116, 139):
    a, b = (next(c for c in np.arange(1.8, 2.6, 0.02) if f(c) < -bits) for f in (lambda c: tail(65, c, 0.3), lambda c: min(peak(c, L, a) for L in (2.5, 3) for a in (0.45, 0.55))))
    print(f"   the cap at 2^-{bits}: {a:.2f}, with the filter {b:.2f}, which takes {100 - 100 * sqrt(b / a):.1f}% off the level")
