"""Ogive: what the key check (V9) shows if its verdict is visible behind a failed Check and a failed mac in Recover (proofs/ogive-as-specified.md).

Command, from code/: python3 calc/security/ogive-order-of-tests.py   (about seven minutes, 0.5 GB; needs numpy and scipy)
Part 1 runs the Python reference on row 2 with N = 4 and party 4 corrupt: with its mac left as it was, a changed box opens to a seed of the cheater's choice beside the hidden one. Check and the mac refuse it.
Part 2 is a model at full size. Party 1 tests all six triples on the changed share and shows one verdict. A tilted distribution stands for the search among seeds for pieces near the bound.
A logistic fit reads the second part of the hidden piece from the verdicts. The control takes verdicts that read the chosen piece alone.
"""
import importlib
import sys
from itertools import combinations
from pathlib import Path

import numpy as np
from scipy.optimize import minimize

sys.path[:0] = [str(Path(__file__).resolve().parents[2] / "ogive" / "reference")]
check, keys = map(importlib.import_module, ("check", "keys"))
core = importlib.import_module("core")
word = lambda x: "pass" if x else "FAIL"

print("Part 1. A changed box on the reference")
w = check.World("box")
w.key(0, 2, 2, 4, 0)
g = keys.check(w.description, w.data)
box, held = g.boxes[1][0], g.held(1)
true = keys.open_box(w.seeds[0], g.gid, 1, box)
known = dict(zip(g.held(4), core.split(keys.open_box(w.seeds[3], g.gid, 4, g.boxes[4][0]), 32)))
new = bytes(range(32))
changed = core.xor(box[:32], known[held[0]], new) + box[32:]
opened = core.xor(changed[:-64], core.xor(box[:-64], true))
print("with its mac left as it was, it opens to the chosen seed and the other seeds as they were:", word(opened[:32] == new and opened[32:] == true[32:]))
try:
    keys.open_box(w.seeds[0], g.gid, 1, changed)
    print("the mac refuses it: FAIL")
except core.Abort:
    print("the mac refuses it: pass")

try:
    keys.check(w.description, w.data.replace(box, changed))
    print("Check refuses it: FAIL")
except core.Abort:
    print("Check refuses it: pass")

print("Part 2. Verdicts of the key check on changed shares, row 2")
rng, M, OFF = np.random.default_rng(2), 60000, 49 * (1280 + 32 * 1536) * 20 / 3
most = 288 * 832**2 * (129600000 - 1183**2) / 1e8
wt, tw, vals = np.array([1.0] * 5 + [32.0] * 6), np.exp(1j * np.pi * np.arange(256) / 256), np.arange(-4, 5)
spec = lambda x: np.fft.fft(x * tw, axis=-1)
auto = lambda S: (np.fft.ifft((wt[None, :, None] * (S.real**2 + S.imag**2)).sum(1), axis=-1) / tw).real
size = lambda a: 49 * a[:, 0] + 2 * np.sqrt(1250 * (a[:, 1:128]**2).sum(1))
ok = lambda S: size(auto(S)) <= most
while True:
    s = {u: rng.integers(-4, 5, (11, 256)).astype(float) for u in (1, 2, 3, 4)}
    Sp = {u: spec(s[u])[None] for u in s}
    if all(ok(3 * Sp[m] + sum(Sp[u] for u in s if u not in S))[0] for S in combinations((1, 2, 3, 4), 3) for m in S):
        break
p = np.exp(0.0195 * vals**2)
p /= p.sum()
print(f"a seed gives a piece of the tilted kind once in about 2^{1536 * (p * np.log2(p * 9)).sum():.0f}")
G, y, n = np.empty((M, 1664), np.float32), np.empty(M, np.float32), 0
while n < M:
    x = np.empty((1500, 11, 256))
    x[:, :5], x[:, 5:] = rng.integers(-4, 5, (1500, 5, 256)), rng.choice(vals, (1500, 6, 256), p=p)
    S2 = spec(x)
    a0 = auto(3 * S2)
    f0 = size(a0)
    keep = np.abs(f0 + OFF - most) < 3.5e6
    S2, a0, f0 = S2[keep], a0[keep], f0[keep]
    keep = ok(3 * S2 + Sp[3]) & ok(3 * Sp[3] + S2)      # the triples that the cheater tests itself
    S2, a0, f0 = S2[keep], a0[keep], f0[keep]
    verdict = ok(3 * S2 + Sp[4]) & ok(3 * Sp[4] + S2)      # the two that read the hidden piece beside the chosen one
    unit = a0[:, 1:128] / np.sqrt((a0[:, 1:128]**2).sum(1))[:, None]
    H = np.zeros((len(f0), 256))
    H[:, 0], H[:, 1:128], H[:, 129:] = 49, np.sqrt(1250) * unit, -np.sqrt(1250) * unit[:, ::-1]
    slope = 64 * (np.fft.ifft(3 * S2[:, 5:] * spec(H).real[:, None, :], axis=-1) / tw).real.reshape(len(f0), 1536)
    k = min(len(f0), M - n)
    G[n:n + k, :1536], G[n:n + k, 1536:-1], G[n:n + k, -1] = slope[:k] * 2.6 / 3.6e6, unit[:k], (f0[:k] + OFF - most) / 3.6e6
    y[n:n + k] = np.where(verdict[:k], -1, 1)
    n += k


def right(t):
    def loss(v):
        z = t * (G @ v[:-1].astype(np.float32) + np.float32(v[-1]))
        r = (-t / (1 + np.exp(np.clip(z, -40, 40)))).astype(np.float32)
        return np.logaddexp(0, -z.astype(float)).sum() / M + 1e-7 * (v @ v), np.append(G.T @ r, r.sum()) / M + 2e-7 * v
    v = minimize(loss, np.zeros(1665), jac=True, method="L-BFGS-B", options={"maxiter": 200}).x
    est = v[:1536] * 2.6 / v[-2]
    est *= min(np.linspace(0.8, 1.25, 91), key=lambda a: np.abs(a * est - np.rint(a * est)).mean())
    return int((np.clip(np.rint(est), -4, 4) == s[4][5:].reshape(-1)).sum())


a, b = right(y), right(np.where(G[:, -1] + rng.normal(0, 1, M) > 0, 1, -1).astype(np.float32))
print(f"{M} calls of Recover: over {a // 100 * 100} of the 1536 values of the second part are right:", word(a > 1300))
print("control, verdicts that read the chosen piece alone: under 300 are right:", word(b < 300))
