"""How often z -> z - c g1 with new hints turns a forgery under t = t* + Abar g into one under t*.
See proofs/sums.md, section 4. Both pieces are stock secrets. Model: w is uniform and apart from y, and both t0 are uniform, so no matrix, hash or verifier runs.
The tests of Verify are read on z and on the low part r. Forgers: one that knows the key and runs the stock loop; one with the edge distribution and no hint;
and, as a control, the same with z uniform on the range.
Prints for each forger: forgeries converted, forgeries tried, those whose z stays in range and those whose hints fit.
Run: python3 ladder-sums-convert.py
"""
import numpy as np
rng = np.random.default_rng(3); q = 8380417; g1 = 2**19; g2 = (q - 1) // 32; E = g1 - 196 - 1
def mul(c, s):   # negacyclic product of a sparse c with rows of s
    out = np.zeros_like(s)
    for k in np.nonzero(c)[0]:
        r = np.roll(s, k, axis=1); r[:, :k] *= -1; out += c[k] * r
    return out
def chal():
    c = np.zeros(256, dtype=np.int64); c[rng.choice(256, 49, replace=False)] = rng.choice([-1, 1], 49); return c
U = lambda k: rng.integers(-4, 5, (k, 256))
def run(n, edge):
    ok = tot = inz = inh = 0
    while tot < n:
        u1, u2, a1, a2 = U(5), U(6), U(5), U(6); t0, t0s = rng.integers(-4095, 4097, (2, 6, 256)); c = chal()
        if edge:
            z = rng.integers(-E, E + 1, (5, 256)); pick = 3 * np.arange(85) + rng.integers(0, 3, (5, 85))
            if edge == 1: np.put_along_axis(z, pick, rng.choice([-E, E], (5, 85)), axis=1)
            r = rng.integers(-g2 + 1, g2 + 1, (6, 256))
        else:
            z = rng.integers(-g1 + 1, g1 + 1, (5, 256)) + mul(c, u1 + a1); r0 = rng.integers(-g2 + 1, g2 + 1, (6, 256)) - mul(c, u2 + a2)
            if abs(z).max() > E or abs(r0).max() >= g2 - 196: continue
            r = r0 + mul(c, t0)
            if (abs(r) > g2).sum() > 55: continue
        tot += 1; zp = z - mul(c, a1); rp = r + mul(c, t0s - t0 + a2)
        a, b = abs(zp).max() <= E, (abs(rp) > g2).sum() <= 55 and abs(rp).max() < 2 * g2
        ok += a and b; inz += a; inh += b
    return int(ok), tot, int(inz), int(inh)
print('forger that signs as usual:', run(3000, 0)); print('forger at the edge:', run(3000, 1)); print('control, z uniform on the range:', run(3000, 2))
