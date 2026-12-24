"""The part of a rest off the public value, for the caption of Table 1 in proofs/lower-bounds/reject-earned.md.

Run: python3 earned_rest_off_public.py   (seconds)
The key is that of proofs/glaze-group-keys.md (section 2) at 17 of 25, with the weights of its table on fives and those that _group_keys.py fits on nines. Lengths are in units of the key's width.
With no noise in the parts of the key the share is at its largest. Each part also adds a noise of variance 8 and a rounding, which no rest reads, so they lengthen u and lower the share.
Controls: the counts meet a list of all copies at 7 of 10, and miss it if a copy that several signers read counts once.
"""
import sys

import numpy as np

import _group_keys as GK

checks = []
def check(name, ok): checks.append(bool(ok)); print("ok  " if ok else "FAIL", name, flush=True)
def off(key, noise=0.0, once=False):
    """The squared length of a rest, that of its part off u = key - sum of rests, and that of u, from the counts of copies. noise is added to the squared length of u."""
    T, N, m, w, a = key.t, key.n, key.m, key.weights(key.t), key.alpha
    many = float(sum(count*(1 if once else j)*w[z, j]**2*a[z] for (z, j), count, _ in key.terms(T)[1] if z > 1)); g, a1 = float(w[1, 1]), float(a[1])
    vu, uu = a1*g*(1/m - g) - many, T*a1*(1/m - g)**2 + (N - T)*a1/m**2 + T*many + noise
    return key.variance(T), key.variance(T) - vu*vu/uu, uu
def listed(key):
    """The same from the list of all copies, for each signer of one set."""
    S, w = tuple(range(key.t)), key.weights(key.t); rests = [key.rest(i, S, w) for i in S]; u = {((i,), (i,)): 1/key.m for i in range(key.n)}
    for r in rests:
        for c, x in r.items(): u[c] = u.get(c, 0) - float(x)
    dot = lambda x, y: sum(float(v)*float(y.get(c, 0))*float(key.alpha[len(c[0])]) for c, v in x.items())
    return [(dot(r, r), dot(r, r) - dot(r, u)**2/dot(u, u), dot(u, u)) for r in rests]
if __name__ == "__main__":
    share = lambda v: 100 - 100*v[1]/v[0]
    print("size of a group: squared length of a rest; of its part off the public value; shorter by; squared length of u | shorter by, at the widths 0.7 and 0.45, with the noise of all 25 parts; of the nine honest ones")
    for h in (5, 9):
        key = GK.Key(17, 25, h, g0=3); v = off(key)
        print("  %d: %.3f; %.3f; %.1f%%; %.1f | %.1f and %.1f%%; %.1f and %.1f%%" % (h, v[0], v[1], share(v), v[2], *[share(off(key, n*(GK.W + 1/12)/rho**2)) for n in (25, 9) for rho in (.7, .45)]))
    keys = [GK.KEYS[7, 10, h] for h in (2, 3)]
    check("control: at 7 of 10 the counts meet the list of all copies", all(np.allclose(off(k), x) for k in keys for x in listed(k)))
    check("control seen to fail: they miss it if a copy counts once", not any(np.allclose(off(k, once=True), listed(k)[0]) for k in keys))
    print("%d of %d checks hold" % (sum(checks), len(checks))); sys.exit(0 if all(checks) else 1)
