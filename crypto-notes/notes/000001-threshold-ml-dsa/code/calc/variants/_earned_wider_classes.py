"""Classes of the ramp key on small groups for other sizes and more corrupt parties, in the form of _ramp_groups.json.
Run this file to search them again (seconds)."""
import json
from math import ceil, floor, gcd, log10
from pathlib import Path

from mpmath import matrix, mp, mpf, lu_solve, sqrt

import _ramp_groups as RG
from _ramp_groups import C, Key

STORE = Path(__file__).resolve().parent/"_earned_wider_classes.json"
NEW = [(7, 10, 3, 3), (13, 19, 6, 3), (13, 19, 6, 4), (19, 25, 12, 4), (21, 25, 12, 3), (21, 25, 12, 5), (23, 25, 12, 3), (19, 25, 16, 5), (21, 25, 16, 3), (21, 25, 16, 5), (23, 25, 16, 3)]
def search(T, N, f, h, turns=400, least=mpf(1)/2000):
    """Variances that fill the budget 0.9994 and make the rest of T signers least. No size takes under 1/2000 of the budget."""
    mp.dps = 60; X, k = N - f, N - T; zs, us = range(1, k + 2), range(k + 1); kap = lambda z: 1 if z <= h else h//gcd(z, h)
    at = [(z, j) for z in zs for j in (range(1, z + 1) if z <= h else (1,))]; inner = {z: C(X, z)*(1 if z <= h else z//gcd(z, h)) for z in zs}
    A = matrix([[C(X - u - 1, j - 1)*C(u, z - j)*kap(z) for z, j in at] for u in us]); uses = [C(T - 1, j - 1)*C(k, z - j)*kap(z) for z, j in at]; b = matrix([mpf(1)/(X - u) for u in us]); share = {z: mpf(1)/len(zs) for z in zs}
    def fit(alpha):
        d = [mpf(n)*alpha[z] for (z, _), n in zip(at, uses)]; B = matrix(len(at), len(us))
        for c in range(len(at)):
            for r in range(len(us)): B[c, r] = A[r, c]/d[c]
        return B*lu_solve(A*B, b), d
    for _ in range(turns):
        w, d = fit({z: inner[z]/share[z] for z in zs}); part = {z: sqrt(share[z]*sum(w[c]**2*d[c] for c, p in enumerate(at) if p[0] == z)) for z in zs}
        share = {z: max(part[z]/sum(part.values()), least) for z in zs}; share = {z: x/sum(share.values()) for z, x in share.items()}
    up = lambda x: (lambda e: "%de%d" % (ceil(x/10.0**e), e))(floor(log10(x)) - 3); alpha = {z: up(float(inner[z]/share[z]/.9994)) for z in zs}; w, _ = fit({z: mpf(x) for z, x in alpha.items()})
    return dict(alpha=[alpha[z] for z in zs], gamma={"%d %d" % p: int(mp.nint(w[c]*2**40)) for c, p in enumerate(at) if p[1] > 1})
if __name__ == "__main__": STORE.write_text(json.dumps({"%d %d %d %d" % c: search(*c) for c in NEW}).replace("}}, ", "}},\n"))
else: RG.TABLE.update({k: v for k, v in json.loads(STORE.read_text()).items() if k not in RG.TABLE})
