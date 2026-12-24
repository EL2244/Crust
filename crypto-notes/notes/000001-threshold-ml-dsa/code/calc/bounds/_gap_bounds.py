"""The norm of psi in Theorem 13 of proofs/lower-bounds/reject-gap.md (shared by reject-gap-priced.py and reject-widths.py)."""
import functools
from mpmath import mp, quad, ncdf, npdf, inf

cuts = lambda low: [k / 20 for k in range(round(20 * low), 190)]      # the cut-offs K that are tried


@functools.cache
@mp.workdps(30)
def psi_squared(k):
    below = quad(lambda y: ncdf(y) ** 2 / npdf(y), sorted({-inf, -4, 0, k / 2, k - 1, k - 0.3, k}))
    above = quad(lambda y: npdf(y) * (1 / npdf(k) - ncdf(-y) / npdf(y)) ** 2, [k, k + 0.3, k + 1, k + 4, k + 12])
    return float(below + above)
