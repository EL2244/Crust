"""The search of earned_adaptive_nearer.py: rows of earned_nearer_costs.py at a pair of widths and a loss of our choice."""
from functools import partial

import earned_nearer_costs as NC
from earned_nearer_costs import NR, SA, SH, bounds, setting, spread

PAIR, PRICE = (.7, .5), 227.0
def row(L, h, n, pr=PAIR, P=PRICE, vs=None):
    """As row() of earned_nearer_costs.py, with the loss L and a list of multipliers that starts lower."""
    k = dict(setting(h, n, 0), lim=8.05); base = partial(NR.price, 87, 17, 25, 44, ((pr, L),), P); opt = dict(lnj=22, rank=True, picks=SA.WIDER, draws=6.25)
    r = SA.climb(base, (118000, 42000, 22000, 65000, 34), opt, **k); x = tuple(r[y] for y in ("s1", "sa", "sb", "sr", "m")); k = dict(setting(h, n, 0, spread(r)), lim=8.05)
    at = lambda **m: base(lever=SA.lever(at=(x[1], x[2], x[4], x[3]), **opt), only=x, fine=r["chi"], **k, **m)
    f, top = bounds(r, h); vs = [v for v in vs or ((18, 22, 26) if not n else (27, 32, 37)) if v*top*r["nu"]**2/59 <= .05]
    v, y = min(((v, at(cost=SH.shaped(v*r["nu"]/59, f, top, n=6))) for v in vs), key=lambda z: z[1]["kB"])
    return dict(y, v=v, f=f, top=top, h=h, sets=0, lnj=22)
JOBS = [(L, h, n) for L in (.7, 2.0) for h, n in ((6, 0), (6, 1e6), (9, 1e7), (9, 0))]
