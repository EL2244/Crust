"""Earned rows on ramp keys with g holders, in both formats: the model of _earned_more_present.py with the cut of the masked cost read at g, and responses modulo q."""
from fractions import Fraction as Fr
from functools import partial
from math import ceil, exp, sqrt

import _earned_more_present as MP
import _earned_shorter_attempt as SA
import _earned_wider_classes
import _rime_earned as RE
from _ramp_groups import Key, calls

_pair = MP.pair
def holders(g):
    """The modules read the cut at nine holders. This sets it to g f <= 2^-10, and keeps the factor e^(2^-10)."""
    MP.CUT = 2.0**-10*9/g; MP.pair = lambda *a: _pair(*a)*exp(2.0**-11); MP._seen.clear()
# format, widths, printed price, bits that may be lost, order and split
KEYS = {"65": (65, (5.19, 1.721), 204, 1.0, (512, 32)), "87 narrower": (87, (.7, .45), 222.1, 2.0, (384, 32)), "87 wider": (87, (1.0, .663), 242.8, 2.0, (384, 32)),
        "87 lifted": (87, (2.63, 2.03), 205.6, 1.5, (384, 32)), "87 rebalanced": (87, (3.5, .9), 267.0, 2.0, (384, 32))}      # the lifted key keeps 267.0 less 61.4 bits on rung 2
LIFT = 1.008      # on the variance of a rest in rows with a check, which stands in the search for the margin of its rounding
def drawn(v):
    """The variance of a draw of v squared steps, which a wide draw raises."""
    c = calls(v)
    if len(c) == 1: return v
    k = next((2**a for a in range(13) if v - 2**30 <= 4**a*2**30), 2**13); return 2**30 + k*k*drawn(-(-(v - 2**30)//k**2))
def exact(c, r): k = Key(*c); return sum(y*y*k.uses(z, j)*Fr(drawn(k.steps(z, r)), 4**k.bits(z, r))/Fr(str(r))**2 for (z, j), y in k.w.items())
def factor(c, pair): return ceil(10**4*max(exact(c, r) for r in pair))/10**4
def price(key, N, g, size, m0, n=0, la=44, order=None, bits=130, wide=320, **more):
    fm, pair, P, L, o = KEYS[key]; holders(g)
    k = dict(n=int(n), filters=[(1, 4.5, 1.0)], admit=(.987,)) if n else dict(check="none", filters=[(1, 4.0, .95)], admit=(.96,))
    return MP.price(fm, size, N, la, ((pair, L),), P, m0=m0*(LIFT if n else 1), wide=wide, g=g, cost=MP.masked, split=True, orders=[order or o], bits=bits, tails=MP.tails, **k, **more)
long = lambda p, c, per, b, resp, *rest: RE.schedule(p, c, per, b, resp*23//20, *rest)
def best(key, N, g, size, m0, n, start, lnj=22, q=True, **more):
    """A climb over shapes, then a wider range for chi at the shape found. q: responses of 23 bits."""
    opts = dict(lnj=lnj, rank=True, picks=SA.WIDER, low=size - N + g, **(dict(sessions=long) if q else {})); f = partial(price, key, N, g, size, m0, n, **more); r = SA.climb(f, start, opts); x = tuple(r[y] for y in ("s1", "sa", "sb", "sr", "m"))
    return min(r, f(lever=SA.lever(at=(x[1], x[2], x[4], x[3]), **opts), only=x, fine=r["chi"] + 20) or r, key=lambda y: y["kB"])
def raised(r):
    """The row with its shifts raised by nu_delta and, under a check, by the margin of the rounding to 2^-8 at E_0 = 125 or 172 times 2^-16."""
    if not r["n"]: return dict(r, nu=r["nu"] + 2e-7)
    return dict(r, nu=r["nu"]/sqrt(LIFT) + 2e-7 + sqrt(r["T"]*(1/r["sb"]**2 - 1/r["sa"]**2)*r["filt"][1]*(48*125 if r["fm"] == 65 else 59*172)*2.0**-16))
def lost(r, la=44, order=None, **how): holders(r["g"]); return MP.lost([r], *(order or (r["a"], r["R"])), la=la, **how)
