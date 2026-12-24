"""Further counts for Serac for large groups (proofs/serac-large.md, section 6), on pair keys and the profiles of moulin_large_costs.py.

Run:  python3 moulin_large_more.py              (about ten seconds)
"""
import sys
from functools import lru_cache
from math import sqrt

import moulin_large_costs as C
from _large import Large

SET = ((25, 8, 17, 5, 3, (24, 24, 30, 255)), (34, 11, 23, 6, 3, (20, 20, 36, 270)), (50, 16, 34, 8, 4, (14, 14, 36, 288)), (64, 21, 43, 8, 4, (12, 12, 44, 264)), (100, 33, 67, 8, 4, (8, 8, 68, 272)))


@lru_cache(None)
def signs(groups, x, r, kits):
    """The chance that a batch in two stages signs. groups: attempts on each nonce. A challenge is admitted with chance 0.985, and each stage passes the window
    with chance x. The last stage takes a kit. A release signs with chance r and closes the other attempts on its nonce."""
    if not groups or not kits:
        return 0
    go = lambda n: signs(((groups[0] - 1,) if groups[0] > 1 else ()) + groups[1:], x, r, n)
    return (1 - 0.985 * x) * go(kits) + 0.985 * x * ((1 - x) * go(kits - 1) + x * (r + (1 - r) * signs(groups[1:], x, r, kits - 1)))


class Lists(Large):
    """The share of each price that a dealer lists to the coordinator: all that a party sends but its terms, MACs and salts."""
    more = 1
    def listed(s, *a): return s.more * Large.listed(s, *a)
    def gate(s, n=1, kind="wire"): return s._per(s.listed(s.M - s.d - 2, s.k - 1) / s.out, 0, kind, n)
    def opened(s, n=1, kind="wire", public=True): return s._per((s.k * s._shape(kind)[2] - 1) / s.out, 0, kind, n)
    def lift(s, n, m=None, points=True, masks=True): return s.drawn(n)[0] + s.opened(m or n)[0] + masks * s._per((s.k * s.l / s.w - 1) / s.out, 0, "wire", 1)[0], 0
    def by_values(s, n=1, products=True, kind="wire", public=False, single=False): return s.drawn(n, kind, single)[0], 0
    def batch(s, *a, **k):
        one = Large.batch(s, *a, **k); s.more = 2
        two = Large.batch(s, *a, **k); s.more = 1
        return dict(one, sent=two["sent"] - one["sent"])


def field(x, name):
    return float(x["at"].split(name + " ")[1].split(",")[0])


print("1. T of N, slots | chance that a first batch signs | kB of points of the key | MB that all parties send in a batch of parts, and the lists among them")
chance, share = [], []
for M, f, T, w, l, size in SET:
    e = Large(M, f, w=w, lanes=l)
    x = C.pick(C.rows(e, T, size=size), C.AT[1])
    n = min(6, e.k)
    spread = tuple(e.k // n + (i < e.k % n) for i in range(n))      # k attempts on six nonces, three at most on each
    chance.append(signs(spread, sqrt(field(x, "window")), field(x, "test") * field(x, "format"), 4))
    nF, nW = C.groups(e, C.LC.USED[C.CODES[M, f][0]])
    points = 2816 * 23 / 8 + 128 * 62 * w / 8 + 1280 * 17 * w / 8 + 2 * 32 * nF + 2 * 4 * e.ell / 8 * nW + 256 * 32      # s1 and s2; Gamma; s1 in equal slots; K and K', twice; sigma
    parts = [M * next(y for y in C.rows(k, T, size=size, first="fill") if y["profile"] == x["profile"])["programs"][0] / 1e6 for k in (e, Lists(M, f, w=w, lanes=l))]
    share.append(parts[1] / parts[0])
    print("   %d of %d, %d | %.3f | %.1f | %.0f, %.0f" % (T, M, e.k, chance[-1], points / 1e3, *parts))
C.check("six attempts on six nonces at the rates of 17 of 25 on seeds sign with the 0.85 of moulin_variants_costs.out", abs(signs((1,) * 6, sqrt(0.305 / 0.985), 0.90, 4) - 0.85) < 0.005)
C.check("control: with one kit they do not", signs((1,) * 6, sqrt(0.305 / 0.985), 0.90, 1) < 0.6)
C.check("lists are between half and two thirds of a batch of parts", all(0.5 < s < 2 / 3 for s in share))

print("2. Levers at 67 of 100")
e = Large(100, 33)
x = C.pick(C.rows(e, 67), C.AT[1])
product, bit = e.gate(23, "residue")[0], e.drawn(23, "residue")[0] + e.opened(23, "residue")[0]
print("   bits sent: a product of residues %.2f; a random bit modulo q, from a drawn residue and its opened square, %.2f; 23 such bits %.0f; a place of a core %.0f" % (product, bit, 23 * bit, x["core"][0] * 8e3 / 1536))
low, attempts = x["parts"]["low"][0], float(x["at"].split("; ")[1].split(" ")[0])
by_elements = low * e.opened(23, "residue")[0] / (23 * (e.d + 1) / 67)
print("   the low part, kB a signature: by values %.1f; by elements %.1f, and %.1f for one echo in each attempt; saved %.1f" % (low / 1e3, by_elements / 1e3, 32 * 66 * attempts / 1e3, (low - by_elements - 32 * 66 * attempts) / 1e3))
sys.exit(1 if C.bad else 0)
