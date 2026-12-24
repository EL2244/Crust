"""Bytes, rounds, streams and sizes of the changes in proofs/pingo-adaptive.md, and the price of guessing the corrupt set.

Run: python3 adaptive_costs.py   (about a minute)
"""
import importlib
from itertools import combinations
from math import ceil, comb, erfc, isqrt, log2, sqrt

import numpy as np
from scipy.optimize import linprog

import _pingo as sc
from _adaptive import *
from _few import at_rounds
from _shared_fixed import HI, LO, START, M, mp, mpf, scale

sc.sys.path.insert(0, str(Path(sc.__file__).absolute().parents[1] / "margins"))
sis = importlib.import_module("_coresvp").sis

PRINTED = [(9.5, 13.5), (10.0, 13.9), (14.1, 20.7), (10.2, 14.2), (13.7, 21.8), (16.6, 30.4), (17.7, 34.7), (19.4, 40.5), (26.1, 63.5), (35.7, 91.0),
           (16.4, 20.6), (13.0, 16.4), (13.7, 17.9), (17.9, 22.2), (39.5, 55.7), (81.9, 120.4)]
RAISED = {"ramp 5 5 3": (1.08, 12), "ramp 9 13 7": (1.55, 14), "ramp 13 19 13": (1.70, 14), "ramp 17 25 17": (2.03, 15), "cover 9 13 9": (2.87, 17)}  # adaptive_tilt.py
LOAD, old_prices, old_pool = {5: 2 / 3, 7: 3 / 5, 9: 3 / 5}, sc.prices, sc.pool_bytes


def new_pool(signers, *a, **k):
    up, down, rounds = old_pool(signers, *a, **k)
    return up + 32 * (signers - 1), down + 32 * (signers - 1), rounds + 1


def new_prices(signers, f, active, n, K, load=None):
    up, down, few = old_prices(signers, f, active, n, K, load)
    up[2] += (load or active / signers) * 32 * (f + 1) * (active - 1) / active / 1000  # the gates of an active signer, in the mean over its places
    return up, down, few


def price(t, f, a, top, passes, n, load, new):
    sc.ENTRIES, sc.prices, sc.pool_bytes = (NEW, new_prices, new_pool) if new else (OLD, old_prices, old_pool)
    pts = sc.schedules(t, f, a, top, passes, n, load)
    return at_rounds(pts, 5), sc.other(pts, 5, 3), sc.other(pts, 5, 5), sum(sc.proof_bytes(t, f, a))


print("1. Row | kB sent; received at five rounds: as printed (control), with the changes, at the raised level | sent after the message | proof, B: before, after")
for (name, (b, top, n, first, second)), printed in zip(ROWS.items(), PRINTED):
    kind, t, parties, a = name.split()[0], *map(int, name.split()[1:])
    f, load = F[t], LOAD[parties] if kind == "planes" else None
    passes = sc.pad(a, parties, 1, sc.STOCK, first, second)[1]
    level, chain = RAISED.get(name, (top, n))
    x, y, z = price(t, f, a, top, passes, n, load, False), price(t, f, a, top, passes, n, load, True), price(t, f, a, level, passes, chain, load, True)
    print(f"   {name} | {x[0]:.1f}; {x[1]:.1f}, {y[0]:.1f}; {y[1]:.1f} (+{100 * (y[0] / x[0] - 1):.1f}%; +{100 * (y[1] / x[1] - 1):.1f}%), {z[0]:.1f}; {z[1]:.1f}"
          f" | {x[2]:.1f}, {y[2]:.1f} | {x[3]}, {y[3]}")
    assert abs(x[0] - printed[0]) < 0.06 and abs(x[1] - printed[1]) < 0.06

print("2. T, f, active | pool: bytes added each way, rounds | MB of streams before and after: a call, a block, an attempt")
entry = lambda m: 4 + 2 * (m + 43) / 8
for t, f, a, n, printed in ((5, 2, 3, 12, 0.0649), (7, 3, 4, 14, 0.275), (9, 4, 7, 13, 1.63), (13, 6, 13, 14, 38.6), (17, 8, 17, 15, 692)):
    one = lambda e: sum(k * entry(m) for m, k in e.values()) + 19 * 32
    call = lambda e: (((a - a / t) * comb(t - 2, f) + a / t * comb(t - 1, f)) * one(e) + 2 * (f + 1) * 32 * comb(t - 1, f)) / 1e6
    coin = sc.coin_bits(a, n) / 8
    attempt = ((94 + n + 8 * coin + 256 * (sc.engine_check(a, n, sc.POOL)[0] + t) / sc.POOL) * comb(t - 1, f) + 13 * (a - 1) * comb(t - 2, f)) / 8e6
    veil, block = (a - 1) * 1536 * 3 * 2**23 / 8380417 / 1e6, (257 * entry(9) + entry(31)) * comb(t - 1, f) / 1e6
    print(f"   {t}, {f}, {a} | {32 * (t - 1)}, {new_pool(t, f, a, n)[2]} | {call(OLD):.3g}, {call(NEW):.3g}; {block:.3g}, "
          f"{block + sum(map(entry, SIZES16)) * comb(t - 1, f) / 1e6:.3g}; {attempt:.2g}, {attempt + veil:.2g}")
    assert abs(call(OLD) / printed - 1) < 0.005

print("3. The sixteen radii: shell | least, largest | centre | m | D^2 / 4^m")
for l, ((lo, hi), c, m) in enumerate(zip(ENDS12, CENTRES, SIZES16)):
    print(f"   {l} | {lo}, {hi} | {c} | {m} | {max(c - lo, hi - c)**2 / 4**m:.2f}")
    assert max(c - lo, hi - c) < 2**(m + 2) and lo <= (LO[l] + 2**99 >> 100) and (HI[l] + 2**99 >> 100) <= hi
ranks = max(4 * ((s - 1 - low) // 2) * (s - 1 - low - (s - 1 - low) // 2) + 1 for s, low in zip(START, START[1:]))
print(f"   two-sided (R3): the number is at most 2^{log2(ranks):.2f}; its root adds {ranks / 4**31:.2f} and its three squares {(4 * isqrt(ranks) + 4) / 4**16:.2f}")
assert ranks < 2**64 and ranks / 4**31 <= 0.25 and (4 * isqrt(ranks) + 4) / 4**16 <= 1.01
print("   bits of the sum of all terms, for any entries that have their lengths: T | (R3), (R11), the largest of all equations")
for t, f in F.items():
    e = lambda m: 2.0**(sc.bits(m, t, f, 43) - 1) + 17 * comb(t - 1, f) * 2.0**(m + 43) + 2.0**32
    rank = e(31) + 2.0**32 * (1 + e(0))
    r3, r11, r9 = 4 * (rank + M)**2 + e(31)**2 + 3 * e(16)**2 + 1, e(15) + e(14), 2.0**129 + 2 * e(63)**2 + e(32)**2 + e(33)
    print(f"   {t} | {ceil(log2(r3))}, {ceil(log2(r11))}, {ceil(log2(r9))}")
    assert max(r3, r11) < r9 < 2.0**249
peak = lambda l: 32 * float((lambda r: (scale(l) * r * mp.exp(mpf(5) / 4 - r * r / 512))**256)(min(max(mpf(16), mpf(LO[l]) / 2**112), mpf(HI[l]) / 2**112)))
best = [peak(l) for l in range(16)]
print(f"   mean tries at the best rate of each shell: {', '.join(f'{x:.1f}' for x in best)}; sum {sum(best):.0f}, or {sum(ceil(x / 0.9) for x in best)} at whole rates"
      f" with each chance under 0.9 (control: 14, 1.3 and 29 are printed for the shells 0, 7 and 15)")
assert [round(best[0]), round(best[7], 1), round(best[15])] == [14, 1.3, 29]

print("4. Guessing: row | bits for sets of f, for all sets up to f | largest set with no active set | floor with uniform sets, with the best weights | blocks with open images")
BLOCKS = {5: "012 013 014 234", 7: "013 026 045 124 156 235 346", 9: "013 027 048 056 124 158 167 235 268 346 378 457"}
BOUND, COUNTS = {5: 5 / 4, 7: 29 / 18, 9: 7 / 3}, {5: 6, 7: 28, 9: 72}
mask = lambda s: sum(1 << i for i in s)


def active(kind, t, n, a):
    if kind == "planes":
        blocks = [set(map(int, w)) for w in BLOCKS[n].split()]
        out = [w for w in map(set, combinations(range(n), a)) if not any(w <= u for u in blocks)
               and all(sum(1 / len(w - u)**2 for u in blocks if i not in u) <= BOUND[n] + 1e-9 for i in w)]
        assert len(out) == COUNTS[n]
        return {mask(w) for w in out}
    return {mask(s[(p + j) % t] for j in range(a)) for s in combinations(range(n), t) for p in range(t if a < t else 1)}


for name in ROWS:
    kind, t, n, a = name.split()[0], *map(int, name.split()[1:])
    f = F[t]
    if a == t:  # all sets of T can be active, and the uniform weights are the best
        size, lp = a - 1, comb(n, f) / comb(a - 1, f)
    else:
        sets = active(kind, t, n, a)
        free = [u for u in range(1 << n) if not any(u & w == w for w in sets)]
        top = [u for u in free if not any(u | 1 << i in known for i in range(n) if not u >> i & 1)] if (known := set(free)) else []
        size, ks = max(u.bit_count() for u in top), [mask(k) for k in combinations(range(n), f)]
        rows_ = np.array([[float(u & k == k) for k in ks] + [-1.0] for u in top])
        lp = 1 / linprog([0] * len(ks) + [1], rows_, [0] * len(top), [[1.0] * len(ks) + [0]], [1]).fun
    shown = {"stock 5 5 3": 10, "planes 5 7 3": 7, "planes 5 9 3": 12}.get(name)
    print(f"   {name} | {log2(comb(n, f)):.1f}, {log2(sum(comb(n, j) for j in range(f + 1))):.1f} | {size} | {log2(comb(n, f) / comb(size, f)):.1f}, {log2(lp):.1f}"
          + (f" | {shown}, {log2(shown):.1f} bits" if shown else " |"))
assert round(log2(comb(25, 8)), 1) == 20.0 and round(log2(comb(10, 3)), 1) == 6.9  # control

print("5. The bound for MSIS in the lower bound, on keys with masked sums: row | bound | the most in the second part | classical core-SVP bits | honest values fail a test")
price_ = lambda b: sis(1536, 2816, log2(8380417), b, "linf", "classical")["lattice"]["bits"]
WHOLE = {"ramp 5 5 3": (43, 9), "ramp 5 7 3": (76, 16), "ramp 5 7 5": (15, 3), "ramp 5 9 3": (107, 22), "ramp 7 10 4": (203, 42), "ramp 7 10 7": (43, 9),
         "ramp 9 13 7": (122, 25), "ramp 9 13 9": (65, 13), "ramp 13 19 13": (134, 28), "ramp 17 25 17": (247, 51), "planes 5 5 3": (5.2, 5.2),
         "cover 7 10 7": (8.2, 8.2), "cover 9 13 9": (11.3, 11.3)}  # deviations of the whole key, proofs/pingo-keys.md, Table 2
print(f"   control, ML-DSA-65's own bound 1,048,184: {price_(1048184):.1f} bits")
assert round(price_(1048184), 1) == 176.1
for name, (one, two) in WHOLE.items():
    kind, t, n, a = name.split()[0], *map(int, name.split()[1:])
    f, (s1, s2) = F[t], (sqrt(ROWS[name][3]**2 // a), sqrt(ROWS[name][4]**2 // a - 5592406))
    left = a - (f if a == t else 1)
    bound, second = 7 * s1 * (sqrt(left) + left) + 2**18, a * (7 * s2 + 8184) + 2**19 + 49 * 8 * two
    sets = comb(n, a) if a == t else len(active(kind, t, n, a))
    miss = sets * (a * f / n * 2816 + 1280) * erfc(7 / sqrt(2))
    print(f"   {name} | {bound / 1e6:.2f} million | {second / 1e6:.2f} million | {price_(bound):.0f} | {miss:.1e}")
    assert second < bound < 8380417 / 2 and 49 * 8 * one < 2**18 and miss < 0.05


def kernel(b1, b2, q=8380417):
    """log2 of a union bound on the chance of a kernel vector in a box, as in ../security/adaptive-rime-nilas.py."""
    terms = [log2(comb(256, r)) + (256 - r) * (5 * log2(2 * b1 + 1) + (6 * log2(2 * b2 + 1) if q**(r / 256) <= 16 * b2 else 0) - 6 * log2(q))
             for r in range(256) if q**(r / 256) <= 16 * b1]
    return max(terms) + log2(sum(2**(x - max(terms)) for x in terms))


worst = max(kernel(16 * one, 16 * two) for one, two in WHOLE.values())
print(f"6. Two vectors within 8 deviations of the whole key with one image: 2^{worst:.0f} or less; control, pieces in [-4, 4]: 2^{kernel(8, 8):.0f} (printed -16431)")
assert worst < -700 and round(kernel(8, 8)) == -16431
