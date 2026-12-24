# Terms for Rime on a ramp beside committees that the adversary holds (proofs/second-committees-rime-nunatak.md, section 2).
# Command, from code/: python3 calc/security/second-committees-ramp.py
# Part 1 prints the small terms of Theorems 2.3 to 2.5. Part 2 checks them against the bounds for one description.
# Each check has a control.
from decimal import Decimal as Dec, getcontext
from math import comb, cosh, log, sinh, sqrt

getcontext().prec, getcontext().Emin, getcontext().Emax = 60, -10**7, 10**7
PI = Dec("3.14159265358979323846264338327950288419716939937511")
P = lambda x: Dec(2) ** Dec(x)
lg = lambda x: float(Dec(x).ln() / Dec(2).ln())
rt = lambda x: Dec(x).sqrt()
word = lambda ok: "pass" if ok else "WRONG"
must_fail = lambda ok: "DID NOT FAIL" if ok else "fail"
cD = lambda lD: 1 + min(J * sinh(s) / sqrt(cosh(s)) for J in range(1, 80) for s in [lD * log(2) / (2 * J)])
T, N, f, K = 17, 25, 8, 50
FLD, PIECES = comb(N - 1, T - 1), comb(N, T - 1)
HID = PIECES + N * (5 + 4 * (N - 1) + comb(N - 1, 2))  # values of one run at each place, shared keys twice
SETS = sum(comb(N, j) for j in range(f + 1))


def terms(lD, ids, runs, R0, R1, bound, local=None, Q=P(128), n=P(96), Qc=P(68), Qs=P(64), one=False):
    """Lattice advantages, EUF and failures of ML-KEM at zero; CCA priced by a search for 32 bytes, 4 D Q r 2^-256 for a cell.
    local = (v, r) takes the second count of slots. one = True takes the counts of the theorems for one description."""
    D, s, k = P(lD), Q + n, f
    cells, r = (ids * (N - 1) * R0, 1) if local is None else (ids * local[0] * (N - 1), local[1])
    R = min(R1, N * R0) if bound else R0
    col = 4 * (2 * rt(2 * D * Q) + rt(n)) ** 2 * s / P(512)
    rp = 7 * rt((D * Q + Q + n + 43216 * K * Qs) * 2701 * K * Qs / P(6094))
    Z = P(-219) + P(-540) + (Qc ** 2 / P(385) if bound else 0) + 4 * (rp + 4 * (P(-219) * 5 + K * Qs * P(-350)) ** (1 - Dec(1) / 181)) ** (1 - P(-14))
    eq = N * R0 ** 2 / P(256) + (0 if bound else R0 * Qc ** 2 / P(385))
    out = {}
    for adaptive in (False, True):
        h = N - f if one and not adaptive else N
        plain = one and not adaptive
        eo = max(Dec("1.01") * R0 * (1 if plain else N) / P(256), R1 / P(256), Qc / P(384))
        x = 2 * rt(D * Q * eo) + 2 * PI * rt(6 * k * s / P(512)) * (2 * rt(k * D * Q) + k * n)
        lv = [(h if one else ids, 512), (h * R0 if one else runs, 512), (h * h * R1, 256), (R0 * (1 if plain else FLD), 256),
              ((comb(h, 2) + 1) * R1, 256), (R1 * Qc, 512)] + ([(Qc, 512)] if bound else [])
        if one:
            cells, r = (comb(h, 2), R0) if adaptive else (comb(h, 2) * R0, 1)
        ct = cells * r
        if not adaptive:
            hid = sum((2 * rt(D * Q * m) + rt(3 * n * m)) ** 2 / P(b) for m, b in lv + [(2 * h * R0 if one else 2 * N * N * R0, 256)])
            early = 0 if one else n * N * N * R0 / P(256)
            out["static"] = col + hid + early + eq + ct * 4 * D * Q / P(256) + (rt(3 * n * eo + P(-1000) + R * Z) + x) ** 2
            continue
        xh, eh = sum(2 * rt(D * Q * m / P(b)) for m, b in lv), sum(3 * n * m / P(b) for m, b in lv)
        mu, Kem = 2 * r / P(256), cells * 4 * D * Q * r / P(256)
        xk = Dec(cD(lD)) * rt(Kem) + 4 * rt(D * cells * Q * mu)
        e = 2 * Kem + cells * (2 * rt(D * Q * mu) + rt(n * mu)) ** 2 + ct ** 2 / P(256) + eq + eh + 4 * n * eo + P(-1000)
        out["adaptive"] = col + (rt(e + SETS * R * Z) + x + 2 * rt(D * Q * eo) + xk + xh) ** 2
    out["slots"], out["search"] = cells * r, 4 * D * Q * R / P(225)
    Qh = P(128)
    out["classical"] = (3 * N * N * R0 + (R0 + R1) * HID) * Qh / P(256) + eq + 5 * Qh ** 2 / P(513) + (ids + runs) * Qh / P(512)
    return out


print("1. 17 of 25, all holder sets; log2 of the small terms at Q = Qh = 2^128, n = 2^96, Qc = Qoff = 2^68, Qs = 2^64")
print("   case | slots | classical, paid once | depth: static sum, search in ST; adaptive sum, search times the sets up to f")
Rb = Dec(2 ** 10 * 4 * 16) / N
cases = [("one description, 25 seeds, one run each", 25, 25, 1, 1, False, None),
         ("one description among 2^20 seeds, 2^64 runs in all", P(20), P(64), 1, 1, False, None),
         ("2^10 seeds in four descriptions each, 16 runs, first count", P(10), P(64), Rb, Rb, False, None),
         ("the same, second count", P(10), P(64), Rb, Rb, False, (4, 16)),
         ("state reset, 2^20 seeds, R0 = 1, R1 = 2^24", P(20), P(64), 1, P(24), True, None)]
below = True
for name, ids, runs, R0, R1, bound, local in cases:
    row = [terms(lD, Dec(ids), Dec(runs), Dec(R0), Dec(R1), bound, local) for lD in (40, 64)]
    print(f"   {name} | {lg(row[0]['slots']):.1f} | {lg(row[0]['classical']):.1f} | " + "; ".join(
        f"2^{lD}: {lg(t['static']):.1f}, {lg(t['search']):.1f}; {lg(t['adaptive']):.1f}, {lg(t['search'] * SETS):.1f}" for lD, t in zip((40, 64), row)))
    below &= all(t["static"] < t["search"] and t["adaptive"] < t["search"] * SETS for t in row)
print(f"   each sum lies under its search: {word(below)}; control, static, at 2^30 seeds: "
      f"{must_fail((lambda t: t['static'] < t['search'])(terms(40, P(30), P(64), Dec(1), Dec(1), False)))}")
meet = next(l for l in range(5, 60) if (lambda t: t["static"] > t["search"])(terms(40, P(l), P(64), Dec(1), Dec(1), False)))
print(f"   one description, first count: the static sum passes the search from 2^{meet} counted seeds on")

print("2. The counts for one description give the sums that security/resets-lift-ramp.py prints (n = 2^90, depth 2^40, with CCA)")
for l1, st, ad in ((0, -76.8, -65.5), (24, -53.3, -51.0)):
    t = terms(40, Dec(25), Dec(25), Dec(1), P(l1), True, n=P(90), one=True)
    print(f"   R1 = 2^{l1}: {lg(t['static']):.1f}, {lg(t['adaptive']):.1f}: {word(abs(lg(t['static']) - st) < 0.06 and abs(lg(t['adaptive']) - ad) < 0.06)}")
t = terms(40, Dec(25), Dec(25), Dec(1), Dec(1), True, n=P(90))
print(f"   control, with the counts for lists that are named late: {must_fail(abs(lg(t['static']) + 76.8) < 0.06)} ({lg(t['static']):.1f})")
