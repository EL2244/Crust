"""The bounds lo, hi and cut of band opening (proofs/band-opening.md, step 4) against Decompose, MakeHint and UseHint of FIPS 204, on one coefficient near each edge.

Run: python3 band_edges.py     (about five minutes)
A case is an offset o, a digit w1, an unmasked value a of the low part, a value s of c s2 and a value e of c t0. If lo <= a < hi, the case is accepted.
It fixes the draw of u and w that leads to it, and these must hold: a + 16 s is the lift of 16 (w + v0) + u into [o, o + q), w and w - s have the high part w1,
the low part of w - s is under gamma2 - beta, the hint by the cut is MakeHint(-e, w - s + e), and UseHint with this hint gives w1 back.
Each case, accepted or not, is also compared with the verdict of A.9 in specs/gyre.md. Seven changed rules run on the same cases, and each must fail against one of the three functions.
Cases: all offsets and digits with a within 32 of lo or hi, first for all s and then for all e up to 215 in size, where the cut meets lo or hi;
and all e and digits with a within 16 of the cut, at the offsets 0 and -255.
"""
import sys
import numpy as np
from numba import njit

Q, BETA, G2, TOP = 8380417, 196, 261888, 200704
B, V0, I16 = G2 - BETA - 1, G2 - 8, pow(16, -1, Q)
RULES = ("the rule of step 4", "lo lowered by 1", "hi raised by 1", "no term in o", "no term in B", "no term for w1 = 0", "the cut raised by 1", "the cut lowered by 1")


@njit
def decompose(r):
    r = r % Q
    r0 = r % (2 * G2)
    r0 = r0 - 2 * G2 if r0 > G2 else r0
    return (0, r0 - 1) if r - r0 == Q - 1 else ((r - r0) // (2 * G2), r0)


@njit
def use_hint(h, r):
    r1, r0 = decompose(r)
    return r1 if not h else (r1 + 1) % 16 if r0 > 0 else (r1 - 1) % 16


@njit
def bounds(rule, o, w1):
    lo, hi = max(o + 16 * BETA, 16 * (V0 - B) - w1), min(o + Q - 16 * BETA, 16 * (V0 + B + 1) - w1)
    if rule == 3:
        lo, hi = 16 * (V0 - B) - w1, 16 * (V0 + B + 1) - w1
    if rule == 4:
        lo, hi = o + 16 * BETA, o + Q - 16 * BETA
    return lo - (rule == 1), hi + (rule == 2)


@njit
def cut(rule, w1, e):
    at = 16 * (G2 - e + 1 + V0) - w1 if e > 0 else 16 * (-G2 - e - (w1 == 0 and rule != 5) + 1 + V0) - w1
    return at + (rule == 6) - (rule == 7)


@njit
def case(n, rule, o, w1, a, s, e):
    """Counts: cases, accepted cases, and those against the lift, Decompose, MakeHint, UseHint and A.9."""
    lo, hi = bounds(rule, o, w1)
    at = cut(rule, w1, e)
    h = e != 0 and lo < at < hi and (a >= at if e > 0 else a < at)
    r = (a + w1) // 16 - V0
    fails = not (o + 16 * BETA <= a < o + Q - 16 * BETA and abs(r) < G2 - BETA)
    n[0] += 1
    n[6] += fails != (not lo <= a < hi) or not fails and h != (r + e > G2 or r + e < -G2 + (w1 != 0))
    if lo <= a < hi:
        X = o + (a + 16 * s - o) % Q      # the lift of x = 16 (w + v0) + u, with w1 = (u - X) mod 16
        u = (X + w1) % 16
        w = ((X - u) % Q * I16 - V0) % Q
        r1, r0 = decompose(w - s)
        n[1] += 1
        n[2] += X != a + 16 * s
        n[3] += decompose(w)[0] != w1 or r1 != w1 or abs(r0) >= G2 - BETA
        n[4] += h != (decompose(w - s + e)[0] != r1)
        n[5] += use_hint(h, w - s + e) != w1


@njit
def run(rule):
    n = np.zeros(7, np.int64)
    for o in range(-255, 1):
        for w1 in range(16):
            for edge in bounds(0, o, w1):
                for a in range(edge - 32, edge + 32):
                    for s in range(-BETA, BETA + 1):
                        case(n, rule, o, w1, a, s, 0)
                    for e in range(-215, 216):
                        case(n, rule, o, w1, a, BETA if e & 1 else -BETA, e)
    for o in (0, -255):
        for w1 in range(16):
            for e in range(-TOP, TOP + 1):
                at = cut(0, w1, e)
                for a in range(at - 16, at + 16):
                    case(n, rule, o, w1, a, BETA if a & 1 else -BETA, e)
    return n


good = True
for rule, name in enumerate(RULES):
    n = run(rule)
    ok = n[3:6].sum() > 0 if rule else n[2:].sum() == 0
    good &= ok
    print("%s %s: %d cases, %d accepted; against the lift %d, Decompose %d, MakeHint %d, UseHint %d; against A.9 %d" % ("ok  " if ok else "FAIL", name, *n), flush=True)
out = [Q - (hi - lo) for o in range(-255, 1) for w1 in range(16) for lo, hi in [bounds(0, o, w1)]]
print("values outside [lo, hi), over all offsets and digits: %d to %d" % (min(out), max(out)))
sys.exit(0 if good else 1)
