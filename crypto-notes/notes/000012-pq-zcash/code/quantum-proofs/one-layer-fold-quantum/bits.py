#!/usr/bin/env python3
"""Evaluate Theorems 1, 2, 3, 5 and 6, and the costs of the attacks of Section 7."""
import sys
from math import expm1, floor, log1p, log2, pi, sqrt

sys.dont_write_bytecode = True
import shapes


class Set:
    """Digest bits n and round-error bits e. N, m and e0 are also in bits.
    With m = None there are no light positions."""

    def __init__(s, n, e, N=29, m=None, e0=160, logq=192, const=None):
        s.n, s.p, s.eps, s.eps0 = n, 2.0**-n, 2.0**-e, 2.0**-e0
        s.N, s.h, s.ht, s.logq = 2.0**N, 1024, 128, logq
        s.light = m is not None
        s.m = 2.0**m if s.light else s.N + 2 * s.h
        s.ef = 63 / 2.0**logq
        s.c2, s.c3 = (const, const) if const else (2, 3)  # constants of Lemma A

    def kappa(s, T):
        return s.c3 * s.p * (1 + sqrt(6 * T * s.p))**2

    def e2(s, eps):
        return s.c2 * eps + 4 * eps * eps


def classical(s, T, eps):
    return T * eps + T * T * s.p / 2


def thm1(s, T, eps):
    d = eps + T * s.p
    rise = eps**1.5 * expm1(1.5 * log1p(T * s.p / eps)) if eps else d**1.5
    return ((1 + d) * 2 * sqrt(s.c2) / (3 * s.p) * rise + sqrt(T * d / (1 - d)))**2


def col(s, T):
    return thm1(s, T, 0)


def thm2(s, TA, TC):
    T = TA + TC
    return col(s, T) + (sqrt(s.e2(s.eps)) * (TA + sqrt(TC)) + sqrt(4 * T**3 * s.p / 3))**2


def terms(s, TA, D, TC, DC):
    T = TA + TC
    k = s.kappa(T)
    own = lambda eps: sqrt(s.e2(eps)) * (sqrt(D * TA) + sqrt(TC))
    lk = lambda c: sqrt(k * c * D * T * min(T / 2, TA)) + sqrt(k * c * DC * TC * T)
    cl = 2 * s.c3 * T * s.p * (sqrt(D * TA) + sqrt(DC * TC))**2
    return T, k, own, lk, cl


def second_order(s, TA, D, TC=0, DC=0):
    T, k, own, lk, _ = terms(s, TA, D, TC, DC)
    R0 = own(s.eps0) + lk(3 * s.N)
    return R0, ((D * sqrt(TA) + DC * sqrt(TC)) * sqrt(k * s.ht * s.N) * R0
                + k * s.N / 2 * sqrt(T) * (TA * sqrt(D) + TC * sqrt(DC)))


def thm3(s, TA, D, TC=0, DC=0):
    _, _, own, lk, cl = terms(s, TA, D, TC, DC)
    extra = second_order(s, TA, D, TC, DC)[1] if s.light else 0
    return cl + (own(s.eps) + lk(s.m) + extra)**2


def thm5(s, TA, D, mstar=16, Lw=2**14):
    T, _, own, lk, cl = terms(s, TA, D, 0, 0)
    return cl + (own(s.ef) + (1 + sqrt(Lw * mstar * T * s.p)) * lk(3 * mstar))**2


def thm6(s, TA, u, TC=0, D=2.0**46, L=2.0**62, Q=2.0**48, ns=2.0**32, lam=256):
    T, u1 = TA + TC, u + 1
    k = s.kappa(T)
    ow = lambda eps: sqrt(s.e2(eps)) * (2 * sqrt(D * TA) + sqrt(2 * TC))
    lw = lambda c: sqrt(2 * k * c * D) * T
    dr = sqrt(ns * u * T * 2.0**-lam)
    amp = ow(s.eps) + lw(s.m + 3 * u1) + dr
    if s.light:
        amp += 2 * D * sqrt(k * s.ht * s.N * T) * (ow(s.eps0) + lw(3 * s.N + 3 * u1) + dr)
        amp += k * s.N * T * sqrt(D * T)
    later = sqrt(k * Q * T * min((s.N + 2 * s.h + 3 * u1) * L, T))
    return min(6 * L * T * T * s.p, col(s, T)) + (amp + later)**2


def bits(bound, level=1.0):
    """log2 of the T at which the bound reaches the level."""
    lo, hi = 1.0, 230.0
    for _ in range(60):
        mid = (lo + hi) / 2
        try:
            over = bound(2.0**mid) >= level
        except (OverflowError, ValueError):
            over = True
        lo, hi = (lo, mid) if over else (mid, hi)
    return lo


def show(name, bound):
    down = lambda x: floor(10 * (x + 0.005)) / 10
    one, half = bits(bound), bits(bound, 0.5)
    print(f"  {name:46} {down(one):6.1f} {down(half):6.1f}   ({one:.3f}, {half:.3f})")


D62, D40 = 2.0**62, 2.0**40
P1 = lambda **k: Set(256, 132, N=25.2, **k)
P2 = lambda **k: Set(392, 264, logq=320, **k)
PD = lambda n=336, e=192.3, m=14.4, **k: Set(n, e, m=m, logq=256, **k)
WIDE = lambda **k: PD(360, 197, None, **k)
ROWS = [("P1, any depth", P1, None), ("P1, depth 2^62", P1, D62), ("P1, depth 2^40", P1, D40),
        ("P2, any depth", P2, None), ("PD, depth 2^62, slack", PD, D62),
        ("PD, depth 2^62, no slack", lambda **k: PD(m=None, **k), D62),
        ("wide PD, depth 2^62, no slack", WIDE, D62)]
layer = lambda s, D: (lambda T: thm3(s, T, D) if D else thm1(s, T, s.eps))
fold = lambda s, D: (lambda T: thm5(s, T, D) if D else thm1(s, T, s.ef))

print("Bits at bound 1 and at 1/2, rounded down with tolerance 0.005; no honest queries")
print("One layer")
show("P1, classical", lambda T: classical(P1(), T, P1().eps))
for name, make, D in ROWS:
    show(name, layer(make(), D))
show("P1, collisions alone", lambda T: col(P1(), T))
show("(256, 2^-129), any depth", layer(Set(256, 129), None))
show("(336, 2^-192), slack", layer(PD(e=192), D62))
show("(344, 2^-193.2), slack", layer(PD(344, 193.2), D62))
show("PD, digest terms alone, slack", layer(PD(e=400), D62))
print("The fold")
for name, make in (("P1", P1), ("P2", P2), ("PD", PD)):
    show(name + ", classical", lambda T: classical(make(), T, make().ef))
for name, make, D in ROWS:
    show(name, fold(make(), D))
s48 = Set(384, 264, logq=320)
show("P2 with 48-byte digests, classical", lambda T: classical(s48, T, s48.ef))
show("P2 with 48-byte digests, any depth", fold(s48, None))
print("15 layers and the fold, added")
for name, make, D in ROWS:
    show(name, lambda T: 15 * layer(make(), D)(T) + fold(make(), D)(T))
show("P2, any depth, fold with 48-byte digests", lambda T: 15 * layer(P2(), None)(T) + fold(s48, None)(T))
show("P1, 16 collision terms", lambda T: 16 * col(P1(), T))
print("One layer, with 6 in place of the constants 2 and 3")
for name, make, D in ROWS:
    show(name, layer(make(const=6), D))
show("(344, 2^-193.2), slack", layer(PD(344, 193.2, const=6), D62))

print("Theorem 6, window 2^46")
for name, u in (("running hash", 2**25.3), ("last 2^10 fields", 2**10)):
    show("P1, no slack, " + name, lambda T: thm6(P1(), T, u))
    show("PD, slack, " + name, lambda T: thm6(PD(), T, u))
show("(336, 2^-177.7), slack, running hash", lambda T: thm6(PD(336, 177.7, e0=157), T, 2**25.3))
show("(328, 2^-177.2), slack, last 2^10 fields", lambda T: thm6(PD(328, 177.2, e0=157), T, 2**10))
# Salts from mined blocks, at w = 2^20 honest queries per round: half the budget mines, and keeps
# the window open for T/2w rounds, while the other half searches.
show("P1, salts from proof of work", lambda T: thm6(P1(), T / 2, 2**25.3, D=max(2.0**46, T / 2**21)))

print("Amplitude that the ideal-cipher conjecture adds (log2)")
for name, fixed, T in (("P1", 198, 65.5), ("P2", 710, 130.5), ("PD", 710, 128)):
    print(f"  {name}, {fixed} bits fixed, 2^{T} queries: {log2(2 + sqrt(32)) + T - fixed / 2:.1f}")
print("P1 under the conjecture: the constant 6 and this amplitude")
added = lambda T: (2 + sqrt(32)) * T * 2.0**-99
show("the added amplitude alone", lambda T: added(T)**2)
for name, make, D in ROWS[:3]:
    show("one layer, " + name, lambda T: (sqrt(layer(make(const=6), D)(T)) + added(T))**2)
for name, make, D in ROWS[1:3]:
    show("the fold, " + name, lambda T: (sqrt(fold(make(const=6), D)(T)) + added(T))**2)

print("Honest queries alone at P1 (log2 of the bound; D_C = 2^40, no slack)")
for c in (63, 71):
    TC = 2.0**c
    print(f"  T_C = 2^{c}: Theorem 1 {log2(thm1(P1(), TC, P1().eps)):.1f},"
          f" Theorem 2 {log2(thm2(P1(), 0, TC)):.1f}, Theorem 3 {log2(thm3(P1(), 0, 0, TC, D40)):.1f}")

s, T = PD(), 2.0**128
R0, extra = second_order(s, T, D62)
print(f"PD at 2^128 queries (log2): kappa N D T {log2(s.kappa(T) * s.N * D62 * T):.1f},"
      f" R0^2 {2 * log2(R0):.1f}, last two terms of Theorem 3 {log2(extra):.1f}")


def attack(n, logq, mode, gain, most, calls=1, chained=False):
    """log2 cost of 1 <= b <= most collisions (none if most = 0), then a search of
    density 2^gain(b)/q.
    At bounded depth the two phases share the 2^62 rounds. If chained, the collisions
    come one after another, and so do the calls of one try."""
    best = float("inf")
    for b in range(min(1, most), most + 1):
        dens = min(1.0, 2.0**(gain(b) - logq))
        if mode == "classical":
            cost = b * 1.25 * 2**(n / 2) + calls / dens
        elif mode == "quantum":
            cost = b * 2.55 * 2**(n / 3) + calls * pi / 2 / sqrt(dens)
        else:
            shares = [0] if b == 0 else [1 - 2**(-i / 4) for i in range(1, 60)]
            cost = min((b**(1.5 if chained else 1) * 3.2 * sqrt(2.0**n / (f * D62)) if b else 0)
                       + calls**(2 if chained else 1) * 2.4 / (dens * (1 - f) * D62) for f in shares)
        best = min(best, cost)
    return log2(best)


print("Attacks: log2 queries, classical / quantum, at P1, P2 and PD (depth 2^62)")
# A try of J + S absorbs the 64 field elements of step 7.
TRY = [shapes.up(64 * f.e, f.step) for f in (shapes.P1[0].f, shapes.P2[0].f, shapes.PD[0].f)]
print("  calls in a try of J + S:", *TRY)
SETS = [(256, 192, "quantum", TRY[0]), (392, 320, "quantum", TRY[1]), (336, 256, "depth", TRY[2])]
for name, gain, most, calls, chained in (
        ("J'", lambda b: b, 181, 1, False), ("S", lambda b: 31, 0, 2, False),
        ("J + S", lambda b: 31 + b, 60, None, True),
        ("R, 16 wallet proofs", lambda b: 16 * b, 9, 1, True),
        ("R, 8 merge proofs", lambda b: 8 * b, 18, 1, True),
        ("R, layout C", lambda b: b, 181, 1, True)):
    print(f"  {name:22}", "   ".join(
        " / ".join(f"{attack(n, q, m, gain, most, calls or c, chained):5.1f}" for m in ("classical", mode))
        for n, q, mode, c in SETS))
print(f"  S at P1, depth 2^62: {attack(256, 192, 'depth', lambda b: 31, 0, 2):.1f}")
print(f"  181 collisions at P1: {log2(181 * 1.25) + 128:.1f} / {log2(181 * 2.55) + 256 / 3:.1f}")
# The table size K that minimizes K + (pi/2) sqrt(2^n/K), or K + 2.4 * 2^n/(D K) at depth D.
print(f"  table for one collision (log2 entries): {log2(pi / 4) * 2 / 3 + 392 / 3:.1f} at P2,"
      f" {log2(2.4) / 2 + (336 - 62) / 2:.1f} at PD")
print("Least digest at which the attack costs 2^128:",
      next(n for n in range(256, 400) if attack(n, 320, "quantum", lambda b: 31 + b, 60, TRY[1]) >= 128), "(J + S, P2),",
      next(n for n in range(256, 400) if attack(n, 256, "depth", lambda b: b, 181) >= 128), "(J', PD)")
