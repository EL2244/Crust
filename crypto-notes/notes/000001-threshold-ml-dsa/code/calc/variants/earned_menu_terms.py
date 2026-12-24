"""Terms of earned responses on a menu under quantum queries, and the share that a void coin takes (proofs/rime-earned-nearer-properties.md).

Run: python3 earned_menu_terms.py   (a few seconds)
Part 1 counts what the proof reads of the chain. Part 2 sums the terms in queries. Nothing is priced here.
"""
import sys
from itertools import combinations
from math import comb, log2, pi, sqrt

ok = []
def check(name, holds): ok.append(bool(holds)); print("ok  " if holds else "FAIL", name, flush=True)

print("Part 1. The chain")
def out(G, N): return G[sum(G) % len(G)] if len(G) > 2 else G[1] if 2*(G[1] - G[0]) <= N else G[0]
def up(G, N): return tuple(x for x in G if x != out(G, N))
def dealer(G, N): return G[0] if len(G) == 1 else dealer(up(G, N), N)
wide = lambda g, h: sum(comb(g - 2, z - 2) for z in range(2, h + 1))
groups = lambda H, h: [G for z in range(1, h + 1) for G in combinations(H, z)]
sets = [tuple(range(a, a + 9)) for a in (0, 7, 16)] + [(0, 3, 4, 8, 13, 14, 19, 21, 24)]
check("each group holds its dealer, a chain stays inside its group and never sends out the dealer; control seen to fail: the least member as dealer",
      all(dealer(G, 25) in G and (len(G) == 1 or dealer(G, 25) != out(G, 25) and set(up(G, 25)) < set(G)) for H in sets for G in groups(H, 9)) and any(G[0] == out(G, 25) for G in groups(sets[0], 3) if len(G) > 1))
check("hidden fields in the input of a link, g = 9: w' = %d, %d, %d at h = 6, 7, 9, against w = %d in a root at h = 5; counted on four sets of holders" % (wide(9, 6), wide(9, 7), wide(9, 9), comb(7, 3)),
      all(sum(H[0] in G and H[-1] in G for G in groups(H, h)) == wide(9, h) for H in sets for h in (6, 7, 9)))

def terms(h, chain, lq, ld, runs=0, deal=False, p=1., ln=104, lc=68, T=17, N=25):
    """The bound of Theorem 1 with all advantages and Z at zero."""
    Q, D, n, R, Qc, g, k = 2.**lq, 2.**ld, 2.**ln, 2.**runs, 2.**lc, N - T + 1, T - 1
    s, t = Q + n, lambda x: 2.**-x
    B = lambda m, kap: (2*sqrt(D*Q*m) + sqrt(3*n*m))**2*t(kap/2)*t(kap/2)
    col, sr = 4*(2*sqrt(2*D*Q) + sqrt(n))**2*t(256)*s*t(256), 2*pi*sqrt(6*k*s*t(256))*(2*sqrt(k*D*Q) + k*n)*t(128)
    sd, salt = 2*g*Qc*t(384), sqrt(s*t(256))*t(128)
    name, xn = B(g*Qc, 512) + g*Qc*Qc*t(385) + (3*n + s)*sd + salt**2, 2*sqrt(D*Q*sd) + sqrt(s*sd) + sr + salt
    if deal: return (col + B(1, 256) + 3*B(2, 512) + (sqrt(name + B(h if chain else 1, 256) + B(1, 256) + B(1, 512) + N**3*t(256)) + xn)**2)/p
    once = B(g, 512) + 2*B(g*R, 512) + B(1, 256) + B((1 + wide(g, h) if chain else comb(g - 2, h - 2))*R, 256) + n*t(255) + N**3*R*R*t(256)
    return col + once + (sqrt(3.03*n*t(256) + R*(name + B(1, 256) + N**3*t(255) + t(200))) + 2*sqrt(1.01*D*Q*t(256)) + sr + sqrt(R)*xn)**2
def void(ld, **k):
    lo, hi = ld, 260.
    while hi - lo > .01: mid = (lo + hi)/2; lo, hi = (mid, hi) if terms(lq=mid, ld=ld, **k) < 1 else (lo, mid)
    return int(10*lo)/10
print("\nPart 2. Terms in queries at Q = 2^128, n = 2^104, Q_c = 2^68, one run: sum over u = DQ 2^-256; log2 at D = 2^40, 2^64; void from")
for name, k in (("groups of five, no chain, runs", dict(h=5, chain=0)), ("the same, a deal", dict(h=5, chain=0, deal=True)), ("chained sixes, runs", dict(h=6, chain=1)), 
                ("chained sixes, a deal", dict(h=6, chain=1, deal=True)), ("the same, p = 0.89", dict(h=6, chain=1, deal=True, p=.89)), ("chained nines, runs", dict(h=9, chain=1)), ("chained nines, a deal, p = 0.82", dict(h=9, chain=1, deal=True, p=.82))):
    v = [log2(terms(lq=128, ld=d, **k)) for d in (40, 64)]
    print("   %s: %.0f u; %.1f, %.1f; 2^%.1f, 2^%.1f" % (name, 2**(v[1] + 64), *v, void(40, **k), void(64, **k)))
check("control: with no chain and no check the sums are those of earned_quantum_terms.out, 160 u and 12 u", [round(terms(5, 0, 128, 64, deal=x)*2.**64) for x in (False, True)] == [160, 12])
calls = log2(10**7*259 + 2**23*10 + 154046*2*9)
check("a run of one party makes under 2^40 calls for samples (259 each), copies, chains and links: 2^%.1f on nines with 10^7 samples; omega lies under 2^%d at G = 4,096, m = 41, Q_a <= 2^64" % (calls, log2(2*4096*9) + 64 + 4*(7*41 - 2048) + 1), calls < 40)

print("\nPart 3. A coin of 12 bits voids %.2f%% of the attempts that are asked for among 17 signers and %.2f%% among 25" % tuple(100*(1 - (1 - 2**-12)**x) for x in (17, 25)))
print("%d of %d checks hold" % (sum(ok), len(ok))); sys.exit(0 if all(ok) else 1)
