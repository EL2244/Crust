#!/usr/bin/env python3
"""Sampler constants and a reference implementation (writeup/SPEC.md section 5).
sampler.py rust|lean prints the tables of the base sampler; sampler.py LOG2_WIDTH... prints ladders. Widths are s = s0 sqrt(W), s0^2 = pi / ln(2048/2045)."""
import sys
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import log, log2, pi, gcd, isqrt, ceil
S0SQ = pi / log(2048 / 2045)
S0SQ_LO, S0SQ_HI = Fraction(214308, 100), Fraction(214310, 100)
T, F = 255, 96

@lru_cache(None)
def tables():
    """FAST: cumulative 31-bit masses of magnitudes 0..95, each rounded down. SLOW: cumulative
    127-bit law of what FAST leaves out, each mass rounded down, the remainder on magnitude 0."""
    rho = [2045**(j*j) * 2048**(T*T - j*j) for j in range(T + 1)]
    w = [rho[0]] + [2 * r for r in rho[1:]]
    Z = sum(w)
    a = [(w[j] << 31) // Z if j < F else 0 for j in range(T + 1)]
    R = (1 << 31) - sum(a)
    b = [(((w[j] << 31) - a[j] * Z) << 127) // (R * Z) for j in range(T + 1)]
    b[0] += (1 << 127) - sum(b)
    return list(accumulate(a[:F])), list(accumulate(b[:T]))

def _last(W, goal):
    """Least W' = z1^2 W + z2^2 with gcd(z1, z2) = 1 and goal <= W' <= 82 W; least z1 on ties."""
    best = None
    for z1 in range(1, 10):
        z2 = isqrt(max(goal - z1 * z1 * W - 1, 0)) + 1
        while gcd(z1, z2) != 1: z2 += 1
        n = z1 * z1 * W + z2 * z2
        if n <= 82 * W and (best is None or n < best[0]): best = (n, z1, z2)
    return best

def ladder(s_min):
    """Steps (9, z2) with z2 the largest integer <= sqrt(W) prime to 3, then one tuning step."""
    goal = ceil(Fraction(s_min)**2 / S0SQ_LO); W = 1; l = []
    while W < goal:
        s = _last(W, goal)
        if s is None:
            z2 = isqrt(W); z2 -= z2 % 3 == 0; s = (81 * W + z2 * z2, 9, z2)
        W = s[0]; l.append(s[1:])
    b = 255
    for z1, z2 in l: b = z1 * b + 255 * z2
    assert b <= 2**61
    L = len(l) + 1
    return dict(steps=l, W=W, s2_lo=W * S0SQ_LO, s2_hi=W * S0SQ_HI, log2_s=log2(W * S0SQ) / 2,
                base_samples=L, words_per_sample=L / 2, max_abs=b, log2_dist=log2(L) - 116)

def coset_ladder(s_beta_min, kappa):
    """Ladder for the coset sampler; the width reached is s / 2^kappa."""
    d = ladder(Fraction(s_beta_min) * 2**kappa); S = 2**d["log2_s"]
    d.update(kappa=kappa, s_beta=S / 2**kappa, words_per_sample=d["words_per_sample"] + 1,
             log2_dist=log2(2**d["log2_dist"] + pi / (4 * S * S) + 4 * (2.0**-64 + 2.0**(kappa - 128)) / S + 2.0**-150))
    return d

def gauss_words(l, n): return 32 + (n * (len(l) + 1) + 1) // 2

def gauss(l, coins, n):
    fast, slow = tables(); L = len(l) + 1; base = []
    pool = [sum(t <= ((coins[2*i+1] << 64 | coins[2*i]) >> 1) for t in slow) for i in range(16)]
    for w in coins[32:gauss_words(l, n)]:
        for x in (w & 0xffffffff, w >> 32):
            m = sum(t <= x >> 1 for t in fast)
            if m == F: m = pool.pop(0) if pool else 0
            base.append(-m if x & 1 else m)
    out = []
    for i in range(n):
        y = base[i * L]
        for j, (z1, z2) in enumerate(l): y = z1 * y + z2 * base[i * L + 1 + j]
        out.append(y)
    return out

def coset(l, kappa, c, coins):
    n = len(c); x = gauss(l, coins, n); at = gauss_words(l, n)
    return [(x[i] - (c[i] >> (128 - kappa)) + (c[i] >> 127 << kappa) - (coins[at + i] < (c[i] >> (64 - kappa)) % 2**64)
             + (1 << (kappa - 1))) >> kappa for i in range(n)]

def cbd2(coins, n):
    nib = lambda i: coins[i // 16] >> (4 * (i % 16))
    return [(nib(i) & 1) + (nib(i) >> 1 & 1) - (nib(i) >> 2 & 1) - (nib(i) >> 3 & 1) for i in range(n)]

def bits(coins, n): return [coins[i // 64] >> (i % 64) & 1 for i in range(n)]

def shuffle(coins, v):
    v = list(v)
    for i in range(len(v)):
        j = coins[i] * (i + 1) >> 64; v[i], v[j] = v[j], v[i]
    return v

def _rows(v, per, width, ind):
    return "".join(ind + " ".join("0x%0*x," % (width, x) for x in v[i:i+per]) + "\n" for i in range(0, len(v), per))

if __name__ == "__main__":
    if sys.argv[1] == "rust":
        fast, slow = tables()
        print("//! Base sampler tables, written by params/sampler.py.\n")
        print("pub const FAST: [u32; %d] = [\n%s];\n" % (F, _rows(fast, 6, 8, "    ")))
        print("pub const SLOW: [u128; %d] = [\n%s];" % (T, _rows(slow, 2, 32, "    ")))
    elif sys.argv[1] == "lean":
        fast, slow = tables()
        print("/-! Base sampler tables, written by params/sampler.py. -/\nnamespace Sylvanite.Spec.Sample\n")
        print("def fastTable : List Nat := [\n%s]\n" % _rows(fast, 6, 8, "  ").rstrip(",\n"))
        print("def slowTable : List Nat := [\n%s]\n" % _rows(slow, 2, 32, "  ").rstrip(",\n"))
        print("end Sylvanite.Spec.Sample")
    else:
        for t in sys.argv[1:]:
            d = ladder(2**float(t))
            print(t, "samples", d["base_samples"], "log2 s %.5f max %.2f" % (d["log2_s"], log2(d["max_abs"])), "W", d["W"], d["steps"])
