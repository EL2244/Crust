#!/usr/bin/env python3
# Figures for proofs/adaptive-flurry.md: losses by guessing, bytes of the gate, and the covers behind the obstacle.
# Use: python3 adaptive-flurry-figures.py      (about 20 s)
# Expected: the row 17 of 25 reads 20.96 24.92 4.64 768 1152; covers of 17, 82 and 414 sessions give 4.78, 6.65 and 8.72 bits;
# each control (half of the sessions dropped) prints False.
import itertools, math, random
from math import comb, log2

print("T N  log2 C(N,T-1)  log2 sum_{j<T} C(N,j)  log2 N  added bytes at |S| = T, N")
for T, N in [(2, 3), (3, 5), (7, 10), (17, 25), (67, 100)]:
    print(T, N, round(log2(comb(N, T - 1)), 2), round(log2(sum(comb(N, j) for j in range(T))), 2), round(log2(N), 2), 48 * (T - 1), 48 * (N - 1))

def cover(N, k, a, seed, tries):
    """Greedy list of k-sets (complements of signer sets) that cover every a-subset of range(N)."""
    rnd = random.Random(seed); left = set(itertools.combinations(range(N), a)); blocks = []
    while left:
        best, most = None, -1
        pool = rnd.sample(sorted(left), min(tries, len(left))) if len(left) < 4000 else None
        for n in range(tries):
            b = set(pool[n % len(pool)] if pool else rnd.sample(range(N), a))
            while len(b) < k:
                cand = [x for x in range(N) if x not in b]; rnd.shuffle(cand)
                b.add(max(cand[:6], key=lambda x: sum(tuple(sorted(c + (x,))) in left for c in itertools.combinations(sorted(b), a - 1))))
            new = sum(c in left for c in itertools.combinations(sorted(b), a))
            if new > most: best, most = b, new
        blocks.append(best); left -= set(itertools.combinations(sorted(best), a))
    return blocks

def covers(N, blocks, a):
    return all(any(set(c) <= b for b in blocks) for c in itertools.combinations(range(N), a))

N, T = 25, 17
for a, tries in ((2, 20), (3, 12), (4, 6)):
    B = cover(N, N - T, a, 1, tries)
    print("a", a, "sessions", len(B), "covers", covers(N, B, a), "control", covers(N, B[len(B) // 2:], a),
          "most for one party", max(sum(x not in b for b in B) for x in range(N)),
          "bits", round(log2(comb(N, T - 1) / comb(N - a - 1, T - 1)), 2))

# Root mean squares of the MSIS solution, with tests at 1.15 sigma. Row for 25 makers: widths of one nonce, 12 bits a value of w.
q, sy, se, k = 8380417, 21989.5, 2463.7, 1.15
e = math.sqrt(se ** 2 + (q / 2 ** 12) ** 2 / 12)
print("sessions on 17-sets for one key, at 314 a party:", 25 * 314 // 17, " keys to reach all 17-sets:", round(comb(25, 17) / (25 * 314 // 17)))
print("solution rms", round(k * sy * (T + math.sqrt(T))), round(k * (T * e + math.sqrt(T * e * e + 1500 ** 2))), "test at", round((k - 1) * math.sqrt(2 * 1280), 1), "deviations")
x, xe = k * sy * (T + math.sqrt(T)), k * (T * e + math.sqrt(T * e * e + 1500 ** 2))
print("length over q", round(math.sqrt(1280 * x * x + 1536 * xe * xe) / q, 2), " 17 aligned nonces at five deviations over the stock bound", round(T * 5 * sy / 724481, 2))
