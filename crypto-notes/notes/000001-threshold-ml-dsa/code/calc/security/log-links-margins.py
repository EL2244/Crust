"""Counts of ML-KEM exchanges for which a proof pays: links of Gyre on a log, and kept encapsulations of majority Moulin.

Run: python3 log-links-margins.py
The counts are those of proofs/gyre-async-links.md and of section 10 of specs/moulin-majority-ahead.md.
"""
import sys
from itertools import combinations
from math import comb, log2

HOURS = log2(20 * 365.25 * 24)
pairs = lambda n, r, meet=1: (1 + r) * comb(n, 2) + meet * r * n * n  # pairs of identity keys over r resharings
print("Counts of exchanges between honest parties, log2")
for t, n, f in ((3, 5, 1), (7, 10, 3), (17, 25, 8), (67, 100, 33)):
    m = t + min(f, n - t)
    print("%d of %d: each session %.1f; each hour for 20 years %.1f; lasting, 2^15 resharings %.1f, 2^22 resharings %.1f"
          % (t, n, 64 + log2(comb(m, 2)), HOURS + log2(comb(n, 2)), log2(pairs(n, 2**15)), log2(pairs(n, 2**22))))
print("25 parties, 2^15 resharings, false chain: twice the pairs of committees %.1f, any two meet %.1f; staggered starts %.1f; N^2 a session %.1f"
      % (log2(pairs(25, 2**15, 2)), log2(comb(25 * (1 + 2**15), 2)), 64 + log2(600), 64 + log2(625)))

print("\nKept encapsulations, keys times the cap for a key, log2: 2^15 committees of 25; 2^13 committees of 100")
for name, count in (("keys", lambda k, n: k), ("any two committees meet, no restart", lambda k, n: 2 * k + 1),
                    ("the same, 2^10 restarts of each place", lambda k, n: 2 * k + log2(2 + 2**10)),
                    ("neighbours alone meet, no restart", lambda k, n: k + log2(3 * n) + 1),
                    ("neighbours alone, 2^10 restarts", lambda k, n: k + log2(3 * n) + log2(2 + 2**10))):
    print("%s: %.1f; %.1f" % (name, count(log2(25) + 15, 25), count(log2(100) + 13, 100)))

listed = lambda n, r, far: sum(abs(a // n - b // n) <= far for a, b in combinations(range(n * (1 + r)), 2))  # key a sits in committee a // n
met = all(listed(n, r, 1) == pairs(n, r) and listed(n, r, r) == comb(n * (1 + r), 2) for n in (3, 4, 5) for r in (1, 2, 6))
control = listed(4, 6, 2) != pairs(4, 6)
print("\nok  " if met else "\nFAIL", "the formulas count the listed pairs of keys on short chains of committees")
print("ok  " if control else "FAIL", "control: committees that also meet at distance two give another count")
sys.exit(0 if met and control else 1)
