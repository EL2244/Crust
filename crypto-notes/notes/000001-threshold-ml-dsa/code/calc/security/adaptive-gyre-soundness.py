# Soundness rates and binomial factors of Gyre's two engines under adaptive corruption, and a play of a dealer on a log that
# reads its challenge before it picks who falls. The degree e is that of specs/gyre-async.md, or that of the lasting dealing.
# Run: python3 adaptive-gyre-soundness.py
from hashlib import shake_256
from itertools import combinations
from math import ceil, comb, log2, prod
import numpy as np
q = 8380417
lq = log2(q)
sizes = [(n, f, t, min(f, n - t)) for n in range(3, 129) for f in range(1, (n - 1) // 2 + 1) for t in range(2 * f + 1, n + 1)]
spec = lambda n, f, t, a: 12 if t + a <= 38 else 16
wide = lambda n, f, t, a: 12 if n <= 26 else 16 if n <= 115 else 18
worst = lambda g, e: round(max(log2(g(*s)) - e(*s) * lq for s in sizes), 2)
static = lambda n, f, t, a: 28 * (t + a) ** 2 * comb(f + a + 1, a)
fresh = lambda n, f, t, a: 29 * (t + a) ** 2 * comb(t + a - 1, f + 1)
lasting = lambda n, f, t, a: 29 * n * n * comb(n - 1, f + 1)
both = lambda n, f, t, a: max(lasting(n, f, t, a), 28 * comb(t + a, f) * comb(n - 1, f + 1))  # old and new committee of one size
print("static rate (the static proof prints -238.36):", worst(static, spec))
print("control that must miss it, binom(f + a, a):", worst(lambda n, f, t, a: 28 * (t + a) ** 2 * comb(f + a, a), spec))
print("adaptive rate, specified e:", worst(fresh, spec), " lasting dealing, specified e:", worst(lasting, spec), " its own e:", worst(lasting, wide))
print("control, e = 12 up to N = 27:", worst(lasting, lambda n, f, t, a: 12 if n <= 27 else wide(n, f, t, a)))
print("sizes where 28 M binom(M, f), the quantum rate of checks of products, exceeds the dealing's rate:",
      sum(28 * m * comb(m, f) > 29 * m * m * comb(m - 1, f + 1) for m in range(3, 129) for f in range(1, (m - 1) // 2 + 1)))
# X^e - 10 is irreducible mod q if 10 generates the group and each prime of e divides q - 1 (q is 1 mod 4)
primes = (2, 3, 11, 31)
assert all((q - 1) % p == 0 and pow(10, (q - 1) // p, q) != 1 for p in primes)
def smooth(e):
    for p in primes:
        while e % p == 0:
            e //= p
    return e == 1
degrees = [e for e in range(12, 40) if smooth(e)]
print("degrees with X^e - 10 irreducible:", degrees, " control, q - 1 over these primes:", smooth(q - 1), " 14:", smooth(14))
print("T N f | binom(N,f) | factor on hiding | resharings for one bit at gap 52.0 | e of the lasting dealing, specified e | both unions at the first, least e")
for n, f, t in [(5, 1, 3), (10, 3, 7), (25, 8, 17), (37, 12, 25), (100, 33, 67)]:
    a = min(f, n - t); x = log2(2 * comb(n - a, f) * (n - f - a)); b = log2(both(n, f, t, a))
    print(t, n, f, "|", round(log2(comb(n, f)), 1), "|", round(x, 1), "|", round(52.0 - x, 1), "|", wide(n, f, t, a), spec(n, f, t, a), "|",
          round(b - wide(n, f, t, a) * lq, 1), min(e for e in degrees if b - e * lq < -238.36))
print("least e for both unions, over all sizes:", min(e for e in degrees if max(log2(both(*s)) for s in sizes) - e * lq < -238.36))
print("coordinator, T f | guess, sum over sizes | second term at 2^18 rows and 2^23 claims | at the check's cap: rows, term")
for n, f, t in [(5, 1, 3), (10, 3, 7), (25, 8, 17), (100, 33, 67), (128, 42, 86)]:
    rows = ceil((121 * 137077 + 2944) / (t - f))  # 121 attempts, a list of T members
    print(t, f, "|", round(log2(sum(comb(n, j) for j in range(f + 1))), 1), "|",
          round(log2(comb(t + f, f + 2) * 2 ** 18 + 2 ** 23 + 30) - 16 * lq, 1), "|",
          round(log2(rows), 1), round(log2(comb(t + f, f + 2) * rows + 16 ** 6 + 30) - 16 * lq, 1))

# The play, modulo a small prime. A corrupt dealer gives each other member two random values, one for each column, and hashes all
# of them into the weight of the second column (call 0 of D5, with one value to a column, and with no keys, streams or trees).
# It then looks for f + 2 members whose scores lie on one polynomial of degree f and names this polynomial as Sigma. An honest
# member says good if its score is Sigma at its position. The dealer wins if T members say good, at most f are corrupt, and the
# values of the honest members that say good lie on no polynomials of degree f.
p, T, f, M, calls = 65537, 10, 4, 14, 20000
def through(xs, ys, at):
    return sum(y * prod((at - b) * pow(a - b, -1, p) for b in xs if b != a) for a, y in zip(xs, ys)) % p
def wins(late):
    fixed = set() if late else set(range(2, T - f - 1))  # beside the dealer at position 1, the fewest falls that give T goods
    sets = list(combinations([x for x in range(2, M + 1) if x not in fixed], f + 2))
    defect = np.zeros((len(sets), M + 1), dtype=np.int64)
    for row, s in zip(defect, sets):
        row[list(s)] = [pow(prod(a - b for b in s if b != a), -1, p) for a in s]
    rng, won = np.random.default_rng(1), 0
    for _ in range(calls):
        col = rng.integers(0, p, (2, M + 1))
        score = (col[0] + int.from_bytes(shake_256(col.tobytes()).digest(16), "little") % p * col[1]) % p
        for k in np.flatnonzero(defect @ score % p == 0)[:1]:
            s = sets[k][:f + 1]
            passes = [x for x in range(2, M + 1) if through(s, [int(score[a]) for a in s], x) == score[x]]
            fallen = {1} | (set([x for x in range(2, M + 1) if x not in passes][:f - 1]) if late else fixed)
            good = [x for x in passes if x not in fallen]
            off = any(through(good[:f + 1], [int(c[a]) for a in good[:f + 1]], x) != c[x] for c in col for x in good[f + 1:])
            won += len(fallen) <= f and len(good) + len(fallen) >= T and off
    return won, round(calls * (1 - (1 - 1 / p) ** len(sets)))
print("dealer at T, f, M = 10, 4, 14, wins in 20,000 calls and wins expected from the sets that it tries | falls after the challenge: %d, %d" % wins(True),
      "| control, falls fixed ahead: %d, %d" % wins(False),
      "| the static count of sets and members allows", round(calls * comb(f + 1 + M - T, f + 1) * (M - f - 2) / p))
n, f, t, a = max(sizes, key=lambda s: log2(fresh(*s)) - spec(*s) * lq)
print("size of the worst adaptive rate, T f M:", t, f, t + a, "| log2 of the growth there, bound:", round(log2(fresh(n, f, t, a) / static(n, f, t, a)), 1),
      " sets of the play:", round(log2(comb(t + a - 1, f + 2) / comb(t + a - max(1, t - f - 2), f + 2)), 1))
