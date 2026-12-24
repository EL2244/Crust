# The bytes that one folder hands to the next: the messages of one fold, and the witness of the accumulated claim.
from math import ceil, log2

# Osadnik, ePrint 2026/1809, Table 7: log2 of the coordinates of a witness, and kB sent in one fold
TABLE = [("LatticeFold+", 27, 100), ("Neo", 26, 140), ("Cyclo", 27, 31.8), ("PikkuFold", 27, 5.53)]
print("scheme, coordinates, kB of one fold, MB of a witness at one bit a coordinate")
for name, n, fold in TABLE:
    print(f"  {name:13} 2^{n} {fold:6} {2**n / 8e6:6.1f}")

# SuperNeo keeps k claims, each with a witness of n digits below b in absolute value. Together they spell one vector
# with entries below b^k. A fold of K + k such claims needs (K + k) T (b - 1) < b^k, where T is the expansion factor
# of the challenges (Dall'Ava, ePrint 2026/1857, Remark 4.18, with T = 128 and b = 2). A merge folds two accumulators.
T, b = 128, 2
def least_k(fresh, accumulators):
    return next(k for k in range(1, 64) if (fresh + accumulators * k) * T * (b - 1) < b**k)
k = least_k(1, 2)
print("SuperNeo: least k for one fresh claim and one accumulator", least_k(1, 1), "or two accumulators", k)
print("coordinates, MB of the accumulated witness at k =", k)
for n in (17, 20, 21, 26):
    print(f"  2^{n} {2**n * ceil(log2(2 * b**k - 1)) / 8e6:6.2f}")
