# Random-oracle bounds, the room in the note tree, a holder's inner digests and the searches with many targets.
from math import exp, factorial, log2

from units import REBUILD

YEAR, BLOCK = 365.25 * 86400, 75


def tail(m, k):  # P[Poisson(m) >= k]
    if m < 1:
        return exp(-m) * sum(m**i / factorial(i) for i in range(k, k + 40))
    return 1 - exp(-m) * sum(m**i / factorial(i) for i in range(k))


def nodes(n):  # inner nodes per key in a shard of n random keys
    return sum(tail(n / 8**i, 4) / (n / 8**i) for i in range(40))


def show(name, *xs):
    print(f"  {name}: " + ", ".join(f"{x:.5g}" if abs(x) < 1e4 else f"{x:,.0f}" for x in xs))


print("log2 queries at which a bound reaches 1")
show("quantum collision, 3q^3/2^256", (256 - log2(3)) / 3)
show("quantum preimage of zero, (2q+1)^2/2^256", 256 / 2 - 1)
show("Lemma 6 at u = 2^30: classical, quantum", 256 - 30, (256 - 30 - 3) / 2)

print("both scales")
show("years of blocks under 21 ternary levels", 3**21 * BLOCK / YEAR)
show("the same, with 4,096 of every 3^8 slots in use", 4096 * 3**13 * BLOCK / YEAR)
show("bits per key for the order in a leaf, at most", log2(factorial(3)) / 3)
sweep = [nodes(1e5 * 8 ** (j / 1000)) for j in range(1000)]  # the count is nearly periodic in log N
show("inner nodes per key: least, greatest", min(sweep), max(sweep))
show("bytes per key at one digest each", 32 * min(sweep), 32 * max(sweep))
show("the greatest, as a share of 28 bytes", 32 * max(sweep) / 28)

for tps, c in ((100, 5), (50000, 8)):
    shard = 2 * tps * YEAR / 8**c
    bits = 3 * (c + 17)
    print(f"{tps} transactions per second")
    show("inner nodes per key in years 1, 10, 30", *[nodes(shard * y) for y in (1, 10, 30)])
    show("seconds to rebuild a shard in years 1 and 30", *[shard * y * REBUILD for y in (1, 30)])
    show("log2 steps of four Grover searches, depth 17", bits / 2 + 2)
    show("log2 trials to deepen one of 2^20 known nullifiers", bits + (log2(24) - 20) / 4)
