# Load, state and work of the pruned nullifier set at 100 and 50,000 transactions per second.
# Unit times are read from saved benchmarks: of the cell prototype in the keyed-data mode, and of the two scans.
from math import ceil, exp, factorial, log2

from units import CLEAR, REBUILD, TRIAL, UPD9, UPD17, UPD80

YEAR, DAY, BLOCK, EPOCH = 365.25 * 86400, 86400, 75, 4096
STREAM = (1656, 1784)  # bytes per cell: diversified KEM, wrapped ML-KEM-1024
BODY = (2250, 2378)
RAW_SPACE = 65536


def fmt(x):
    if isinstance(x, (list, tuple)):
        return ", ".join(fmt(y) for y in x)
    return f"{x:.4g}" if isinstance(x, float) and abs(x) < 1e4 else f"{x:,.0f}" if isinstance(x, float) else str(x)


def show(name, x):
    print(f"  {name}: {fmt(x)}")


def tail(m, k):  # P[Poisson(m) >= k]
    if m < 1:
        return exp(-m) * sum(m**i / factorial(i) for i in range(k, k + 40))
    return 1 - exp(-m) * sum(m**i / factorial(i) for i in range(k))


def depth(n):  # mean depth of an absence path in a shard of n random keys
    return sum(tail(n / 8**i, 4) for i in range(40))


def siblings(e):  # mean nonempty siblings on a level, where e(w) is the chance that w given children are all empty
    return .75 * (4 - 2 * e(1) - e(2) - e(3)) + .25 * (3 - e(1) - 2 * e(3))


def deep_path(n):  # mean packed bytes of a path that four matching keys push to 18 levels, in a shard of n keys
    levels = sum(siblings(lambda w: exp(-w * n / 8**(l + 1))) for l in range(17))
    return 11 + 32 * (levels + siblings(lambda w: (1 - w / 8)**4) + 4 / 8)


def all_hit(targets, hits):  # mean time until each target has its hits, when each is hit at rate 1
    step = 1e-3
    return step * sum(1 - tail(step * (i + .5), hits)**targets for i in range(int(60 / step)))


print("unit times, core-ms per key")
show("Cleared; Update at depth 9, 17, 80", [1e3 * x for x in (CLEAR, UPD9, UPD17, UPD80)])
show("Cleared plus Update", [1e3 * (CLEAR + x) for x in (UPD9, UPD17, UPD80)])
show("rebuilding a trie, µs per key", 1e6 * REBUILD)
show("trials of a cell, µs", [1e6 * x for x in TRIAL])

for tps, c, db, cf in ((100, 5, 10, 8), (50000, 8, 15, 10)):
    cells = tps * BLOCK; keys = 2 * cells; cap = 2 * cells; shards = 8**c
    lam = keys / shards; N = 2 * tps * YEAR; years = (1, 10, 30)
    print(f"\n{tps} transactions per second")
    show("keys per block; per year", (keys, N))
    show("transactions per second that the block subtree sustains", min(cap, 3**db // 2) / 2 / BLOCK)
    show("keys per shard and block; hours to fill a batch of 256", (lam, 256 / lam * BLOCK / 3600))

    print(" validators")
    wait = 127.5 / lam; window = wait + 128 + 59.5
    show("blocks a key waits for its batch; in the window; with undo data", (wait, window, window + 128))
    show("unpruned growth, TB per year", N * 32 / 1e12)
    show("keys in windows and undo data, mean GB", (window + 128) * keys * 32 / 1e9)
    show("bound of Proposition 1, GB", (255 * shards + 384 * keys) * 32 / 1e9)
    show("the same with full blocks, GB", (255 * shards + 384 * 2 * cap) * 32 / 1e9)
    show("pairs, GB", (shards + keys / 256 * 192) * 40 / 1e9)
    show("log lengths, GB", shards * 192 / 1e9)
    show("bodies of 128 blocks, GB", [128 * cells * b / 1e9 for b in BODY])
    show("two epochs of four nullifiers per transaction, GB", 2 * EPOCH * 4 * cells * 32 / 1e9)
    items = ceil(cap / 64) + 1024
    show("cap on items; items needed per block", (items, keys / 256))
    show("three years' backlog: days to drain; core-hours",
         (3 * N / 256 / (items - keys / 256) * BLOCK / DAY, 3 * N * UPD9 / 3600))

    print(" provers and holders")
    show("cores for Cleared and Update, depth 9 and 17", [2 * tps * (CLEAR + u) for u in (UPD9, UPD17)])
    show("eager insertion, core-seconds per block", [keys * u for u in (UPD9, UPD17)])
    show("mean path depth in years 1, 10, 30", [depth(N * y / shards) for y in years])
    show("longest path, bytes", 128 * (85 - c) + 96)
    show("packed bits per key in years 1, 10, 30", [258 - log2(N * y) for y in years])
    show("holders' growth at 28 bytes per key, TB per year", N * 28 / 1e12)
    show("one shard in years 1, 10, 30, MB", [N * y * 28 / shards / 1e6 for y in years])
    show("growth of a shard that takes 1% of the load, times", .01 * shards)
    show("rebuild in year 10: core-hours; TB of keys", (10 * N * REBUILD / 3600, 10 * N * 32 / 1e12))

    print(" wallets")
    show("nullifiers per day, GB", 2 * tps * DAY * 32 / 1e9)
    show("stream per day, GB", [tps * DAY * s / 1e9 for s in STREAM])
    show("archive of the stream, TB per year", [tps * YEAR * s / 1e12 for s in STREAM])
    show("trials per day, core-hours", [tps * DAY * t / 3600 for t in TRIAL])
    show("cores to keep up with full blocks", [cap / BLOCK * t for t in TRIAL])
    show("MB per second for full blocks", [cap / BLOCK * s / 1e6 for s in STREAM])
    catch = [tps * DAY * t / BLOCK for t in TRIAL]
    show("block intervals to catch up on a day, on one core", catch)
    show("days offline after which such a pass outlasts 47 and 54 blocks", (47 / max(catch), 54 / min(catch)))
    show("room for 10^6 entries, GB", 1e6 * (64 * db + 250) / 1e9)

    print(" deepening, log2 trials")
    show("four own keys past depth 9 and 17", [9 * (c + d) / 4 + log2(24) / 4 for d in (9, 17)])
    show("one key beside three filed, depth 9, years 1, 10, 30",
         [-log2((m := N * y / 8**(c + 9))**3 / 6 * exp(-m)) for y in years])
    show("a set for every batch of a year", 9 * (c + 17) / 4 + log2(24 * N / 256) / 4)
    show("  its share of filings; small items per block", (4 / 256, keys / 16))
    size = [deep_path(N * y / shards) for y in years]
    show("  a deep path's packed bytes in years 1, 10, 30", size)
    show("  sets per block that fill the raw-path space", [RAW_SPACE / s for s in size])
    show("sets of five for a day, years 1, 10, 30",
         [(12 * (c + 17) + log2(120 * RAW_SPACE / s * DAY / BLOCK)) / 5 for s in size])
    show("a named nullifier; one Grover search", (3 * (c + 17) + 2, 3 * (c + 17) / 2))
    show("28 named nullifiers", 3 * (c + 17) + log2(all_hit(28, 4)))

    print(f" fused variant, c = {cf}, year 10")
    n = 10 * N / 8**cf; rate = keys / 8**cf; queued = 1 - exp(-2.5 * rate)  # a fact waits 2.5 blocks
    deep = tail(n / 8**6, 3)
    show("share of steps that need more than 6 levels; per block", (deep, deep * keys))
    show("log2 trials: an own key past depth 6; four past depth 17", (-log2(deep), 9 * (cf + 17) / 4 + log2(24) / 4))
    show("roots and journal, GB", (8**cf * 32 + 72 * keys * 192) / 1e9)
    show("share of keys queued, with prompt flushes", queued)
    show("mean days until a shard locks, with no flushes", BLOCK / (rate * queued) / DAY)

print("\nboth scales")
show("bytes on chain per nullifier: a bit, a byte per cell", (36 / 256 + 1 / 8, 36 / 256 + 1 / 2))
show("cells per block on raw paths of 714 and 914 bytes", [RAW_SPACE / (2 * b) for b in (714, 914)])
show("a full path of 18 levels, bytes; such paths per block", (18 * 128 + 96, RAW_SPACE / (18 * 128 + 96)))
show("public part of a record, MB per year", YEAR / BLOCK * 64 / 1e6)
show("every height has eight anchors", str(all(sum(g % 8 == 0 for g in range(t - 64, t)) == 8 for t in range(100, 200))))
show("blocks left at release", sorted({64 - (b - (b - 10) // 8 * 8) for b in range(100, 200)}))
