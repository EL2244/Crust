"""Families, bytes and counts of Pingo checked by all N = 3f + 1 parties.

Run: python3 all_check_costs.py              (about two minutes)
     python3 all_check_costs.py --controls   adds a tenth to each commitment; each check of section 1 must then fail
"""
from heapq import heappop, heappush

from _audit import hints_fail, steered
from _few import _fit
from _pingo import *

MORE, failed = (1.1 if "--controls" in sys.argv else 1.0), []
FAMILY = {7: (7, 11, 13, 14, 112), 10: tuple(1023 ^ u for u in COVERS[10, 6, 3]), 13: tuple(8191 ^ u for u in COVERS[13, 8, 4])}
ROWS = {7: (0.0696, 1.14, 12, 115000, 20250), 10: (0.0845, 1.60, 14, 117500, 20750)}  # the base's rows for 3 of 7 and 4 of 10


def check(name, ok, *shown):
    print("ok  " if ok else "FAIL", name, *shown)
    failed.extend([] if ok else [name])


def engine(a, n, pool, parties):
    """(places per attempt, bytes of check, echo and points sent, received, rounds)."""
    carries = total = 0
    for _ in range(12):
        carries = (a + carries) // 2
        total += carries
    count = pool * (206 + n - 1 + total + 12) + 1
    levels = next(l for l in range(1, 12) if 8**l >= count)
    fold = 32 * (2 * ceil(count / 8**(levels - 1)) - 2 + 14 * (levels - 1) + 1)
    return 122 + n - 1 + total + 13, fold + 32 + 64 * (parties - 1), fold + 96 * (parties - 1), 28 + levels


def points(N, row, load, sets, base=None):
    """Schedules (rounds, sent, (K, blocks, calls), received, blocks used) for a party that is active with this load."""
    f, (b, top, n, first, second), out = (N - 1) // 3, row, []
    a, p, passes = f + 1, exp(-top) * -expm1(-WINDOW), HINTS(second) * z_rate(PS, first) - _fit.MARGIN
    for K in range(1, int(5 / p) + 5):
        if base:
            up, down, _ = prices(base, f, a, n, K)
            up[0] += a / base * 1.92 * (MORE - 1)
        else:
            places, fix_up, fix_down, _ = engine(a, n, POOL, N)
            kappa, gates = 128 * bits(14, N, f, 43) / 8 + 64 + 32, 32 * (a - load)
            proof = sum(proof_bytes(N, f, a)) + 32 + 64 * ceil(log2(K)) + 32 + 32 * f
            up = [load * (1920 * MORE + 2) + places / 2 + (fix_up + sets * load * kappa) / POOL,
                  load * (proof + 3680 + 32 * f + 32) + gates + 1, load * (64 + 64 + 48 + 32 * f) + gates]
            down = [load * 1920 + places / 8 + (fix_down + 32 * N + 32 + sets * (a - load) * kappa) / POOL, (a - load) * proof + 2 * a + 50 + (1 - load) * (64 * (a + 3) + 32), a * (128 + load * 48) + 166]
            up, down = [x / 1000 for x in up], [x / 1000 for x in down]
        for blocks, want in ((1, 1), (2, 1), (2, 2), (3, 2), (3, 3)):
            run = lambda per, call, fixed: session(blocks, 1 - (1 - p)**K, passes, K * per + fixed, call, 0, 2, 2, want)
            out.append((*run(*up), (K, blocks, want), run(*down)[1], run(0, 0, 1)[1], K * up[0] + up[1] + up[2], up[1]))
    return out


print("1. With the base's messages the model returns its printed rows")
for N, T, printed in ((7, 5, 10.0), (10, 7, 13.7)):
    found = at_rounds(points(N, ROWS[N], 0, 0, base=T), 5)
    check(f"{T} of {N}, f + 1 active", abs(found / printed - 1) <= 0.02, round(found, 2), "printed", printed)
if MORE > 1:
    print(len(failed), "of 2 checks fail")
    sys.exit(len(failed) != 2)

print("\n2. Families: each set of f parties misses one set")
for N, sets in FAMILY.items():
    f = (N - 1) // 3
    ok = all(x.bit_count() == f + 1 for x in sets) and all(any(not x & sum(1 << i for i in c) for x in sets) for c in combinations(range(N), f))
    clean = min(sum(not x & sum(1 << i for i in c) for x in sets) for c in combinations(range(N), f))
    check(f"N = {N}: {len(sets)} sets", ok, "largest load", max(sum(x >> i & 1 for x in sets) for i in range(N)), "fewest clean sets", clean)

LINES = [sum(1 << int(i) for i in x) for x in "013 026 045 124 156 235 346".split()]
off = [x for x in (sum(1 << i for i in c) for c in combinations(range(7), 3)) if x not in LINES]
least = next(k for k in range(3, 9) if any(all(any(not x & (1 << i | 1 << j) for x in s) for i, j in combinations(range(7), 2)) for s in combinations(off, k)))
check("N = 7: worker sets off the lines of the Fano plane form a family", least <= 6, "least size", least)

r = fit(13, 13, 4, 5, 1.01 * rest(5, 5, 13, 4, range(1, 9)), GAUSS, 117500, 21500)
ROWS[13] = r["b"], r["top"], r["n"], r["first"], r["second"]
print("Q_a (Z - 1):", round(r["z"], 3))
print("\n3. A row for 5 of 13: B, level, chain, deviations:", ROWS[13])

print("\n4. N | attempts | calm at five rounds, mean over N: sent, received, with the coordinator's share | busiest in calm | a member of the one clean set: sent, received"
      " | any f + 1 of 2f + 1 in turn | every set on every message | pool of 1,000: sent, rounds | opened pool | MB of streams a call")
one = sum(k * (4 + 2 * (m + 43) / 8) for m, k in ENTRIES.values()) + 20 * 32  # pieces of 32 coins
for N, sets in FAMILY.items():
    f, F, row = (N - 1) // 3, len(sets), ROWS[N]
    a, most = f + 1, max(sum(x >> i & 1 for x in sets) for i in range(N)) / len(sets)
    mean, busy, full, live = (points(N, row, load, s) for load, s in ((a / N, F), (most, F), (1, 1), (a / (2 * f + 1), 2 * f + 1)))
    up, down = at_rounds(mean, 5), other(mean, 5, 3)
    places, fix, _, rounds = engine(a, row[2], POOL, N)
    passes = HINTS(row[4]) * z_rate(PS, row[3]) - _fit.MARGIN
    print(f"{N} | {exp(row[1]) / -expm1(-WINDOW) / passes:.1f} | {up:.1f}, {down:.1f}, {(N - 1) * (up + down) / N:.0f} | {at_rounds(busy, 5):.1f} | {at_rounds(full, 5):.1f}, {other(full, 5, 3):.1f}"
          f" | {at_rounds(live, 5):.1f} | {F * up:.0f} | {(POOL * places / 2 + fix) / 1000:.0f}, {rounds + 2} | {32 * comb(N - 1, f) / 1000:.1f}"
          f" | {((a - a / N) * comb(N - 2, f) + a / N * comb(N - 1, f)) * one / 1e6:.2g}")

print("\n5. The walk, single blocks: N, K | x | rounds, kB sent per signature and per block, mean over N | w0 at 2^-40 | at most: kB per signature if no timer fires, and always | once, with f dead pools, F - 1 pools of unused coins and a block in stock for each set, MB")
WALK = {}
for N, sets in FAMILY.items():
    f, F, row = (N - 1) // 3, len(sets), ROWS[N]
    single = [s for s in points(N, row, (f + 1) / N, F) if s[2][1] == 1]
    s = min(single, key=lambda s: abs(s[0] - 5))
    x = 1 - 1 / s[4]
    w0 = ceil(40 / log2((1 - x) / x))
    dear = s[5]  # a block with a call
    places, fix, _, _ = engine(f + 1, row[2], POOL, N)
    once = (F - 1) * (w0 + 1) * dear + (f + F - 1) * (POOL * places / 2 + fix) / 1000 + (F - 1) * (f + 1) / N * (F * (128 * bits(14, N, f, 43) / 8 + 96) + 64 * POOL / s[2][0]) / 1000 + f * 0.032 * comb(N - 1, f) + F * s[2][0] * 1.92 * (f + 1) / N
    print(f"{N}, {s[2][0]} | {x:.3f} | {s[0]:.2f}, {s[1]:.1f}, {s[1] / s[4]:.1f} | {w0} | {2 * dear:.0f}, {2 * F * dear:.0f} | {once / 1000:.2f}")
    WALK[N] = x, w0, s[5] - s[6], s[6]
    rng, hits, runs = np.random.default_rng(N), 0, 400000
    w = np.zeros(2000, int)
    for _ in range(runs // 2000):
        w = np.maximum(w + np.where(rng.random(2000) < x, 1, -1), 0)
        hits += int((w >= 6).sum())
        w[w >= 6] = 0
    check(f"N = {N}: an honest walk reaches 6 at a rate under (x / (1 - x))^6", hits / runs <= (x / (1 - x))**6, round(hits / runs, 5), round((x / (1 - x))**6, 5))


def play(F, x, w0, rule, n, seed):
    """One message at a time on timely links. Set 0 is clean. The others run truly, and hold a response until the timer has
    sent the message on. turn: free sets in turn. free: the free set with the fewest timers. wait: the rule that waits."""
    rng, events, asks, done = np.random.default_rng(seed), [], [0], set()
    fired, walk, busy, late, now, at, count = [0] * F, [0] * F, [None] * F, [False] * F, 0.0, 1, dict(blocks=0, calls=0, signed=0, timers=0)
    while len(done) < n:
        while asks:
            if asks[0] in done:
                asks.pop(0)
                continue
            able = [a for a in ((at + k) % F for k in range(F)) if walk[a] < w0 and not late[a]]
            least = min((fired[a] for a in able), default=0)
            free = [a for a in able if busy[a] is None and (rule != "wait" or fired[a] == least)]
            if not free:
                break
            a, m = free[0] if rule == "turn" else min(free, key=lambda a: fired[a]), asks.pop(0)
            at, count["blocks"] = a + 1, count["blocks"] + 1
            step, called = (0.01 if a else 1.0), rng.random() > 1 - (1 - x) / 0.97
            alone = a and called and not any(b and b[1] == m for b in busy)
            busy[a], count["calls"] = (count["blocks"], m), count["calls"] + called
            heappush(events, (now + 4.4, 0, a, busy[a], None))
            heappush(events, (now + (4.401 if alone else (2 + 2 * called) * step), 1, a, busy[a], called and rng.random() < 0.97))
        now, end, a, block, good = heappop(events)
        if busy[a] != block:
            continue
        if not end:
            fired[a], late[a], count["timers"] = fired[a] + 1, True, count["timers"] + 1
            asks.append(block[1])
            continue
        busy[a], late[a], walk[a] = None, False, max(walk[a] + (-1 if good else 1), 0)
        count["signed"] += good
        if good and block[1] not in done:
            done.add(block[1])
            asks.append(len(done))
        elif not good:
            asks.append(block[1])
    return count


print("\n6. Slow cheaters on timely links: N | blocks, signatures, timers and kB per message under the rules turn; free; wait")
for N, sets in FAMILY.items():
    (x, w0, block, call), F = WALK[N], len(sets)
    runs = {rule: play(F, x, w0, rule, 5000, N) for rule in ("turn", "free", "wait")}
    print(N, "|", "; ".join(f"{r['blocks'] / 5000:.1f}, {r['signed'] / 5000:.2f}, {r['timers'] / 5000:.2f}, {(block * r['blocks'] + call * r['calls']) / 5000:.0f}" for r in runs.values()))
    check(f"N = {N}: only the rule that waits keeps the signatures under n + F", runs["wait"]["signed"] < 5000 + F < min(runs["turn"]["signed"], runs["free"]["signed"]))

print("\n7. Set-up: N | test of the image, kB sent and received | the coordinator's kB per signature")
for N, sets in FAMILY.items():
    f, mean = (N - 1) // 3, points(N, ROWS[N], ((N - 1) // 3 + 1) / N, len(sets))
    print(f"{N} | {186 * (N + 1 + f) / 1000:.1f}, {186 * (N + 1 + f) * (N - 1) / 1000:.0f} | {(N - 1) * other(mean, 5, 3):.0f}")

print("\n8. The walk on the calm mix: N | sizes | the smaller size: x, w0 | on one key in ten million, with a long t0: x, w0 for K alone; for the smaller size"
      " | kB that one more step of w0 adds to the sum once")
for N, sets in FAMILY.items():
    f, F, (_, top, _, first, second) = (N - 1) // 3, len(sets), ROWS[N]
    mean = points(N, ROWS[N], (f + 1) / N, F)
    single = {s[2][0]: s for s in mean if s[2][1] == 1}
    big, K = min(k for k, s in single.items() if s[0] <= 5), min(single, key=lambda k: abs(single[k][0] - 5))
    (r0, b0, *_), (r1, b1, *_) = single[big], single[big - 1]
    check(f"N = {N}: the calm row mixes these two sizes", abs(b0 + (b1 - b0) * (5 - r0) / (r1 - r0) - at_rounds(mean, 5)) < 1e-9)
    miss = [np.mean([hints_fail(u, 0, second) for seed in (100, 101) for u in steered(second, 96, seed, up)]) for up in (0, 5.2)]
    p, steps = exp(-top) * -expm1(-WINDOW), lambda x: f"{x:.3f}, {ceil(40 / log2((1 - x) / x))}"
    chosen = lambda k: 1 - 1 / single[k][4] + (1 - (1 - p)**k) * z_rate(PS, first) * (miss[1] - miss[0])
    print(f"{N} | {big - 1}, {big} | {steps(1 - 1 / single[big - 1][4])} | {steps(chosen(K))}; {steps(chosen(big - 1))} | {(F - 1) * single[K][5]:.0f}")
sys.exit(bool(failed))
