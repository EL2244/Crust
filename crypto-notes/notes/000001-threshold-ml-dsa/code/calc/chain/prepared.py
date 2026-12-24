"""Bounds for a session of Varve on a chain: bytes and round trips of streams in one round, windows, and the chances of a miss.
Run: python3 calc/chain/prepared.py. The bounds on heads and parts are those of commonware/prepared/src/board.rs."""
from decimal import ROUND_CEILING, Context
from math import ceil

CAPSULE, DIGEST, LARGE, BLIND, WIDTH, TAIL, COIN = 1568, 48, 4700, 64, 21, 205, 246
SQUARES, DIGITS, VECTOR, VERIFYING = 8224, 44, 1024, 2592
SHARD, WINDOW = 420, 960 * 1024
# A fragment of the largest committee: top, length and padding, prefix, index, seven siblings, their count and the leaves.
assert DIGEST + 4 + 5 + 2 + 7 * DIGEST + 5 + 4 <= SHARD


def packed(values):
    return values + ceil(values / 2)


def trips(size):
    return ceil(size / WINDOW) + 2


def sizes(n, rows, keys):
    """The bounds on heads and parts by step, and the largest table."""
    f = (n - 1) // 3
    pads = WIDTH * rows + TAIL * keys
    pairs = pads + WIDTH * rows
    spread = lambda values: packed(ceil(values / (f + 1)))
    drawn = ceil(keys * (SQUARES + DIGITS) / (n - 2 * f))
    part = {2: CAPSULE + packed(pairs + COIN + BLIND), 8: spread(WIDTH * n * rows + f * pads),
            18: CAPSULE + 2 * packed(drawn + BLIND), 20: spread(keys * SQUARES), 25: spread(keys * (VECTOR + TAIL))}
    body = {4: f * (DIGEST + part[2]), 5: f * (CAPSULE + packed(pairs)), 8: packed(WIDTH * rows * f), 9: part[8],
            21: DIGEST + part[20], 24: packed(keys * DIGITS), 26: part[25]}
    head = lambda s: 8 + DIGEST * n + body.get(s, CAPSULE + packed(3 * n * BLIND)) + LARGE
    table = packed(WIDTH * (n - f) * rows + pairs * f * (2 * f + 1)) + rows + CAPSULE * f * (2 * f + 1)
    table += 4 + n * (1 + CAPSULE + 2 * VERIFYING)  # the join list is stored and coded with the table
    return f, head, part, table


def rounds(n, rows, keys, show=print):
    """The round trips of the largest stage, and the most bytes that a node receives or sends in a round."""
    f, head, part, table = sizes(n, rows, keys)
    kinds = [("dealing", [2], True), ("answers and files", [4, 5, 6, 7], False), ("entries", [6, 7, 8, 9], False)]
    if keys:
        kinds.append(("keys", range(17, 27), True))
    most, load = trips(table / (f + 1) + SHARD), 3 * table + n * SHARD
    show(f"N={n} rows={rows} K={keys} largest table: {table / 1e6:.1f} MB, round trips={most}")
    for name, steps, bound in kinds:
        h, p = max(head(s) for s in steps), max(part.get(s, 0) for s in steps)
        after = max(head(s) + part.get(s, 0) for s in (range(17, 27) if name == "keys" else range(2, 10)))
        b = f * (p + 4) if bound else 0
        link = 4 * h + 4 * p + b + 2 * n * SHARD
        received = (n + f) * (h + p + b) + 3 * n * (h + p) + 2 * n * n * SHARD
        sent = n * (2 * h + 2 * p + b) + 2 * n * f * SHARD
        stage = max(0 if name == "dealing" else 4 * h + n * SHARD + after, h + p + max(b, after) + 2 * f * SHARD)
        hashed = 3 * n * (h + (f * p if bound else 0))
        most, load = max(most, trips(stage)), max(load, received, sent)
        show(f"  {name}: H={h} P={p} link={link / 1e6:.1f} received={received / 1e6:.0f} sent={sent / 1e6:.0f} hashed={hashed / 1e6:.0f} MB;"
              f" one stage: link={stage / 1e6:.2f} MB, round trips={trips(stage)}")
    return most, load


def in_turn(n, a, b, m):
    f = (n - 1) // 3
    t = n - f
    return max(2 * (b + f * ((b + 1) // t + 1)) + 2, 2 * (a + m + f * ceil((a + m + 1) / t)))


def few(n, f, most):
    """The chance that m uniform draws from n parties take at most f values, for m up to most."""
    seen, out = [1.0] + [0.0] * f, [1.0]
    for _ in range(most):
        seen = [seen[d] * d / n + (seen[d - 1] * (n - d + 1) / n if d else 0) for d in range(f + 1)]
        out.append(sum(seen))
    return out


def chances(n, f, most, late):
    """gamma, gamma* and the further starts of Proposition 4, for voters fixed ahead or for leaders corrupted late."""
    if not late:
        run = [(f / n) ** m for m in range(most)]
        return run, run, 0
    run = few(n, f, most + f)
    return run[:most], [sum(run[j + t] / (1 - f / n) ** t for t in range(f + 1)) for j in range(most)], f


# a: heights while an entry travels; b: the round trips above and one height for the step and for encoding; m = 1
b = {(n, k): rounds(n, 1024, k)[0] + 1 for n in (25, 100) for k in (0, 64, 256, 1024)}
for (n, k), heights in b.items():
    print(f"N={n} K={k} b={heights}: leaders in turn need w >= {in_turn(n, 2, heights, 1)}")

# Drawn leaders, by the margin w/2 - b, for each w up to 1,000 and b >= 3, over all stages of an epoch with keys, rounded up.
for n, margins in [(25, (15, 25, 35)), (100, (40, 70, 90))]:
    f = (n - 1) // 3
    stages = 22 + 24 * (f + 1)
    for margin in margins:
        x, cells = margin + 1, []
        for run, star, more in (chances(n, f, 1500, False), chances(n, f, 1500, True)):
            miss = (stages + more) * (x + 1) * sum((d + 1) * star[x + d] for d in range(1000)) + (stages * 1000 + 1 + more) * run[margin]
            cells.append(f"{Context(2, ROUND_CEILING).create_decimal(min(miss, 1)):.1e}")
        print(f"N={n} w/2-b={margin}: an epoch misses, static {cells[0]}, adaptive {cells[1]}")


def misses(run, stages, w, b):
    """The bound of Proposition 4 for an epoch, with a = 2."""
    x, margin = w // 2 - 2, w // 2 - b
    if margin < 1:
        return 1.0
    run, star, more = run
    return (stages + more) * (x + 1) * sum((d + 1) * star[x + d] for d in range(300)) + (stages * w + 1 + more) * run[margin]


def plan(n, keys, pace, rate, run=None, stages=None):
    """The least w with Q = Sw + 1, L = Q + 2 and V > 3L/2. The pace is in round trips of 100 ms, the rate in bytes a round trip.
    With run, the chances of runs of corrupt leaders, an epoch of drawn leaders must also miss with 10^-6 at most, and V > 1.6 L."""
    stages = stages or 22 + (24 * ((n - 1) // 3 + 1) if keys else 0)
    w = 2
    while True:
        length = stages * w + 3
        rows = (8 * length // 5 if run else 3 * length // 2) + 1
        if rows > 1 << 20:
            return None
        most, load = rounds(n, rows, keys, show=lambda _: None)
        b = ceil((most + load / rate + 1) / pace) + (pace > 1)
        need = in_turn(n, 2, b, 1)
        if run and need <= w and misses(run, stages, w, b) > 1e-6:
            need = w + 2
        if need <= w:
            return w, length, rows
        w = need


for name, rate in [("no limit", float("inf")), ("1 Gbit/s", 12.5e6)]:
    for n in (7, 25, 37, 100):
        for keys in (0, 64):
            least = next((pace for pace in range(1, 2000) if plan(n, keys, pace, rate)), None)
            line = f"rows for all views, {name}, N={n} K={keys}: least pace {least}"
            if least:
                pace = least if least == 1 and plan(n, keys, 1, rate)[0] < 200 else 2 * least
                line += f"; at pace {pace}: w, L, V = {plan(n, keys, pace, rate)}"
                if rate < float("inf"):
                    f = (n - 1) // 3
                    runs = chances(n, f, 3000, False), chances(n, f, 3000, True)
                    drawn = next(p for p in range(1, 2000) if plan(n, keys, p, rate, runs[1]))
                    line += f"; drawn leaders, least pace {drawn}, static and adaptive: " + ", ".join(str(plan(n, keys, pace, rate, run)) for run in runs)
            print(line)

# The sizes at which a plan needs a pace, among 4 to 128 members. Drawn leaders take the adaptive chances, which are zero
# as floats for runs of over 3,000 leaders.
pad = lambda run, star, more: (run + [0.0] * (1 << 15), star + [0.0] * (1 << 15), more)
long_runs = {n: pad(*chances(n, (n - 1) // 3, 3000, True)) for n in range(4, 129)}
for name, rate in [("no limit", float("inf")), ("1 Gbit/s", 12.5e6)]:
    for keys in (0, 1, 64, 1024):
        for leaders in ("in turn", "drawn"):
            plans = {n: plan(n, keys, 1, rate, long_runs[n] if leaders == "drawn" else None) for n in range(4, 129)}
            none = [n for n in plans if not plans[n]]
            above = [n for n in range(none[0], 129) if n not in none]
            large = [n for n in plans if plans[n] and sizes(n, plans[n][2], keys)[3] >= 2 << 30]
            print(f"pace 1, {name}, K={keys}, leaders {leaders}: least N with no plan {none[0]}; larger N with a plan {above}"
                  + f"; tables of 2 GiB or more at {large}" * bool(large))
    for leaders in ("in turn", "drawn"):  # the fewer windows of proofs/varve-keys-phase.md, section 5.3
        none = [n for n in range(4, 129) if not plan(n, 64, 1, rate, long_runs[n] if leaders == "drawn" else None, 46 + 18 * ((n - 1) // 3))]
        above = [n for n in range(none[0], 129) if n not in none]
        print(f"pace 1, {name}, K=64 on 46 + 18f windows, leaders {leaders}: least N with no plan {none[0]}; larger N with a plan {above}")
