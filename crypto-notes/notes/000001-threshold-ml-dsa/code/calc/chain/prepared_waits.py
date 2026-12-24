"""Constants for the margin of views, and for older bytes, late draws and repeats in the plans of a session on a chain.
Run: python3 calc/chain/prepared_waits.py. Sizes, rounds and plans are counted as in prepared.py, whose figures the first count repeats."""
from math import ceil

CAPSULE, DIGEST, LARGE, BLIND, WIDTH, TAIL, COIN, SHARD = 1568, 48, 4700, 64, 21, 205, 246, 420
SQUARES, DIGITS, VECTOR, VERIFYING = 8224, 44, 1024, 2592
MIB, WINDOW, RATE = 1 << 20, 960 * 1024, 12.5e6  # RATE: bytes in a round trip of 100 ms at 1 Gbit/s
SAVED, REFILL = 4 * MIB, MIB / 16  # the allowance for repeats, and what it earns in a tick


def packed(values):
    return values + ceil(values / 2)


def few(n, f, most):
    """The chance that m uniform draws from n parties take at most f values, for m up to most."""
    seen, out = [1.0] + [0.0] * f, [1.0]
    for _ in range(most):
        seen = [seen[d] * d / n + (seen[d - 1] * (n - d + 1) / n if d else 0) for d in range(f + 1)]
        out.append(sum(seen))
    return out


def rounds(n, rows, twice, keys=0):
    """The round trips of the largest stage, the most bytes received and sent in a round, and the most sent with no keyed view
    if cheaters put off their draws of earlier rounds and of the running table.
    With twice, the bytes by which the bound of a dropped fragment can exceed its length count twice in a stage,
    and fragments of a part under a head that comes in fragments take a second count."""
    f = (n - 1) // 3
    pads = WIDTH * rows + TAIL * keys
    pairs = pads + WIDTH * rows
    spread = lambda values: packed(ceil(values / (f + 1)))
    part = {2: CAPSULE + packed(pairs + COIN + BLIND), 8: spread(WIDTH * n * rows + f * pads),
            18: CAPSULE + 2 * packed(ceil(keys * (SQUARES + DIGITS) / (n - 2 * f)) + BLIND), 20: spread(keys * SQUARES),
            25: spread(keys * (VECTOR + TAIL))}
    body = {4: f * (DIGEST + part[2]), 5: f * (CAPSULE + packed(pairs)), 8: packed(WIDTH * rows * f), 9: part[8],
            21: DIGEST + part[20], 24: packed(keys * DIGITS), 26: part[25]}
    head = lambda s: 8 + DIGEST * n + body.get(s, CAPSULE + packed(3 * n * BLIND)) + LARGE
    table = packed(WIDTH * (n - f) * rows + pairs * f * (2 * f + 1)) + rows + CAPSULE * f * (2 * f + 1)
    table += 4 + n * (1 + CAPSULE + 2 * VERIFYING)  # the join list is stored and coded with the table
    trips = lambda size: ceil(size / WINDOW) + 2
    most, down = trips(table / (f + 1) + (1 + twice) * SHARD), 3 * table + n * SHARD
    sent, late, heads = [], [], []
    kinds = [([2], True), ([4, 5, 6, 7], False), ([6, 7, 8, 9], False)] + ([(range(17, 27), True)] if keys else [])
    for steps, bound in kinds:
        h, p = max(head(s) for s in steps), max(part.get(s, 0) for s in steps)
        after = max(head(s) + part.get(s, 0) for s in (range(17, 27) if 17 in steps else range(2, 10)))
        b = f * (p + 4) if bound else 0
        owed = p if twice and bound else 0
        stage = max(0 if 2 in steps else 4 * h + n * SHARD + after, h + p + max(b, after + owed) + 2 * f * SHARD)
        most = max(most, trips(stage + twice * n * SHARD))
        if owed:
            most = max(most, trips(h + 2 * p + after + 2 * n * SHARD) + trips(2 * p + after + n * SHARD) - 2)
        late.append(f * (h + p + b) + n * f * ((h + bound * p) / (f + 1) + (1 + bound) * SHARD))
        heads.append(n * f * (h / (f + 1) + SHARD))
        down = max(down, (n + f) * (h + p + b) + 3 * n * (h + p) + 2 * n * n * SHARD)
        sent.append(n * (2 * h + 2 * p + b) + 2 * n * f * SHARD)
    # Rounds 1 to 9 of a table: joins, dealing, statements, two of answers and files, four of entries. Short heads take the bound of a join.
    # Own pieces and parts are served for two more rounds, and fragments of heads for three.
    small = n * f * (head(1) / (f + 1) + SHARD)
    short, heads = f * head(1) + small, [small, heads[0], small] + [heads[1]] * 2 + [heads[2]] * 4
    up, late = [0, sent[0], 0] + [sent[1]] * 2 + [sent[2]] * 4, [short, late[0], short] + [late[1]] * 2 + [late[2]] * 4
    put_off = max(up[r] + sum(late[max(r - 2, 0):r]) + (heads[r - 3] if r > 2 else 0) for r in range(9)) + f * (table / (f + 1) + SHARD)
    return most, down, max(sent), put_off, table


def time(n, rows, charge, keys=0):
    """Round trips for streams and step. charge 0: the count of prepared.py. 1: older bytes between honest nodes, and what cheaters draw:
    their allowance, the pieces of earlier rounds and a fragment of the running table. 2: also one round trip for a block that was
    given to few. 3: also the allowance on each link."""
    most, down, up, late, _ = rounds(n, rows, charge > 0, keys)
    if charge == 0:
        return most + max(down, up) / RATE + 1
    f, out = (n - 1) // 3, 0
    for load, peers in ((down + (n - 1) * MIB, n - 1 if charge == 3 else 0), (late + (n - 1 - f) * MIB, n - 1 if charge == 3 else f)):
        out = max(out, (most + (load + peers * SAVED) / RATE + 1 + (charge > 1)) / (1 - peers * REFILL / RATE))
    return out


def chances(n, f, most, late):
    """gamma, gamma* and the further starts of Proposition 4, for voters fixed ahead or for leaders corrupted late."""
    pad = [0.0] * 15000
    if not late:
        run = [(f / n) ** m for m in range(most)] + pad
        return run, run, 0
    run = few(n, f, most + f)
    return run[:most] + pad, [sum(run[j + t] / (1 - f / n) ** t for t in range(f + 1)) for j in range(most)] + pad, f


def plan(n, pace, charge, run=None, keys=0):
    f, w = (n - 1) // 3, 2
    t, a, stages = n - f, 2 + (charge > 1), 22 + (24 * (f + 1) if keys else 0)
    while True:
        length = stages * w + 3
        rows = (8 * length // 5 if run else 3 * length // 2) + 1
        if rows > 1 << 20:
            return None
        b = ceil(time(n, rows, charge, keys) / pace) + (pace > 1)
        need = max(2 * (b + f * ((b + 1) // t + 1)) + 2, 2 * (a + 1 + f * ceil((a + 2) / t)))
        if run and need <= w:
            x, margin = w // 2 - a, w // 2 - b
            gamma, star, more = run
            miss = (stages + more) * (x + 1) * sum((d + 1) * star[x + d] for d in range(300)) + (stages * w + 1 + more) * gamma[margin] if margin >= 1 else 1
            need = w + 2 if miss > 1e-6 else need
        if need <= w:
            return (w, length) if rounds(n, rows, False, keys)[4] <= 2 << 30 else (w, length, "table above 2 GiB")
        w = need


print("margin j for one keyed view: leaders in turn; drawn leaders, least j for 2^-40 and 2^-64, fixed ahead and corrupted once named")
for n in (7, 25, 37, 100):
    f = (n - 1) // 3
    runs = [(f / n) ** m for m in range(400)], few(n, f, 400)
    least = [[next(j for j in range(390) if run[j + 2] <= 2.0 ** -bits) for bits in (40, 64)] for run in runs]
    print(f"N={n}: in turn {f - 1}; fixed {least[0]}; adaptive {least[1]}")

print("round trips of the largest stage at 1,024 rows, by the count of prepared.py and by the count above")
for n in (25, 100):
    print(f"N={n}: " + "; ".join(f"K={k} {rounds(n, 1024, False, k)[0]}, {rounds(n, 1024, True, k)[0]}" for k in (0, 64, 256, 1024)))

print("plans with no keyed view at 1 Gbit/s: (w, L) for leaders in turn, drawn and fixed, drawn and adaptive")
for n in (7, 25, 37, 100):
    f = (n - 1) // 3
    runs = [None, chances(n, f, 4000, False), chances(n, f, 4000, True)]
    for charge, name in enumerate(("first count", "older bytes and late draws", "blocks given to few", "repeats on each link")):
        least = next(p for p in range(1, 400) if len(plan(n, p, charge) or ()) == 2)
        pace = {7: 1, 25: 1, 37: 4, 100: 18}[n]
        print(f"N={n} {name}: least pace within the cap on a table, for leaders in turn, {least}; at pace {pace}: " + ", ".join(str(plan(n, pace, charge, run)) for run in runs))
# With keys, late draws are counted for the rounds of the table alone, so a full count can only lower these sizes.
print("least N with no plan within the cap on a table, at pace 1 and 1 Gbit/s: leaders in turn, drawn and fixed, drawn and adaptive")
kinds = (lambda n, f: None, lambda n, f: chances(n, f, 3000, False), lambda n, f: chances(n, f, 3000, True))
for charge, name in enumerate(("first count", "older bytes and late draws", "blocks given to few", "repeats on each link")):
    least = lambda run, keys: next(n for n in range(4, 129) if len(plan(n, 1, charge, run(n, (n - 1) // 3), keys) or ()) != 2)
    print(f"{name}: " + "; ".join(f"K={keys} " + ", ".join(str(least(run, keys)) for run in kinds) for keys in (0, 1, 64, 1024)))
assert [plan(25, 1, 0, run) for run in (None, chances(25, 8, 4000, False), chances(25, 8, 4000, True))] == [(78, 1719), (92, 2027), (140, 3083)]
