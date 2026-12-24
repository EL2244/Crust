# Range keys: bytes by the specification, rates of cheating on lots, and the small terms of the bound.
# Run: python3 code/calc/run.py short-keys/range_keys.py
import cmath
import random
from math import ceil, comb, erfc, exp, log1p, log2, pi, sqrt

Q, SIG, EK, LOT, SEED = 8380417, 3309, 1568, 1314, 17
B_BITS = {3: 9, 5: 10, 9: 11, 17: 11, 33: 12, 67: 12, 128: 13}
BUDGET = {3: 227400, 5: 227400, 9: 227400, 17: 115500, 33: 56400, 67: 27100, 128: 13600}
SIGMA_Y = {3: 12944.9, 5: 12944.9, 9: 12944.9, 17: 9233.1, 33: 6450.2, 67: 4473.9, 128: 3174.3}
XI_Y, XI_S, R = 48, 15, 8


def packed(n):
    return (23 * n + 7) // 8


def shape(n, want=1024):
    f = (n - 1) // 3
    row = min(t for t in B_BITS if t >= f + 1)
    nonces = min(want, BUDGET[row] // 64)
    kept = ceil(nonces * (f + 1) / n)
    return f, row, nonces, kept, 1 + XI_S + kept + XI_Y


def upload(n):
    """Bytes that one party sends: for a whole key generation, and for one attempt in calm, on the mean."""
    f, row, nonces, kept, lots = shape(n)
    body = 192 * B_BITS[row]
    join = 64 + (n - 1) * EK + SIG
    header = 128 + 64 * n + packed(R * (f + 1))
    deal = header + 2592 + 4627 + 64 * lots + 4416 * (1 + XI_S) + body * (kept + XI_Y)
    deal += (n - 1) * EK + (n - 1 - f) * packed(LOT * lots + R)
    rest = n + 32 * n + packed(n * (SEED * (XI_Y + XI_S) + 2)) + 32 * n + packed(SEED * (f + 1)) + SIG
    online = 32 * n + (f + 1) / n * (packed(SEED * (f + 1)) + packed(1280))
    return join + deal + rest, online, nonces


def passes(all_lots, bad, spare):
    """The chance that none of the bad lots is among the spares."""
    return comb(all_lots - bad, spare) / comb(all_lots, spare)


print("N f nonces | key generation MB | offline kB, online kB, total kB for one attempt | card kB")
for n in (4, 10, 25, 37, 100):
    whole, online, nonces = upload(n)
    f = (n - 1) // 3
    card = 1952 + 17 + (f + 1) * (1 + SIG)
    print(n, f, nonces, "|", f"{whole / 1e6:.1f} | {whole / nonces / 1e3:.1f} {online / 1e3:.1f}",
          f"{(whole / nonces + online) / 1e3:.1f} | {card / 1e3:.1f}")

print("N | most spoiled attempts in one session, mean (share) | mean over all sessions until all f are caught,"
      " at most | first key spoiled | spoiled keys until all are caught, at most | nonces left if f dealers drop")
for n in (4, 10, 25, 37, 100):
    f, row, nonces, kept, lots = shape(n)
    m = kept + XI_Y
    once = max(k * passes(m, k, XI_Y) for k in range(1, kept + 1))
    ever = max(k * passes(m, k, XI_Y) / (1 - passes(m, k, XI_Y)) for k in range(1, kept + 1))
    # Each cheater spoils one key lot, passes with chance 1/16, and is then drawn among the f + 1 dealers of the key.
    dead = sum(comb(f, s) * (1 / 16) ** s * (15 / 16) ** (f - s) * (1 - comb(n - f, f + 1) / comb(n - f + s, f + 1))
               for s in range(f + 1))
    left = min(nonces, (n - f) * kept // (f + 1))
    print(n, "|", f"{f * once:.0f} ({100 * f * once / left:.1f}%) | {f * ever:.0f} | {dead:.2f} | {f / XI_S:.2f} | {left}")

print("log2 of the chance that one call of the weights passes holdings of too high degree:", f"{R * log2(2 / Q):.1f}")
print("log2 of the chance that a false spare passes both sums:", f"{2 * log2(2 / Q):.1f}")
print("log2 of the number of seeds:", f"{SEED * log2(Q):.1f}")

# The ledger beside false openings. An index with a false opening is never charged, and holds 2,402 for good.
rng = random.Random(1)
ROOTS = [[cmath.exp(1j * pi * k * (2 * j + 1) / 256) for j in range(128)] for k in range(256)]


def spectrum():
    total = [0j] * 128
    for k in rng.sample(range(256), 49):
        sign = rng.choice((1, -1))
        total = [t + sign * r for t, r in zip(total, ROOTS[k])]
    return [abs(t) ** 2 for t in total]


POOL = [spectrum() for _ in range(600)]


def signed(n, cheaters, false, worst=2402, runs=20):
    """The mean number of signatures of a key when each cheater deals this many false openings."""
    f, row, nonces, kept, lots = shape(n)
    count = 0
    for _ in range(runs):
        bad = []
        for i in range(n):
            marks = set(rng.sample(range(kept + XI_Y), false)) if i < cheaters else set()
            spare = set(rng.sample(range(kept + XI_Y), XI_Y))
            if not marks & spare:
                left = [a for a in range(kept + XI_Y) if a not in spare]
                bad.append({e for e, a in enumerate(left) if a in marks})
        rng.shuffle(bad)
        p, sums, open_count = len(bad), [0.0] * 128, 0
        for v in range(min(nonces, p * kept // (f + 1))):
            if any(x // p in bad[x % p] for x in range(v * (f + 1), (v + 1) * (f + 1))):
                open_count += 1
            else:
                sums = [a + b for a, b in zip(sums, rng.choice(POOL))]
                count += max(sums) + worst * open_count <= BUDGET[row]
    return count / runs


print("indexes that the whole budget covers at 2,402 each, for D up to 9, 17, 33, 43:",
      *(BUDGET[t] // 2402 for t in (9, 17, 33, 67)))
print("N | signatures of a key with no cheater | least mean when f cheaters deal 1, 2, 4 or 8 false openings each"
      " | the same if an open index cost 640")
for n in (25, 37, 100):
    f = (n - 1) // 3
    print(n, "|", f"{signed(n, 0, 0):.0f} |", *(f"{min(signed(n, f, k, w) for k in (1, 2, 4, 8)):.0f} |" for w in (2402, 640)))


# Chosen seeds. Each cheater keeps, of 2^g true lots, the one with the largest first coefficient.
def best_of(g):
    """Mean and variance of the largest of 2^g standard Gaussians."""
    xs = [i / 200 for i in range(0, 1800)]
    mass = [2**g * exp(-x * x / 2) / sqrt(2 * pi) * exp((2**g - 1) * log1p(-erfc(x / sqrt(2)) / 2)) / 200 for x in xs]
    mean = sum(x * m for x, m in zip(xs, mass))
    return mean, sum((x - mean) ** 2 * m for x, m in zip(xs, mass))


def lost(n, g, shuffled):
    f, row, nonces, kept, lots = shape(n)
    mean, var = best_of(g)
    s, d = SIGMA_Y[row], f + 1

    def miss(j):
        spread = sqrt((d - j) * s * s + j * var * s * s + 49 * d * 90.5**2)
        return erfc((524092 - j * mean * s) / spread / sqrt(2)) / 2

    if shuffled:
        return sum(comb(f, j) * comb(n - f, d - j) / comb(n, d) * miss(j) for j in range(f + 1))
    return sum(miss(sum((x % n) < f for x in range(a, a + d))) for a in range(n)) / n


print("N | share of attempts lost to chosen seeds at 2^16 and 2^24 seeds tried per lot, dealers shuffled | dealers in a row")
for n in (25, 37, 49, 97, 100, 127):
    print(n, "|", *(f"{lost(n, g, True):.4f}" for g in (16, 24)), "|", *(f"{lost(n, g, False):.3f}" for g in (16, 24)))

# Control: with no spares every cheat passes.
assert passes(100, 5, 0) == 1 and passes(100, 5, 48) < 0.04
