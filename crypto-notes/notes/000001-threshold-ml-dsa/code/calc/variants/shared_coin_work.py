"""The engine's share of a signature, and the work and memory of its check, for section 7 of proofs/pingo-coin.md.

Run: python3 shared_coin_work.py   (a few seconds)

Bytes follow the model of pingo_costs.py on the rows of _pingo_rows.json. Products are counted along steps 1 and 2 of
section 4, with the zeros that fill the vectors left out, as code/glaze/shared/src/engine/check.rs leaves them out. A
product counts if a factor lies in F, and the few that do not grow with the pool are left out. Part 2 checks the count on
a run of these steps modulo a prime. Memory is that of the vectors X and Y, at 32 bytes in F and one byte in K.
"""
import json
import random
import re

from _pingo import *
from _shared_coin import sizes

HERE = Path(__file__).absolute().parent
F, LOAD = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}, {5: 2 / 3, 7: 3 / 5, 9: 3 / 5}  # loads on small families as in pingo_costs.py
TABLE = ((5, 3, 12), (7, 4, 14), (9, 7, 13), (13, 13, 14), (17, 17, 15))  # T, active and chain of Table 3
products = lambda a, n: 206 + n - 1 + adder(a) + 12
engine = lambda t, a, n, pool: pool * coin_bits(a, n) / 8 + 32 * engine_check(a, n, pool)[0] + 32 * (t - 1)

stored = [float(x) for x in re.findall(r"\| (\d+\.\d), \d+\.\d, \d+ \| \d", (HERE / "shared_coin_costs.out").read_text())]
found = [round(engine(*r, pool) / 1000, 1) for r, pool in [(r, POOL) for r in TABLE] + [(TABLE[0], 13), (TABLE[-1], 42)]]
print(f"1. kB that the engine sends for a pool, {found}, as in shared_coin_costs.out: {found == stored}; control, with no Verdict: {[round(x - 0.032 * (r[0] - 1), 1) for x, r in zip(found, TABLE)] == stored[:5]}")
assert found == stored
print("   row | at five rounds, on pools of 1,000: kB sent, attempts used, share of the engine | a first signature on three times the attempts: pool, kB sent, share")
later, first = [], {}
for name, (b, top, n, one, two) in json.loads((HERE / "_pingo_rows.json").read_text()).items():
    kind, t, parties, a = name.split()[0], *map(int, name.split()[1:])
    load = LOAD[parties] if kind == "planes" else None
    points = schedules(t, F[t], a, top, pad(a, parties, 1, STOCK, one, two)[1], n, load)
    sent, used = at_rounds(points, 5), other(points, 5, 6)
    pool, fixed = ceil(3 * used), lambda k: pool_bytes(t, F[t], a, n, load, k)[0]
    once = sent + (fixed(pool) + (pool - used) * coin_bits(a, n) / 8 - used * fixed(POOL) / POOL) / 1000
    later.append(used * engine(t, a, n, POOL) / POOL / sent / 10)
    first[name] = engine(t, a, n, pool) / once / 10
    print(f"   {name} | {sent:.1f}, {used:.1f}, {later[-1]:.1f}% | {pool}, {once:.1f}, {first[name]:.1f}%")
print(f"   later signatures {min(later):.1f} to {max(later):.1f}%; first signatures {min(first.values()):.1f} to {max(first.values()):.1f}%")


def counted(n, places):
    """Products F by F and F by K for n products at this many places."""
    wide, small, plan, length = 0, n + places, sizes(n + 1), n + 1
    for level, b in enumerate(plan):
        size = 8**(len(plan) - level - 1)
        kept = min(size, length)
        inner, spare = length - kept + (b - 1) * kept, (b - 1) * length
        wide += length if level == 0 else inner + 2 * length
        small += spare + inner + length if level == 0 else 2 * spare
        length = kept
    return wide, small


def run(n, places, false):
    """The steps on integers modulo a prime, with a count for each product. Gives the counts and the last error."""
    p, rng, count = 2**61 - 1, random.Random(n), {"FF": 0, "FK": 0, "KK": 0}

    def dot(kind, x, y):
        count[kind] += min(len(x), len(y))
        return sum(u * v for u, v in zip(x, y)) % p

    def basis(b, at):
        out = [1] * b
        for i in range(b):
            for m in set(range(b)) - {i}:
                out[i] = out[i] * (at - m) * pow(i - m, -1, p) % p
        return out

    mix = lambda kind, blocks, w: [dot(kind, [u[k] for u in blocks if k < len(u)], w) for k in range(len(blocks[0]))]
    owner, weight = sorted(rng.randrange(places) for _ in range(n)), [rng.randrange(p) for _ in range(places)]
    x, y, value = [rng.randrange(256) for _ in range(n)], [rng.randrange(256) for _ in range(n)], [0] * places
    for o, u, v in zip(owner, x, y):
        value[o] += u * v
    value[0] += false
    X, Y, Z, plan = [dot("FK", [weight[o]], [u]) for o, u in zip(owner, x)] + [rng.randrange(p)], y + [0], dot("FK", weight, value), sizes(n + 1)
    for level, b in enumerate(plan):
        size, (inner, scale) = 8**(len(plan) - level - 1), (("FF", "FK") if level else ("FK", "KK"))
        xs, ys = ([v[m * size:(m + 1) * size] for m in range(b)] for v in (X, Y))
        shown = [dot(inner, xs[m], ys[m]) for m in range(1, b)]
        shown += [dot(inner, mix("FK", xs, basis(b, m)), mix(scale, ys, basis(b, m))) for m in range(b, 2 * b - 1)]
        coin = rng.randrange(p)
        Z = sum(u * v for u, v in zip(basis(2 * b - 1, coin), [Z - sum(shown[:b - 1])] + shown)) % p
        X, Y = mix("FF", xs, basis(b, coin)), mix(inner, ys, basis(b, coin))
    return (count["FF"], count["FK"]), (X[0] * Y[0] - Z) % p


print("2. Attempts at 252 and 266 products | the run meets the count | a true claim ends with no error; control, a false one")
for pool, (t, a, n) in ((2, TABLE[0]), (16, TABLE[0]), (17, TABLE[0]), (16, TABLE[1])):
    true, false = (run(pool * products(a, n), pool * coin_bits(a, n), x) for x in (0, 1))
    print(f"   {pool} at {products(a, n)}, blocks {sizes(pool * products(a, n) + 1)} | {true[0] == counted(pool * products(a, n), pool * coin_bits(a, n))} | {true[1] == 0}; {false[1] == 0}")
    assert true[0] == counted(pool * products(a, n), pool * coin_bits(a, n)) and true[1] == 0 != false[1]

print("3. T, active, chain | products of an attempt; blocks | for each of them, products F by F, F by K, both | kB for an attempt: weights; X and Y after the batch, after level 1, both at once")
for t, a, n in TABLE:
    count = POOL * products(a, n)
    wide, small = (x / count for x in counted(count, POOL * coin_bits(a, n)))
    batch, folded = 33 * (count + 1) / POOL / 1000, 64 * 8**(len(sizes(count + 1)) - 1) / POOL / 1000
    print(f"   {t}, {a}, {n} | {products(a, n)}; {sizes(count + 1)} | {wide:.1f}, {small:.1f}, {wide + small:.1f} | {0.032 * coin_bits(a, n):.1f}; {batch:.1f}, {folded:.1f}, {batch + folded:.1f}")
rows = {(a, r[2]) for name, r in json.loads((HERE / "_pingo_rows.json").read_text()).items() for a in [int(name.split()[3])]}
both = lambda a, n, pool: sum(counted(pool * products(a, n), pool * coin_bits(a, n))) / pool / products(a, n)
held = lambda a, n, pool: (33 * (pool * products(a, n) + 1) + 64 * 8**(len(sizes(pool * products(a, n) + 1)) - 1)) / pool / 1000
span = lambda f, pools: "%.1f to %.1f" % (lambda x: (min(x), max(x)))([f(a, n, pool) for a, n in rows for pool in pools])
print(f"   all 16 rows: products {span(both, [POOL])}, kB at once {span(held, [POOL])}; on pools of 250 to 4,000: {span(both, range(250, 4001))}, {span(held, range(250, 4001))}")
print(f"   the step comes where a pool passes 8^6 products: at 252 an attempt, {both(3, 12, 1040):.1f} on a pool of 1,040 and {both(3, 12, 1041):.1f} on 1,041")
