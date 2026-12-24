"""Numbers in proofs/pingo-quantum.md: the terms in queries, and the levels that need no quantum database.
The last column of part 3 takes the same rule under adaptive corruption, for falls_pingo_inputs.py, and part 4 reads the terms at the lengths of Glaze and of robust Pingo.

Run: python3 pingo_quantum_terms.py   (under a minute)
"""
import json
from math import ceil, comb, cosh, exp, expm1, floor, log2, pi, sinh, sqrt

from mpmath import mp, mpf

from _pingo import at_rounds, margin, other, schedules
from _shared_lack import *

mp.prec = 120
two = lambda e: mpf(2)**e
lg = lambda x: float(mp.log(x, 2))
rt = mp.sqrt
DELTA = two(-512)
PRIME = two(255) - 19
CAP = 104  # log2 of the cap on n: classical queries, honest calls and listed digests (section 5 counts them)
CHECKS = mpf("1.05")  # the factor for failed key checks under falls, on a ramp (adaptive_keys_pairs.py)
up = lambda x: ceil(10 * x - 1e-6) / 10  # a bound is rounded up to a tenth
down = lambda x: floor(10 * x + 1e-6) / 10  # the point from which it is void is rounded down


def weak(d):
    ln = d * log(2)
    return 1 + min(j * sinh(ln / (2 * j)) / sqrt(cosh(ln / (2 * j))) for j in range(1, 60))


def chain(q, d, n, eps, parts, outside, names, delta=DELTA):
    s = q + n
    a = 2 * (rt(eps) + rt(((parts + outside) * names + 2) * s * delta)) * rt(d * q) + n * rt((names + 1) * s * delta)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def seeded(q, d, n, parties, runs, delta=DELTA):
    """Two uses of Never shown, on lasting seeds and on the values run."""
    m = parties * runs
    return 2 * (2 * rt(d * q * m * delta) + rt((n + m) * m * delta))**2


def terms(q, d, parties=25, f=8, active=17, runs=1, n=two(CAP), qn=two(64), qa=two(72), qs=two(64), kem=0, adaptive=False, string=256, field=0, padded=DELTA, secret=None):
    s, u, t = q + n, d * q * two(-string), {}
    level1 = max(2 * runs * u, 0 if adaptive else d * q * two(-(secret or string)))  # seeds, or the one key of ML-KEM that an input names (Table 4); falls move this key to xK
    keys = (parties * runs) // (parties - f) if adaptive else runs
    places, ell = runs * parties * (parties - 1), 4 * f * qa + 2 * f
    t["col"] = 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA
    t["hide"] = 2 * rt(keys * u)  # a part of x1
    t["x1"], t["x2"] = 2 * rt(level1) + 2 * rt(d * q * n * DELTA) + t["hide"], 2 * rt(d * q * two(-field) / PRIME)
    t["pad"] = 2 * pi * rt(3 * s * padded) * (rt(d * q) + n)
    t["search"] = (rt(n * runs * DELTA) + 2 * rt(d * q * runs * DELTA))**2
    t["ext"] = 8 * s * rt(ell * DELTA)
    t["bind"] = (pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    t["rho"], t["id"], t["twist"] = rt(s * two(-256)), rt(2 * s * DELTA), rt(s * qn * DELTA)
    if adaptive:
        t["rho"] += rt(s * DELTA) + rt(f * s * two(-256))
    t["fold"], t["view"] = chain(q, d, n, 14 * two(-256 - field), 22, 25, 1), chain(q, d, n, two(-254 - field), 1, 4, 1)
    w = 9 * qs * active * two(-508)
    t["coin01"] = 2 * rt(s * w)
    t["seed"] = seeded(q, d, n, parties, runs)
    small = (2 * runs + 2 * keys + 3) * n * two(-256) + t["search"] + n * n * two(-509)
    inner = t["fold"] + t["view"] + t["coin01"] + t["bind"] + (t["rho"] + t["id"] + t["twist"])**2 + t["ext"]**2
    y = (rt(inner) + t["ext"] + t["rho"] + t["id"] + t["twist"])**2
    outer, beside = t["x1"] + t["x2"] + t["pad"], t["col"]
    big = places * kem
    if adaptive:
        y *= CHECKS
        mu = 1 / (two(256) - n)
        a = 2 * q * mu * (1 + big) / (1 - 8 * d * q * mu)
        t["xK"] = weak(lg(d)) * rt(big) + 4 * rt(d * a)
        outer += t["xK"]
        beside += (2 * rt(d * a) + rt(2 * n * mu * (1 + big + 4 * d * a)))**2
    fresh = beside + big + (rt(small + keys * y) + outer)**2
    t["all"] = (rt(fresh) + rt(6 * t["seed"]))**2 if adaptive else fresh + t["seed"]
    return t


def void(d, **k):
    lo, hi = 100.0, 256.0 - d - 3.01
    for _ in range(60):
        mid = (lo + hi) / 2
        kem = 4 * two(d + mid - 256) if k.get("priced") else 0
        lo, hi = (mid, hi) if terms(two(mid), two(d), kem=kem, adaptive=k["adaptive"])["all"] < 1 else (lo, mid)
    return lo


print("0. Controls: figures printed in proofs/quantum-lift.md (Table 4) and proofs/adaptive-quantum-kem.md (Table 1)")
c = terms(two(128), two(64), n=0)
found = (lg(c["hide"]**2), lg(c["pad"]**2), weak(32), weak(64))
print("   Hide on 32 bytes, Theorem 9 on 64 bytes at D = 2^64, and c_D at 2^32 and 2^64:", [round(x, 2) for x in found])
assert [round(found[0]), round(found[1]), round(found[2], 2), round(found[3], 2)] == [-62, -185, 11.26, 21.51]
other_length = terms(two(128), two(64), n=0, string=384, padded=two(-384))
wrong = [round(lg(other_length[k]**2)) for k in ("hide", "pad")]
print("   the same two terms on 48 bytes must not return -62 and -185:", wrong)
assert wrong[0] != -62 and wrong[1] != -185
q, d, n, m = two(128), two(64), two(CAP), 25
hops = (2 * rt(d * q * m * DELTA) + rt(n * m * DELTA + m * m * DELTA / 2))**2 * 2 + m * DELTA / 2
roots = rt((2 * n * m + 3 * m * m / 2) * DELTA) + 4 * rt(d * q * m * DELTA)
print("   step 0 at 25 parties, one run: the hops over the printed term, static and under falls:", [round(float(x), 3) for x in (hops / seeded(q, d, n, m, 1), roots**2 / (6 * seeded(q, d, n, m, 1)))])
assert hops <= seeded(q, d, n, m, 1) and roots**2 <= 6 * seeded(q, d, n, m, 1)
print("   half the term, as for one use of the rule, must not cover the hops:", bool(hops <= seeded(q, d, n, m, 1) / 2))
assert not hops <= seeded(q, d, n, m, 1) / 2
short = seeded(q, d, n, m, 1, two(-256)) / c["all"]
print("   on lasting seeds and values of 32 bytes the term must not be small beside the others; ratio:", round(float(short), 2))
assert short > 0.5

print(f"1. log2 of each term at Q = 2^128, n = 2^{CAP}, 17 of 25, one run of key generation (squares of the terms beside a root)")
roots = ("x1", "x2", "pad", "ext", "rho", "id", "twist")
for d in (32, 64, 96):
    t = terms(two(128), two(d))
    print(f"   D = 2^{d}: " + ", ".join(f"{k} {lg(v**2 if k in roots else v):.1f}" for k, v in t.items() if k != "hide"))
print("2. All terms in queries, bounds rounded up and void points down, with the factor 1.05 for failed key checks under falls: D | static | void from | adaptive | void from | with ML-KEM priced by a search: static; adaptive; void from | search among challenges")
for d in (32, 64, 96):
    kem = 4 * two(d + 128 - 256)
    row = [lg(terms(two(128), two(d), kem=k, adaptive=a)["all"]) for k in (0, kem) for a in (False, True)]
    print(f"   2^{d} | {up(row[0])} | 2^{down(void(d, adaptive=False))} | {up(row[1])} | 2^{down(void(d, adaptive=True))} | {up(row[2])}; {up(row[3])}; 2^{down(void(d, adaptive=True, priced=True))} | {d + 128 - 225}")
    print("      to a hundredth:", [round(x, 2) for x in row])
print("   by size, D = 2^64, ML-KEM priced: ", {f"{t} of {n}": [up(lg(terms(two(128), two(64), n, f, a, kem=4 * two(-64), adaptive=x)["all"])) for x in (False, True)]
                                             for t, n, f, a in ((5, 5, 2, 3), (7, 10, 3, 4), (9, 13, 4, 7), (13, 19, 6, 13), (17, 25, 8, 17))})
print("   1,024 runs of key generation, D = 2^64, advantages zero:", [up(lg(terms(two(128), two(64), runs=1024, adaptive=x)["all"])) for x in (False, True)])
plain = [terms(two(128), two(64), adaptive=x)["all"] for x in (False, True)]
print("   in units of DQ 2^-256, static:", round(float(plain[0] / two(-64))), "; bits gained, static and adaptive, by strings of 48 bytes alone (in the static bound the secrets of ML-KEM too):",
      [round(lg(p / terms(two(128), two(64), adaptive=x, string=384)["all"]), 1) for p, x in zip(plain, (False, True))], "; by larger fields alone:",
      [round(lg(p / terms(two(128), two(64), adaptive=x, field=128)["all"]), 1) for p, x in zip(plain, (False, True))])


def gain(d, priced, **k):
    """Bits gained by longer strings or larger fields, static and adaptive."""
    at = lambda x, **more: terms(two(128), two(d), kem=priced * 4 * two(d - 128), adaptive=x, **more)["all"]
    return [round(lg(at(x) / at(x, **k)), 2) for x in (False, True)]


print("   bits gained with the secrets of ML-KEM kept at 32 bytes, static and adaptive: D; by strings of 48 bytes; by both changes; by both changes in the priced columns")
for d in (32, 64, 96):
    print(f"      2^{d};", gain(d, 0, string=384, secret=256), ";", gain(d, 0, string=384, field=128, secret=256), ";", gain(d, 1, string=384, field=128, secret=256))
kept, longer = gain(64, 0, string=384, field=128, secret=256), gain(64, 0, string=384, field=128)
print("   control, the static gain of both changes must be far larger if these secrets had 48 bytes too:", longer[0])
assert longer[0] > kept[0] + 50 and longer[1] == kept[1]
print("   extractions that a solver makes, log2: static", round(log2(8 + 64 * 8 * 17), 1), "; adaptive, at the caps", round(log2(8 + 8 * 17 * (64 + 8 * 2**60 + 2**64)), 1))

print("3. Levels with no database. Row | printed level, chain, attempts, kB sent; received | static: the same | adaptive: the same")
ROWS = json.load(open("_pingo_rows.json"))
F, AIM = {5: 2, 7: 3, 9: 4, 13: 6, 17: 8}, 2.0**(-92 - 72)
PASS = dict(zip(ROWS, (0.972, 0.972, 0.972, 0.972, 0.960, 0.972, 0.960, 0.964, 0.948, 0.933, 0.941, 0.958, 0.949, 0.940, 0.921, 0.862)))
LOAD = {"planes 5 5 3": 2 / 3, "planes 5 7 3": 3 / 5, "planes 5 9 3": 3 / 5}


def least(test, start, step):
    x = start
    while not test(x):
        x += step
    return x


def cut(total, aim):
    tail = np.cumsum(total[1][::-1])[::-1]
    return total[0] + int(np.flatnonzero(np.append(tail, 0) <= aim)[0]) - 1


def split(a, f, b):
    """For each count of cheaters at the toss: the cheaters' reach, late falls included, and the honest total, for both signs."""
    s = floor(2 * (1 + (0.0226 * b + 1e-5) / STEP) + 2.0**-33)
    down = honest(b, -DITHER)
    sides = ((honest(b, DITHER), cheater(b, margin(b), 1)), ((-(down[0] + len(down[1]) - 1), down[1][::-1]), cheater(b, margin(b), -1)))
    out = []
    for bad in range(min(f, a - 1) + 1):
        pair = []
        for one, cheat in sides:
            c, h = (0, np.ones(1)), (0, np.ones(1))
            for _ in range(bad):
                c = add(c, cheat)
            for _ in range(a - bad):
                h = add(h, one)
            reach = cut(c, AIM / 2) + min(f - bad, a - bad - 1) * s
            pair.append((h[0] + reach, h[1]))
        out.append(pair)
    return out


def price(name, t, a, top, n):
    pts = schedules(t, F[t], a, top, PASS[name], n, LOAD.get(name))
    v0, v1 = ceil(top / STEP), ceil((top + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    room = min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP
    if n > 21 or word >= 8192 or room <= 7.3:
        return f"{top:.2f}, {n}: outside the premises (chain at most 21; room {room:.2f} nats)", None
    assert n * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP
    sent = at_rounds(pts, 5)
    return f"{top:.2f}, {n}, {exp(top) / -expm1(-WINDOW) / PASS[name]:.1f}, {sent:.1f}; {other(pts, 5, 3):.0f}", sent


for name, (b, top, n, *_) in ROWS.items():
    t, a = int(name.split()[1]), int(name.split()[3])
    sums = totals(a, min(F[t], a - 1), b, margin(b))
    control = round(least(lambda x: (1 + 1e-5) * 2.0**72 * max(high(u, x) for u, _ in sums) < 0.265, 0.5, 0.01), 2)
    assert abs(control - top) < 0.011, (name, control, top)
    one = round(least(lambda x: max(high(u, x) for u, _ in sums) <= AIM / 2, top, 0.01), 2)
    n1 = least(lambda k: max(low(d, one, k) for _, d in sums) <= AIM / 2, n, 1)
    parts = split(a, F[t], b)
    both = round(least(lambda x: 2.0**72 * max(high(u, x) for u, _ in parts) < 0.265, top, 0.01), 2)
    n2 = least(lambda k: 2.0**72 * max(low(d, both, k) for _, d in parts) < 0.01, n, 1)
    cells = [price(name, t, a, top, n)[0], price(name, t, a, one, n1)[0], price(name, t, a, both, n2)[0]]
    print(f"   {name} | " + " | ".join(cells), flush=True)

print(f"4. Glaze and robust Pingo at Q = 2^128, n = 2^{CAP}: log2 at D = 2^32, 2^64, 2^96")
for what, g in (("salts of 24 bytes", lambda q, d, n: 4 * d * q * two(-192)),
                ("the proof's chain at 2^-198.2", lambda q, d, n: chain(q, d, n, two(-198.2), 4, 1200, 2, two(-384))),
                ("the same at 2^-229, digests of 64 bytes", lambda q, d, n: chain(q, d, n, two(-229), 4, 1200, 2)),
                ("extraction of 2^86 cells on 48 bytes (square)", lambda q, d, n: 64 * q * q * two(86 - 384)),
                ("the same on 64 bytes", lambda q, d, n: 64 * q * q * two(86 - 512)),
                ("binding on 48 bytes", lambda q, d, n: (pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * q * two(-384)),
                ("pool keys with no name of the pool, 2^64 pools", lambda q, d, n: 4 * d * q * two(64 - 256)),
                ("a challenge over a field of 184 bits", lambda q, d, n: 4 * d * q * two(-184))):
    print(f"   {what}:", [round(lg(g(two(128), two(d), two(CAP))), 1) for d in (32, 64, 96)])


def unit(*parts):
    """A call counts once for each 64 bytes of its input; four bytes per part cover the lengths that H encodes."""
    return ceil(sum(p + 4 for p in parts) / 64)


def pool_calls(t, f, a, blocks, k):
    """Upper counts for one run of a pool, by the steps of specs/pingo.md: the signer's calls with the digests that its
    requests list, and the game's own. Each block runs to the end of Answer, the signer is active and a keeper and also sends
    gates, no stream is kept between steps, a nonce takes two tries, and the message itself is left out. The veils, tags and
    sixteen further entries of the adaptive form are counted too."""
    held, every, turns, depth = comb(t - 1, f), comb(t, f), t if a < t else 1, ceil(log2(k))
    extra = 44 + next(e for e in range(20) if 10**4 * 4**e > 2574**2 * held)
    stream, points = unit(32 + 8 + 68), max(held + (a - 1) * comb(t - 2, f), a * comb(t - 2, f))
    leaf, node, twist, draw = unit(68, 2, 32, 274 * 16), unit(68, 4, 64, 64), 4 * unit(32 + 8 + 38), unit(32, 64, 2, 2, 1, 32)
    fold, steer, cm = unit(1, 182, 2, 327 * 16) + 10 * unit(1, 64, 32, 32), 64 * (unit(64 + 768) + 1), unit(68, 48)
    proof, rounds = 32 + 64 * depth + ceil((2843 + 311 * extra + 16 * (16 + extra)) / 8) + 608, 40
    engine = 2 * held * stream + rounds * ((t - 1) * stream + unit(2, 64, 14 * 32)) + t * (t - 1) * stream
    once = unit(64) + unit(64, 2 * t + 4, 32 * t) + t + engine + (turns * (held + points) + held) * stream
    once += unit(64, t * turns * 16 * (14 + extra)) + unit(64, 64, 0, 32 * (f + 1)) + 2 * t * stream
    attempt = ceil((135 + 21 + 12 * a) / 512) + 1 + leaf + 2 * node + twist + 2 * (8 * unit(32 + 8 + 32) + (a - 1) * stream) + 30 + steer
    block = 5 * held * stream  # bits: in the engine, at Commit, Score, Prove and Answer
    block += 3 * held * stream + 3 * points * stream + 2 * held * stream  # own masks at Roots and Prove; points at Answer, of kappa too; keys and blinds
    block += 6 * draw + (1 + a) * cm + unit(64 + 257) + unit(64, 2, 0) + unit(64, 2, 64, 64 * a, 64) + 2 * (f + 1 + t) * unit(64, 2, 2, 32)
    block += twist + fold + a * (leaf + depth * node + twist + fold) + unit(64, 50 + 2 * a, a * proof) + 3 * (t - 1) * stream + unit(64, 2, 32) + 1
    block += a + a * (2 + depth) + 1  # the roots in lst; the roots, cm, paths and sum that requests list
    game = 3 * every * stream + 2 * f * held * stream + f * fold + k * (f * twist + steer)  # values in the places of cheaters
    return once + blocks * (block + k * attempt), (every + turns * f * held) * stream + blocks * game


def key_calls(n, t, f, a, s):
    """One run of key generation and one load for a signer set, together; each step expands a piece or a root once."""
    g = n - a + 1
    held, root = comb(n - 1, g - 1), lambda size: unit(64 + 8 + 32 * comb(n - size, g - size))
    pieces = held * (root(g) + unit(64 + 8 + 64)) + (comb(n - 1, s - 1) * (root(s) + unit(64 + 8 + 64)) if s else 0)
    boxes = 4 * (n - 1) * unit(64 + 4 + 64 + 1568 + 32) + ceil((comb(n, g) // n + n) * g / 2) + ceil(held / 2)
    public = 2 * unit(161 + 4160 * n) + 2 * unit(8224) + unit(64 + 8000 * n) + n * (2 * unit(64 + 2 + 64) + 400)  # 400 for ML-KEM and ML-DSA-87, per party
    seeds = comb(t - 1, f) * (root(t - f) + 3) + (n - 1) * (root(2) + 3) + root(1) + 3
    return 2 * pieces + held * unit(64 + 5) + boxes + 3 * (n - 1) * (root(2) + unit(1800)) + 2 * root(1) + public + seeds


print(f"5. Honest calls at the caps, log2, rounded up, against n = 2^{CAP}. Row | per attempt, signer; game | 2^64 runs of step 1 with the loops of the pick | a run of key generation with a load")
GROUPS = {"ramp 5 5 3": 2, "ramp 5 7 3": 3, "ramp 5 7 5": 2, "ramp 5 9 3": 4, "ramp 7 10 4": 4}
most = {}
for name in ROWS:
    kind, t, n, a = name.split()[0], *map(int, name.split()[1:])
    layouts = [pool_calls(t, F[t], a, 2**(16 - j), 2**j) for j in range(17)]
    assert layouts[0] == max(layouts, key=sum), name  # one attempt for each block is the worst layout
    signer, game = layouts[0]
    most[name] = 2**64 * (signer + game) + 2**(25 + 72), key_calls(n, t, F[t], a, GROUPS.get(name, 3) if kind == "ramp" else 0)
    print(f"   {name} | {up(log2(signer) - 16)}; {up(log2(game) - 16)} | {up(log2(most[name][0]))} | {up(log2(most[name][1]))}")
signing, keys = (max(x[i] for x in most.values()) for i in (0, 1))
assert signing + 2**72 * keys < 2**(CAP - 3)
pools = signing - 2**(25 + 72)  # the calls of pool_calls, without the loops of the pick
print("   with 2^72 runs of key generation or loads, the largest count:", up(log2(signing + 2**72 * keys)), "; the calls of the pools alone must not fit under 2^100:", pools <= 2**100)
assert not pools <= 2**100 and all(x[0] < 2**98 for name, x in most.items() if name != "ramp 17 25 17")
sums = lambda n: [up(lg(terms(two(128), two(d), n=n, kem=k * 4 * two(d - 128), adaptive=x)["all"])) for d in (32, 64, 96) for k in (0, 1) for x in (False, True)]
print("   the twelve sums of section 2 are the same at n = 2^96, 2^120 and 2^128:", [sums(two(e)) == sums(two(CAP)) for e in (96, 120, 128)], "; at n = 2^150 they must move:", sums(two(150)) != sums(two(CAP)))
assert sums(two(96)) == sums(two(CAP)) == sums(two(120)) != sums(two(150))
