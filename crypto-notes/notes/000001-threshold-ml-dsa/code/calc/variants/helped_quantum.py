"""Numbers in proofs/pingo-helpers-quantum.md: honest calls, constants of the new steps, terms in queries, the factor X and margins.

Run: python3 helped_quantum.py   (about a minute on two cores)

The terms are those of pingo_quantum_terms.py and the factor that of pingo_quantum_cut.py, on the twenty parameter sets of
specs/glaze-helped.md. The margins put the entry in _helped_quantum.json into the programs and stored prices of calc/margins,
and part 5 compares it with the quantum entries for these sets in calc/margins/_data.
Controls return the figures that these scripts print for Pingo.
"""
import importlib
import os
import sys
from math import ceil, comb, exp, lgamma, log, log2, pi, sqrt
from multiprocessing import Pool

from mpmath import mp, mpf

from _cut import STEP, WINDOW, Row, factor, heavy, least_cap, moment, stop
from _helped_rows import ROWS, key, name
from _shared_keys import steps

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")
mp.prec = 120
two, rt, lg = (lambda e: mpf(2)**e), mp.sqrt, (lambda x: float(mp.log(x, 2)))
DELTA, PRIME, CAP, Q = two(-512), two(255) - 19, 104, 8380417
SETS = [r for r in ROWS if "o" in r[10]]
TILT = (0.245, 0.257, 0.242, 0.179, 0.189, 0.187, 0.232, 0.219, 0.243, 0.244, 0.253, 0.209, 0.204, 0.167, 0.227, 0.246, 0.185, 0.199, 0.167, 0.260)
up = lambda x, k=10: ceil(k * x - 1e-6) / k
failed = []
need = lambda ok, what: failed.extend([] if ok else [what])


def levels(r):
    """The levels that a description can give: on teams the largest team has up to N - T' + 1 members."""
    kind, t, n, f, a = r[:5]
    return range(t - f, n - a + 2) if kind == "teams" else [max(key(r)[5], t - f)]


def unit(*parts):
    """A call counts once for each 64 bytes of its input; four bytes per part cover the lengths that H encodes."""
    return ceil(sum(p + 4 for p in parts) / 64)


def pool_calls(t, n, f, a, turns, blocks, k, helped=True):
    """Upper counts for one run of a pool, as in pingo_quantum_terms.py: the signer's calls with listed digests, and the game's.
    With helpers the request holds A, the content holds V, and a keeper forms a key and a cover for each holder outside S."""
    held, every, depth = comb(t - 1, f), comb(t, f), ceil(log2(k))
    extra = 44 + next(e for e in range(20) if 10**4 * 4**e > 2574**2 * held)
    stream, points = unit(32 + 8 + 68), max(held + (a - 1) * comb(t - 2, f), a * comb(t - 2, f))
    leaf, node, twist, draw = unit(68, 2, 32, 274 * 16), unit(68, 4, 64, 64), 4 * unit(32 + 8 + 38), unit(32, 64, 2, 2, 1, 32)
    fold, steer, cm = unit(1, 182, 2, 327 * 16) + 10 * unit(1, 64, 32, 32), 64 * (unit(64 + 768) + 1), unit(68, 48)
    proof, rounds = 32 + 64 * depth + ceil((2843 + 311 * extra + 16 * (16 + extra)) / 8) + 608, 40
    engine = 2 * held * stream + rounds * ((t - 1) * stream + unit(2, 64, 14 * 32)) + t * (t - 1) * stream
    once = unit(64) + unit(64, 2 * t + 4 + 2 * a * helped, 32 * t) + t + engine + (turns * (held + points) + held) * stream
    once += unit(64, t * turns * 16 * (14 + extra)) + unit(64, 64, 0, 32 * (f + 1)) + 2 * t * stream
    attempt = ceil((135 + 21 + 12 * a) / 512) + 1 + leaf + 2 * node + twist + 2 * (8 * unit(32 + 8 + 32) + (a - 1) * stream) + 30 + steer
    block = 10 * held * stream + 3 * points * stream
    block += 6 * draw + (1 + a) * cm + unit(64 + 257) + unit(64, 2, 0) + unit(64, 2, 64, 64 * a, 64) + 2 * (f + 1 + t) * unit(64, 2, 2, 32)
    block += twist + fold + a * (leaf + depth * node + twist + fold) + unit(64, 50 + 2 * a, a * proof) + 3 * (t - 1) * stream + unit(64, 2, 32) + 1
    block += a + a * (2 + depth) + 1
    block += helped * (2 + (n - t) * (unit(32, 64, 64, 2, 2) + unit(64, 2, 2, 32)))
    game = 3 * every * stream + 2 * f * held * stream + f * fold + k * (f * twist + steer)
    return once + blocks * (block + k * attempt), (every + turns * f * held) * stream + blocks * game


def key_calls(r, g):
    """One run of key generation with a Load and a derivation for a signer set. A party deals at most the seeds that it holds."""
    kind, t, n, f, a = r[:5]
    held, root, piece = comb(n - 1, g - 1), (lambda s: unit(64 + 8 + 32 * comb(n - s, g - s))), unit(64 + 8 + 64)
    if kind == "ramp":
        pieces = comb(n - 1, n - a) * (root(n - a + 1) + piece) + sum(comb(n - 1, s - 1) * (root(s) + piece) for s in key(r)[1])
    else:
        pieces = root(1) + piece if kind == "teams" else 2 * (root(2) + piece)
    boxes = 4 * (n - 1) * unit(64 + 4 + 64 + 1568 + 32) + ceil(held * g / 2)
    public = 2 * unit(354 + 8 * n + 4160 * n) + 2 * unit(8224) + unit(64 + 8000 * n) + n * (2 * unit(64 + 2 + 64) + 400)
    seeds = comb(t - 1, f) * (root(t - f) + 3) + (n - 1) * (root(2) + 3) + root(1) + 3
    return 2 * pieces + held * unit(64 + 5) + boxes + 3 * (n - 1) * (root(2) + unit(1800)) + 3 * root(1) + public + seeds


def chain(q, d, n, eps, parts, outside):
    s = q + n
    a = 2 * (rt(eps) + rt((parts + outside + 2) * s * DELTA)) * rt(d * q) + n * rt(2 * s * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def terms(d, parties, f, active, q=two(128), n=two(CAP), load=0, kem=0, tries=0, bare=False, helped=True):
    """All terms in queries for one run of key generation. load: the most approval keys with one cover, or 0 on a closed key;
    kem and tries price ML-KEM by a search and add the tries of the signer; bare: the form with little or no database."""
    s, u, ell = q + n, d * q * two(-256), 4 * f * two(72) + 2 * f
    search = (rt(n) + 2 * rt(d * q))**2
    x1 = 2 * rt(2 * u) + 2 * rt(d * q * n * DELTA) + 2 * rt(u)
    x2 = 2 * rt(max(d * q / PRIME, load * u))
    pad = 2 * pi * rt(6 * f * s * DELTA) * (2 * rt(f * d * q) + f * n) if bare else 2 * pi * rt(3 * s * DELTA) * (rt(d * q) + n)
    ext, fresh = 8 * s * rt(ell * DELTA), rt(s * two(-256)) + rt(2 * s * DELTA) + rt(s * two(64) * DELTA)
    bind = (pi * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    core = (rt(2 * s * DELTA) + ext + 2 * rt(s * DELTA))**2 + ext**2 if bare else ext**2
    inner = chain(q, d, n, 14 * two(-256), 22, 25) + chain(q, d, n, two(-254), 1, 4) + 2 * rt(9 * s * two(64) * active * two(-508)) + bind + fresh**2 + core
    e1 = (4 + max(3, load)) * n * two(-256) + search * DELTA + n * n * two(-509) + (two(-265) if load else 0)
    seed = 2 * (2 * rt(d * q * parties * DELTA) + rt((n + parties) * parties * DELTA))**2
    once = seed + 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA + helped * search * two(-424)
    once += kem * parties * (parties - 1) * 4 * u + tries * 3 * parties * search * two(-256)
    return once + (rt(e1 + (rt(inner) + ext + fresh)**2) + x1 + x2 + pad)**2


def premises(level, n):
    """What Theorem C and Lemma 9 (c) ask of a level and a chain."""
    v0, v1 = ceil(level / STEP), ceil((level + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    return (n <= 21 and word < 8192 and min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP > 7.3
            and n * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP)


def cut(r):
    """The tilt at order 1 (control), log2 X in the three forms, and the least pair at which it is one bit with no database."""
    row, top, n = Row(r[7] / 1e4, r[4], r[3]), r[8] / 100, r[9]
    cases = row.cases(top, n)
    x = [factor(cases, least_cap(cases, rule, aim), bits)[0] for rule, aim, bits in ((heavy, 2.0**-39, 94), (heavy, 2.0**-63, 94), (stop, 2.0**-94, 94), (stop, 2.0**-65, 65))]
    under = lambda x: [(m - ceil(top / STEP), p) for m, p in enumerate(x[1], x[0])]  # how far under zero an extreme score lets a total lie
    edge = 2.0**72 * max(sum(p * exp(STEP * m) for m, p in under(x) if m > 3000) for (_, i), x in row.ru.items() if i == 0)
    none = lambda level, k: (lambda c: factor(c, least_cap(c, stop, 2.0**-94))[0])(row.cases(level, k))
    lo, hi = 0, 200
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if none(top + mid / 100, n + 6) <= 1 else (mid + 1, hi)
    level = round(top + lo / 100, 2)
    return moment(cases, 1, 600), moment(row.cases(top - 0.03, n), 1, 600), x, level, next(k for k in range(n, n + 7) if none(level, k) <= 1), edge


if __name__ == "__main__":
    print("0. Controls, against pingo_quantum_terms.out at 17 of 25")
    sums = [round(lg(terms(two(d), 25, 8, 17, kem=k, helped=False)), 2) for k in (0, 1) for d in (32, 64, 96)]
    calls = [up(log2(x) - 16) for x in pool_calls(17, 25, 8, 17, 1, 2**16, 1, False)]
    print("   all terms at D = 2^32, 2^64, 2^96, then with ML-KEM priced:", sums, "; calls per attempt, signer and game:", calls)
    need(sums == [-87.97, -55.97, -23.97, -84.62, -52.62, -20.62] and calls == [19.9, 19.1], "the figures of the base")

    print(f"1. Honest calls, log2, rounded up, against n = 2^{CAP}. Set | per attempt, signer; game | 2^64 pools with the loops of the pick | levels | a run with a Load and a derivation, at the least level; at the dearest")
    pools, keys = [], []
    for r in SETS:
        kind, t, n, f, a = r[:5]
        layouts = [pool_calls(t, n, f, a, t if kind == "ramp" and a < t else 1, 2**(16 - j), 2**j) for j in range(17)]
        need(layouts[0] == max(layouts, key=sum), f"the worst layout at {name(r)}")
        pools.append(2**64 * sum(layouts[0]) + 2**97)
        each = [key_calls(r, g) for g in levels(r)]
        keys.append(max(each))
        print(f"   {name(r)} | {up(log2(layouts[0][0]) - 16)}; {up(log2(layouts[0][1]) - 16)} | {up(log2(pools[-1]))} | {levels(r)[0]} to {levels(r)[-1]} | {up(log2(each[0]))}; {up(log2(keys[-1]))}")
    whole = max(x + 2**72 * y for x, y in zip(pools, keys))
    print(f"   with 2^72 runs, Loads, derivations or approvals from outside: 2^{up(log2(whole))}; with 2^77 of them (control) the cap holds: {max(x + 2**77 * y for x, y in zip(pools, keys)) <= 2**CAP}")
    need(whole < 2**101 and max(x + 2**77 * y for x, y in zip(pools, keys)) > 2**CAP, "the cap on n")

    print("2. Constants of the new steps, log2")
    second = [float(steps(key(r)[0])[1])**0.5 for r in ROWS if r[0] != "stock" and r[10] != "a"]  # the keys on dealt masks too
    theta = lambda v: 2 * sum(exp(-2 * pi * pi * v * k * k) for k in (1, 2))
    mass = max((1 + 2 * exp(-(Q / 2)**2 / (2 * x * x))) / (x * sqrt(2 * pi) * (1 - theta(x * x))) for x in second)
    record = (1 - 2.0**-14) * (1536 * log2(mass) + 2.0**-73.9 / log(2))
    print(f"   a hidden Gaussian piece, second part: deviations {min(second):.1f} to {max(second):.1f} steps, a class modulo q {log2(mass):.2f}, a record {record:.0f}; a record on stock pieces {-1536 * log2(9):.0f}")
    need(418 < min(second) and max(second) < 3250 and mass < 2.0**-10 and record < -15359 and 1536 * log2(9) > 4800, "the mass of a record")
    listed, dealt = max(comb(r[2], g) for r in SETS for g in levels(r)), comb(25, 7)
    equal = log2(listed / 2 * 2.0**-256 + 2.0**(128 - 385))
    print(f"   listed groups {listed:,}, and {dealt:,} on dealt masks at the level 7 among 25; equal seeds, over R_0^2: {log2(listed / 2) - 256:.1f}; with equal strings of 48 bytes under fresh in 2^64 runs, at R_0 = 1: {equal:.1f}")
    need(equal < -234.6 and all(2 <= g <= r[2] - r[3] for r in SETS for g in levels(r)) and dealt < listed, "equal strings")
    values = max(r[1] * (r[1] + 1) * (r[3] + 1) for r in SETS)
    print(f"   field values that the signers of a block read in Answer, at most {values:,}, each 19 * 2^-255 off uniform: {log2(38 * values) - 256:.1f}; a toss {log2(38) - 256:.1f}")
    need(38 * values < 2**17 and 38 < 2**6, "the field values")
    meet = lambda k, out=384: 512 + log2(600) + 256 * k - lgamma(k + 1) / log(2) - out * (k - 1)
    print(f"   k strings with one cover in some row: k = 9, {meet(9):.1f}; controls k = 6, {meet(6):.1f}, and k = 9 on covers of 32 bytes, {meet(9, 256):.1f}")
    need(meet(9) < -265 and meet(6) > 0 and meet(9, 256) > 0, "the load under cover")
    print(f"   one class for all waiting keys of a pair, 4 D Q 2^(72 - 256) at Q = 2^128 and D = 2^64: {2 + 192 + 72 - 256}")
    print(f"   an input under fresh holds the bytes of one of 2^64 runs: {64 - 384}; an output of Name over (1 + 2^-50) times its share, in some row of 2^384 inputs: {384 - 2.0**28 / 3 / log(2):.2e}; equal bytes, over Q_n^2: {log2((1 + 2.0**-50) / 2) - 256:.2f}")
    print(f"   products of the engine for an attempt, at most {max(206 + r[9] - 1 + 12 * r[4] + 12 for r in SETS)} against 2^11 for nine levels")

    print("3. Terms in queries at Q = 2^128, one run of key generation, log2 rounded up, at D = 2^32, 2^64, 2^96. Keys | all; in units of u | with the signer's tries | with ML-KEM priced too | little or no database")
    for what, n, f, a, load in (("closed, 5 holders", 5, 2, 3, 0), ("closed, 13 holders", 13, 6, 13, 0), ("closed, 17 holders", 17, 8, 17, 0), ("closed, 25 holders", 25, 8, 12, 0),
                                ("open, 19 holders", 19, 6, 9, 8), ("open, 25 holders", 25, 8, 12, 8)):
        at = lambda **k: [up(lg(terms(two(d), n, f, a, load=load, **k))) for d in (32, 64, 96)]
        print(f"   {what} | {at()}; {round(float(terms(two(64), n, f, a, load=load) / two(-64)))} | {at(tries=1)} | {at(tries=1, kem=1)} | {at(bare=True)}")
        need(at() == at(bare=True) == [up(lg(terms(two(d), n, f, a, load=load, n=two(120)))) for d in (32, 64, 96)], f"the sums at {what}")
    print(f"   short streams at D = 2^64: {lg((rt(two(CAP)) + 2 * two(96))**2 * two(-424)):.1f}; the search among challenges: -65, -33, -1")

    print("4. Set | 2^72 (Z - 1) at order 1; 0.03 lower (controls) | tilt in bits | log2 X at w = 2^-39; 2^-63; with no database; the same at errors of 2^-64 | guess of the corrupt set | one bit with no database: level, chain, times the attempts")
    with Pool(2) as pool:
        found = pool.map(cut, SETS, 1)
    for r, z, (one, lower, x, level, n, _) in zip(SETS, TILT, found):
        ok = premises(level, n)
        print(f"   {name(r)} | {one:.3f}; {lower:.2f} | {z / log(2):.2f} | {up(x[0], 100)}; {up(x[1], 100)}; {up(x[2], 100)}; {up(x[3], 100)} | {log2(sum(comb(r[2], j) for j in range(r[3] + 1))):.1f} | "
              f"{level:.2f}, {n}, {exp(level - r[8] / 100):.2f}")
        need(abs(one - z) < 6e-4 and lower > 2 * z and premises(r[8] / 100, r[9]) and ok, f"the tilt and the premises at {name(r)}")
    need([up(v, 100) for v in found[0][2]] + list(found[0][3:5]) == [5.24, 14.27, 18.77, 8.45, 1.48, 13] and not premises(2.02, 22), "the row of the base in pingo_quantum_cut.out")
    print(f"   the sums start {3000 * STEP:.1f} nats under zero, and lower totals weigh at most 2^{log2(max(x[5] for x in found)):.0f} over all attempts")
    need(max(x[5] for x in found) < 2.0**-200, "the range of the sums")

    data = [os.path.join(margins.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
    instances, designs = margins.load(data + [os.path.join(HERE, "_helped_quantum.json")])
    pricers = [margins.Pricer(instances, designs, margins.models()[k]) for k in ("q40", "q64")]
    pair = lambda d, **over: "; ".join(f"{p.level(d, over)[0] - margins.yardstick(p, False):+.1f}" for p in pricers)
    own = lambda p, on, more=0: 0.5 + more + p.adv(on, 72 + 25 + 18)  # the pick loop at its cap, with the loss of margins/fixed_work.py
    base = next(d for d in designs if d["id"] == "pingo" and d["model"] == "QROM" and not margins.is_strong(d))
    control = [pair(base, **k) for k in ({"db": 0}, {"rare": 1}, {"rare": 0})] + [round(own(pricers[1], on), 1) for on in ("mlwe-cont-glaze", "mlwe-65", "stmsis-65")]
    print("5. Margins and plateaus at the depths 2^40 and 2^64. Control, Pingo on a ramp with a free database, a rare one and none, and its plateaus:", control)
    need(control == ["+1.0; -0.2", "+0.8; -1.1", "-1.5; -2.7", -77.9, -76.3, -74.8], "the margins of the base")
    print("   Set | the cheaper form of part (b) | no database | the same at one bit | part (a), free database | plateau of the cheaper form, log2; on SelfTargetMSIS at 2^64 | its rise over the tilt")
    kinds = {"ramp": (0, 3), "triangle": (1,), "teams": (2,), "stock": (4,)}
    for r, z, (_, _, x, *_) in zip(SETS, TILT, found):
        d = next(d for d in designs if d["id"] == "pingo-helped" and d["setting"]["kind"] in kinds[r[0]] and [d["setting"][k] for k in ("N", "f", "Ta")] == list(r[2:5]))
        c = d["setting"]
        need([c[k] for k in ("x39", "x63", "x0", "z", "B")] == [up(v, 100) for v in x[:3]] + [z, r[7] / 1e4], f"the cell of {name(r)}")
        rise = [(c[k] if c[k] + 0.11 < c["x0"] else c["x0"]) - z / log(2) for k in ("x39", "x63")]
        print(f"   {name(r)} | {pair(d)} | {pair(d, rare=0)} | {pair(d, rare=0, x0=1)} | {pair(d, db=0)} | "
              f"{own(pricers[0], c['key'], rise[0]):.1f}; {own(pricers[1], c['key'], rise[1]):.1f}; {own(pricers[1], 'stmsis-65', rise[1]):.1f} | {rise[0]:.1f}; {rise[1]:.1f}")
    same = all(pair(d) == pair(d, op=0) for d in designs if d["id"] == "pingo-helped" and d["setting"]["op"])
    print("   closed keys on teams have the margins of open ones:", same)
    need(same, "closed keys on teams")
    mine = [d for d in designs if d["id"] == "pingo-helped"]
    figures = lambda d: [p.level(d, k)[0] for k in ({}, {"rare": 0}, {"db": 0}) for p in pricers] + [pricers[0].online(d)]
    held = {tuple(d["setting"][k] for k in ("kind", "N", "f", "Ta")): figures(d) for d in mine}
    gap = lambda e, kind: max(abs(a - b) for a, b in zip(figures(e), held[(kind,) + tuple(e["setting"][k] for k in ("N", "f", "Ta"))]))
    more = lambda bits, ds: max(gap(dict(d, let={**d["let"], "Hn": f"own + {bits}"}), d["setting"]["kind"]) for d in ds)
    moved = [more(6, mine), more(60, mine[:1])]
    print(f"   64 times the honest calls move a level or an online error by under 0.01 bit: {moved[0] < 0.01}; 2^60 times (control): {moved[1] < 0.01}")
    need(moved[0] < 0.01 < moved[1], "64 times the honest calls")
    laid = [e for e in designs if e["id"] in ("pingo-teams", "pingo-pairs") and e["model"] == "QROM" and not margins.is_strong(e)]
    equal = all(gap(e, 4 if e["id"] == "pingo-pairs" else e["setting"]["kind"]) < 0.01 for e in laid)
    print(f"   cells of the quantum entries pingo-teams and pingo-pairs in calc/margins: {len(laid)}; each has the levels and the online error of its set here: {equal}")
    need(len(laid) in (0, 20) and equal, "the entries in calc/margins")
    rare = max(p.adv(on, 104 + 34) - 39 - p.adv(on, 115) for p in pricers for on in ("mlwe-cont-glaze", "mlwe-65", "stmsis-65"))
    print(f"   a branch of weight 2^-39 that pays 2^34 gates for each of 2^104 honest calls lies {-rare:.0f} bits under the plateau")
    need(rare < -10, "the own work of the rare branch")
    print("failed: " + ", ".join(failed) if failed else "all checks and controls hold")
    sys.exit(bool(failed))
