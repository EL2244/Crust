"""Numbers in proofs/pingo-dealt-quantum.md: constants of the steps, honest calls, terms in queries, the factor X and margins.

Run: python3 pingo_dealt_quantum.py   (under a minute)

The margins put the entries in _pingo_dealt_quantum.json into the programs and stored prices of calc/margins.
"""
import importlib
import json
import os
import sys
from math import comb, lgamma

from mpmath import mp, mpf

import _cut
from _cut import *
from _helped_rows import ROWS, margin_of

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, "..", "margins"))
margins = importlib.import_module("_margins")
mp.prec = 160
two, rt, PI = (lambda e: mpf(2)**e), mp.sqrt, mp.pi
lg = lambda x: float(mp.log(x, 2))
up = lambda x, k=10: ceil(k * x - 1e-9) / k
down = lambda x: floor(10 * x + 1e-9) / 10
T, F, S, P, DELTA, CAP, SEARCH = 25, 12, 11, mpf(2)**80 - 93, two(-512), 104, 225.35

print("1. Constants of the steps")
depth = ceil(log2(S))
above = {x >> k for x in range(2**depth, 2**depth + S) for k in range(1, depth + 1)}
tree = 1 + len(above) + S
engine = next(k for k in range(20) if 8**k >= 498 * 2**16 + 3)
m = 13 * (2**16 - 1)
link = ceil(log2(m + 160 + 160 * (ceil(log2(m + 2)) - 1) + 1))
sizes = 3 + 1 + tree + 2 + 10, 1 + tree + 2 + link + 1, 25 + engine, 4 + 2 * F * tree
print(f"   entries on the paths of a deal {tree}; levels of the engine {engine}, of a link {link}; witnesses: proof, link, engine, view {sizes}; names of a toss 2^{log2(F * (2**16 - 1)):.2f}")
print(f"   marks: for a block 1 + {tree} and 4 for an attempt, so at most {1 + tree + 4} f Q_a; a heavy draw reads {1 + 17 + tree} for a cheater, and 64 draws {64 * F * (1 + 17 + tree):,}")
assert tree == 24 and max(sizes) <= 2**10 and F * 2**16 < 2**20 and link == 20 and engine == 9
shares = mpf(5)**-96, 2 / P**3, 1 / P**3 + two(-255), 14 * two(-255)
print("   shares, log2: rows, a level of a proof, weights of a pool or view, a level of the engine", [round(lg(x), 3) for x in shares])
assert shares[1] < shares[0] and max(shares[2:]) < two(-239.9)
load = lambda k: 256 - lgamma(k + 1) / log(2)
print(f"   some note has 100 preimages or more: 2^{load(100):.1f}; a note then has mass 2^{log2(99) - 256:.1f}; control, 50 preimages: 2^{load(50):.0f}")
assert load(100) < -268.7 and two(-268.7) + two(-1000) < two(-268) and load(50) > 0 and 99 * two(-256) < 1 / P**3
b0, proofs = 1100000, log2((2**64 + 2**62) * T)
fresh, shown = 96 * log2(48 * b0 + 1), log2(2 * b0) + 95 * log2(46 * b0 + 1)
print(f"   a draw of row masks has mass 2^-{fresh:.0f}, and 2^-{shown:.0f} given its first failed row; over 2^13 draws and all proofs 2^{proofs + 13 - fresh:.0f} and 2^{proofs + 13 - shown:.0f}")
assert (256 + proofs + 13 - fresh) / 2 < -1001 and 1 + (256 + proofs + 13 - shown) / 2 < -1001
print(f"   collisions of values of 2,048 bits: behind coins 2^{log2(T) + 1023 - 2048:.0f}, behind the parts of tosses on all names 2^{log2(T) + 512 + 511 - 2048:.0f}; listed groups at a = 6: 2^{log2(comb(T, 7)):.1f}")


def runs(count, a):
    """Runs(count, a) of the specification, as (size, number of runs)."""
    if count <= 0:
        return []
    if a == 1:
        return [(1, count)]
    batch = comb(S, a - 1)
    plan = lambda n: ([(a, n)] if n else []) + runs(count - n * batch, a - 1)
    return min((plan(-(-count // batch)), plan(count // batch)), key=lambda x: sum(n * comb(S, z) for z, n in x))


listed = lambda count, a: sum(n * comb(S, z) for z, n in runs(count, a))
assert [listed(462, a) for a in (1, 2, 4, 6)] == [5082, 2310, 990, 462] and [listed(51, a) for a in (1, 2, 4, 6)] == [561, 275, 165, 165]
unit = lambda *parts: ceil(sum(p + 4 for p in parts) / 64)


def deal(count, small, a):
    """Calls of the dealer and of one receiver, with the digests of a path."""
    sizes = [z for z, _ in runs(count, a)] + [z for z, _ in runs(small, a)]
    part = unit(69, 2, 10 * count + small)
    return (sum(comb(T - 1, z) for z in sizes) * unit(111) + S * part + 16 * unit(69, 4, 64, 64),
            sum(comb(T - 2, z - 1) for z in sizes) * unit(111) + part + 5 * unit(69, 4, 64, 64) + 5)


def pool_calls(a, blocks, k):
    """Upper count for one run of a pool. Each block runs to the end of Answer, the signer and all dealers count as keepers, Rows takes all its draws, and a nonce two tries."""
    n, m = blocks * k, 13 * blocks
    h = ceil(log2(m + 2)) - 1
    levels = ceil(log2(m + 160 + 160 * h + 1))
    own, other = deal(465, 51, a)
    rows, fold = unit(182, 2, 2, 3090, 960), unit(64, 360) + 10 * unit(1, 64, 30, 30)
    leaf, twist, path = unit(68, 2, 32, 2590), 4 * unit(78), ceil(log2(k)) * (unit(68, 4, 64, 64) + 1)
    attempt = leaf + 2 * unit(68, 4, 64, 64) + twist + 2 * 8 * unit(72) + 30 + 64 * (unit(832) + 1) + 2 * 60 * T / 64 + 1
    block = 2 * own + (T - 1) * other + 2**13 * rows + T * (leaf + path + unit(68, 64, 64) + twist + rows + fold) + unit(64, 102, T * 6200)
    block += (2 * (F + 1) + 2 * T + 3 * T) * unit(110) + T * (unit(68, 48) + 2) + 2 * unit(64, 2, 264 * 8 * k) + unit(64, 2, 64, 8, 64 * T, 64) + 8 * unit(140)
    pooled, linked = deal(288 + m, 0, a), deal(160 * h + 96 + 3 * (2 * levels + 1), 0, a)
    proof = unit(64, 2, 64, 10 * (288 + m), 20, 1600 * h, 960) + unit(64, 312) + (levels + 1) * unit(1, 64, 30, 30) + unit(64, 2)
    once = (comb(T - 1, a) + (T - 1) * comb(T - 2, a - 1)) * unit(106) + 40 * ((T - 1) * unit(106) + unit(2, 64, 448, 800)) + 10 * (T - 1) * unit(32, 1, 64, 2, 2, 352)
    once += 2 * (T - 1) * ceil(5 * (13 * n + m + 160) / 512) + pooled[0] + linked[0] + (T - 1) * (pooled[1] + linked[1]) + (2**13 + T) * proof
    once += unit(64, T * (64 * blocks + 128 + 10 * (288 + m))) + unit(64, 64, 2 * n, 800) + T * (proof + blocks + 4) + 20
    return once + blocks * block + n * attempt


def key_calls(a):
    """One run of key generation and one load, with the roots and keys of all groups that hold the party."""
    g = a + 1
    roots = sum(comb(T - 1, z - 1) * (unit(72 + 32 * comb(T - z, g - z)) + 3) for z in range(1, g + 1))
    return 2 * roots + 3 * comb(T - 1, a) + T * 2000


print(f"2. Honest calls, log2, rounded up, against n = 2^{CAP}. a | per attempt, worst layout | 2^64 runs, twice for the games, with the loops of the pick | key generation with a load")
for a in range(1, 7):
    layouts = [pool_calls(a, 2**(16 - j), 2**j) for j in range(16)]
    assert layouts[0] == max(layouts)
    whole = 2 * 2**64 * layouts[0] + 2**(25 + 72)
    print(f"   {a} | {up(log2(layouts[0]) - 16)} | {up(log2(whole))} | {up(log2(key_calls(a)))}")
    assert whole + 2**72 * key_calls(a) < 2**102.5
print("   control, a = 12 must not fit under 2^102.5:", up(log2(2 * 2**64 * pool_calls(12, 2**16, 1))))
assert 2 * 2**64 * pool_calls(12, 2**16, 1) > 2**102.5


def chain(q, d, n, eps, w=2**10, nu=2**20):
    s = q + n
    a = 2 * rt(d * q) * (rt(eps) + rt((w * nu + 2) * s * DELTA)) + n * rt((nu + 1) * s * DELTA)
    return (a + rt(n * eps + 2 * a * rt(n * eps)))**2


def terms(q, d, rows=96, keys=1, n=two(CAP), kem=0, units=1):
    """The bound of Theorem 1 with the core and the terms that read no call put to zero. A call for rows counts units times."""
    s, u, ell, t = q + n, d * q * two(-256), 29 * F * two(72), {}
    t["x1"] = 2 * rt(2 * keys * u) + 2 * rt(d * q * n * DELTA) + 2 * rt(keys * u)
    t["x2"] = 2 * rt(u) + 2 * rt(d * q / P**3)
    t["sr"] = 2 * PI * rt(6 * F * s * DELTA) * (2 * rt(F * d * q) + F * n)
    t["rows"], t["weights"] = chain(q, d, n, max(mpf(5)**-rows / units, 2 / P**3)), chain(q, d, n, two(-239.9))
    t["ext"], t["bind"] = 8 * s * rt(ell * DELTA), (PI * rt(2 * d * q) + 2 * rt(2) * n)**2 * (s + ell) * DELTA
    t["set"] = rt(s * two(-256)) + rt(s * two(64) * DELTA) + two(-1000)
    t["coins"] = 2 * rt(s * (9 * two(64) + 20 * two(62)) * T / P**6)
    t["col"] = 4 * (2 * rt(2 * d * q) + rt(n))**2 * s * DELTA
    e1 = (4 * keys + 1) * n * two(-256) + n / P**3 + keys * (rt(n) + 2 * rt(d * q))**2 * DELTA + n * n * two(-509)
    seed = 2 * (2 * rt(d * q * T * keys * DELTA) + rt((n + T * keys) * T * keys * DELTA))**2
    y = (rt(t["coins"] + t["ext"]**2 + t["bind"] + t["set"]**2) + t["ext"] + t["set"])**2
    form = (rt(n) + 2 * rt(d * q))**2 * two(-424)
    t["all"] = seed + t["col"] + form + keys * T * (T - 1) * kem + (12 * T * u if kem else 0) + (rt(e1 + t["rows"] + t["weights"] + keys * y) + t["x1"] + t["x2"] + t["sr"])**2
    return t


def void(d, rows=96):
    lo, hi = 60.0, 256.0 - d - 3.01
    for _ in range(60):
        mid = (lo + hi) / 2
        lo, hi = (mid, hi) if terms(two(mid), two(d), rows)["all"] < 1 else (lo, mid)
    return lo


control = chain(two(128), two(64), two(CAP), 14 * two(-256), 47, 1)
print("3. Control: the first chain of proofs/pingo-quantum.md, Table 2, at D = 2^64:", round(lg(control), 1))
assert round(lg(control), 1) == -58.2
print(f"   log2 at Q = 2^128, n = 2^{CAP}, one key (squares of roots). D | x1; x2 | rows; weights | x_sr | x_ext | bind; col | coins | all | with ML-KEM priced and the signer's tries | void from | search among challenges: DQ; 4DQ")
for d in (32, 64, 96):
    t, k = terms(two(128), two(d)), terms(two(128), two(d), kem=4 * two(d - 128))
    sq = lambda x: f"{lg(t[x]**2):.1f}"
    print(f"   2^{d} | {sq('x1')}; {sq('x2')} | {lg(t['rows']):.1f}; {lg(t['weights']):.1f} | {sq('sr')} | {sq('ext')} | {lg(t['bind']):.1f}; {lg(t['col']):.1f} | {lg(t['coins']):.1f} | "
          f"{up(lg(t['all']))} | {up(lg(k['all']))} | 2^{down(void(d))} | {d + 128 - SEARCH:.1f}; {d + 130 - SEARCH:.1f}")
print("   2^10 runs of key generation, D = 2^64:", up(lg(terms(two(128), two(64), keys=2**10)["all"])), "; n = 2^128:", up(lg(terms(two(128), two(64), n=two(128))["all"])),
      "; the part of honest calls in the rows, n 5^-96:", round(CAP + lg(shares[0]), 1))
print("   a guess of the corrupt set, log2 of the sum over j <= 12 of C(25, j):", round(log2(sum(comb(T, j) for j in range(F + 1))), 2))
first, linked, challenge = 182 + 2 + 2 + 3090 + 960, 64 + 2 + 64 + 10 * (288 + 13) + 20 + 1600 * 3 + 960, 64 + 768
UNITS = ceil(first / 64)
by_bytes = lg(terms(two(128), two(64), units=UNITS)["all"])
print(f"   by 64 bytes of input: a first call has {first:,} bytes in a proof and {linked:,} or more in a link, so {UNITS} units or more, at a share of 2^{lg(shares[0] / UNITS):.2f} for a unit; "
      f"a challenge has {challenge} bytes, {challenge // 64} units, 2^{-SEARCH - log2(challenge // 64):.2f}; all terms at Q = 2^128, D = 2^64: {up(by_bytes)}")
assert linked > first and shares[1] < shares[0] / UNITS < two(-228.9) and challenge == 13 * 64

print("4. The factor X. Row | control: 2^72 (Z - 1) | log2 X at w = 2^-39; 2^-63 | with no database, eps_far = 2^-94 | control: w at a level 0.03 lower")
entry, strong = json.load(open(os.path.join(HERE, "_pingo_dealt_quantum.json")))["designs"]
for r in (x for x in ROWS if "d" in x[10]):
    _cut.margin = lambda b: margin_of(r, b)
    row, cell = Row(r[7] / 1e4, r[4], r[3]), next(c for c in entry["cells"] if c["bits"] == r[11])
    cases = row.cases(r[8] / 100, r[9])
    x = [up(factor(cases, least_cap(cases, rule, aim))[0], 100) for rule, aim in ((heavy, 2.0**-39), (heavy, 2.0**-63), (stop, 2.0**-94))]
    z, lower = heavy(cases, 0), heavy(row.cases(r[8] / 100 - 0.03, r[9]), 0)
    print(f"   cells of {r[11]} bits | {z:.3f}, or {z / log(2):.2f} bit | {x[0]:.2f}; {x[1]:.2f} | {x[2]:.2f} | {lower:.2f}")
    assert abs(z - cell["z"]) < 6e-4 and abs(moment(cases, 1, 600) - z) < 1e-6 and lower > 2 * z and x == [cell[k] for k in ("x39", "x63", "x0")]

files = [os.path.join(margins.HERE, "_data", x + ".json") for x in ("yardstick", "short-keys", "rime-gyre", "hidden", "aggregates-seeds", "explored", "further")]
instances, designs = margins.load(files)
pricers = [margins.Pricer(instances, designs, margins.models()[k]) for k in ("q40", "q64")]


def pair(d, **over):
    got = [p.level(d, over) for p in pricers]
    return "; ".join(f"{g[0] - margins.yardstick(p, margins.is_strong(d)):+.1f}" for g, p in zip(got, pricers)), got[1][2]


base = next(d for d in designs if d["id"] == "pingo" and d["model"] == "QROM" and not margins.is_strong(d))
print("5. Margins at the depths 2^40 and 2^64. Control, Pingo on a ramp with a free database, a rare one and none:", [pair(base, **k)[0] for k in ({"db": 0}, {"rare": 1}, {})])
assert [pair(base, **k)[0] for k in ({"db": 0}, {"rare": 1}, {})] == ["+1.0; -0.2", "+0.8; -1.1", "-1.5; -2.7"]
print("   cells; rows | free database | in a circuit | rare branch | none | what binds at 2^64: free, rare and none | none, with the guess | all terms at Q = 2^128, D = 2^64, less the search 4DQ | a draw passes; 2^13 draws fail")
for cell, counts in ((entry["cells"][1], (96,)), (entry["cells"][0], (96, 98))):
    d = dict(entry, setting=cell)
    for rows in counts:
        got = [pair(d, rows=rows, **k) for k in ({"db": 0}, {"db": 1}, {"rare": 1}, {}, {"Ad": 1})]
        ok = ((46 * 2**24 + 1) / (48 * 2**24 + 1))**rows
        print(f"   {cell['bits']}; {rows} | {got[0][0]} | {got[1][0]} | {got[2][0]} | {got[3][0]} | {got[0][1]}; {got[2][1]}; {got[3][1]} | {got[4][0]} | "
              f"{up(lg(terms(two(128), two(64), rows)['all']) - (194 - SEARCH)):+.1f} | {ok:.4f}; 2^{2**13 * log2(1 - ok):.0f}")
d = dict(entry, setting=entry["cells"][0])
got = [pair(d, ch=log2(UNITS), **k) for k in ({"db": 0}, {"rare": 1}, {})]
print(f"   cells of 11 bits, 96 rows, a call for rows charged as {UNITS} calls; free, rare and none:", [g[0] for g in got], "; what binds at 2^64:", [g[1] for g in got])
print("   no database, the sums left out:", pair(d, ch=99)[0])
print("   2^10 runs of key generation, no database:", pair(d, G=10)[0], "; online error, log2:", [round(pricers[1].online(d, k), 1) for k in ({"db": 0}, {})])
d = dict(strong, setting=strong["cells"][0])
print("   strong form beside that of a stock key, no database, readings O, S and A:", [pair(d, rd=k)[0] for k in (0, 1, 2)], "; free database, O:", pair(d, db=0)[0])
print("   least count of rows with 5^-m under 2^-225.35:", next(k for k in range(200) if k * log2(5) > SEARCH),
      "; bytes more in the body of a proof at 98 rows:", 20 + ceil(98 * 30 / 8) - 360,
      "; listed values of a block at 96 and 98 rows, a = 1, 2, 4, 6:", [(listed(462, a), listed(464, a)) for a in (1, 2, 4, 6)], "; at a keeper:", [(listed(465, a), listed(467, a)) for a in (1, 2, 4, 6)])
tail = lambda rows: log2(rows * 2.0**-183 / (46 / 48)**rows + (1 - (46 / 48)**rows)**2**13 + 2.0**-232)
print("   honest rows fail, log2 for a proof, against the 2^-170 of the theorem: 96, 98 and (control) 102 rows", [round(tail(k), 2) for k in (96, 98, 102)])
assert tail(98) < -170 < tail(102)
print("   blocks of 136 bytes that one draw squeezes for its matrix: a proof", ceil((64 + 96 * 291) / 136), ", a link", ceil((64 + 96 * 128) / 136))
