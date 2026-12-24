"""Numbers in proofs/pingo-quantum-database.md: the factor X that replaces the tilt, the levels, a toy for falls and the terms in queries.

Run: python3 pingo_quantum_cut.py   (a few minutes)
"""
from fractions import Fraction as Fr
from itertools import permutations, product
from math import exp, expm1, factorial, pi, sqrt

from _adaptive import F, ROWS, slack
from _cut import *
from _pingo import at_rounds, other, schedules

up = lambda x, k=10: ceil(k * x - 1e-9) / k
PRINTED = [0.245, 0.127, 0.131, 0.162, 0.190, 0.155, 0.225, 0.146, 0.194, 0.196, 0.224, 0.242, 0.218, 0.207, 0.196, 0.261]
FALLS = [0.328, 0.159, 0.165, 0.198, 0.213, 0.200, 0.432, 0.197, 0.277, 0.272, 0.224, 0.258, 0.218, 0.207, 0.230, 0.277]
PASS = dict(zip(ROWS, (0.972, 0.972, 0.972, 0.972, 0.960, 0.972, 0.960, 0.964, 0.948, 0.933, 0.941, 0.958, 0.949, 0.940, 0.921, 0.862)))
LOAD = {"planes 5 5 3": 2 / 3, "planes 5 7 3": 3 / 5, "planes 5 9 3": 3 / 5}
rows = {name: Row(b, int(name.split()[3]), F[int(name.split()[1])]) for name, (b, *_) in ROWS.items()}

print("0. Controls: at order 1 and with no cap, Q_a m_1 and the weight w give the printed Q_a (Z - 1) and Q_a (Z' - 1); a level 0.03 lower must not")
for (name, (b, top, n, *_)), z, z2 in zip(ROWS.items(), PRINTED, FALLS):
    plain, late = rows[name].cases(top, n), rows[name].cases(top, n, slack(b), True, True)
    got = moment(plain, 1, 600), heavy(plain, 0), moment(late, 1, 600), moment(rows[name].cases(top - 0.03, n), 1, 600)
    assert abs(got[0] - z) < 6e-4 and abs(got[1] - z) < 6e-4 and abs(got[2] - z2) < 6e-4 and got[3] > 2 * z, (name, got)
print("   all 16 rows agree within 0.0006, and the lower level gives more than twice the figure")


def premises(level, chain):
    """What Theorem C and Lemma 9 (c) ask of a level and a chain."""
    v0, v1 = ceil(level / STEP), ceil((level + WINDOW) / STEP)
    word = 256 * round(((v0 + v1) / 2 + 4096 - 128) / 256)
    return (chain <= 21 and word < 8192 and min(word - (v1 - 1), v0 + 8192 - (word + 255)) * STEP > 7.3
            and chain * log(2) + 7.3 < (8192 + v0) * STEP and 8192 * STEP - 7.3 > v1 * STEP)


assert premises(2.02, 15) and not premises(2.02, 22) and not premises(9.0, 15)


def without(name, top, n, falls):
    cases = rows[name].cases(top, n, slack(ROWS[name][0]) if falls else 0, falls)
    return factor(cases, least_cap(cases, stop, 2.0**-94))[0]


def raised(name, falls, aim=1.0):
    """The least level, in steps of 0.01, and then the least chain at which log2 X is at most 'aim' with no database."""
    top, n = ROWS[name][1:3]
    lo, hi = 0, 150
    while lo < hi:
        mid = (lo + hi) // 2
        lo, hi = (lo, mid) if without(name, top + mid / 100, n + 6, falls) <= aim else (mid + 1, hi)
    level = round(top + lo / 100, 2)
    chain = next(k for k in range(n, n + 7) if without(name, level, k, falls) <= aim)
    assert lo < 150 and premises(level, chain)
    t, a = int(name.split()[1]), int(name.split()[3])
    pts = schedules(t, F[t], a, level, PASS[name], chain, LOAD.get(name))
    return f"{level:.2f}, {chain}, {exp(level) / -expm1(-WINDOW) / PASS[name]:.1f}, {at_rounds(pts, 5):.1f}; {other(pts, 5, 3):.0f}"


print("1. Static, printed level. Row | tilt in bits | log2 of the cap and of X at w = 2^-39; 2^-63 | the same with no database (eps_far = 2^-94) | log2 X at errors of 2^-64 | one bit: level, chain, attempts, kB")
for (name, (b, top, n, *_)), z in zip(ROWS.items(), PRINTED):
    cases, cells = rows[name].cases(top, n), []
    for rule, aim, bits in ((heavy, 2.0**-39, 94), (heavy, 2.0**-63, 94), (stop, 2.0**-94, 94), (stop, 2.0**-65, 65)):
        cap = least_cap(cases, rule, aim)
        cells.append((up(cap / log(2), 100), up(factor(cases, cap, bits)[0], 100)))
    print(f"   {name} | {z / log(2):.2f} | {cells[0]}; {cells[1]} | {cells[2]} | {cells[3][1]} | {raised(name, False)}", flush=True)
print("2. Under falls, no database. Row | Q_a m'_1 | log2 X at the printed level; 0.1 and 0.2 higher, with one more bit of chain | one bit: level, chain, attempts, kB (without the added rules)")
for name, (b, top, n, *_) in ROWS.items():
    one = moment(rows[name].cases(top, n, slack(b), True), 1, 600)
    assert premises(top + 0.1, n + 1) and premises(top + 0.2, n + 1)
    more = [up(without(name, top + x, n + (x > 0), True), 100) for x in (0, 0.1, 0.2)]
    print(f"   {name} | {one:.2f} | {more[0]}; {more[1]}; {more[2]} | {raised(name, True)}", flush=True)

print("3. Toy for Lemma 2: four signers, scores -1, 0, 1, a coin of ratio 1/2 on three values, two kinds of secret, up to three falls, exact masses")
SCORE, TILT = (-1, 0, 1), (Fr(1, 5), Fr(2, 5), Fr(2, 5))
NONCE = {0: Fr(1, 4), 1: Fr(1, 2), 2: Fr(1, 4)}
ONE = {(0, -1): Fr(3, 20), (0, 0): Fr(1, 10), (1, -1): Fr(1, 20), (1, 0): Fr(1, 4), (1, 1): Fr(1, 5), (2, 0): Fr(1, 20), (2, 1): Fr(1, 5)}
FREE = (ONE, {(2 - z, n): p for (z, n), p in ONE.items()})  # the pair of a nonce and its score under the weight, for each kind of secret
assert all(sum(p for (z, _), p in x.items() if z == y) == NONCE[y] for x in FREE for y in NONCE)
assert all(sum(p for (_, n), p in x.items() if n == m) == w for x in FREE for m, w in zip(SCORE, TILT))


def inside(h, v):  # 1 / r_h(v)
    return sum(Fr(1) if h == 0 and 0 <= v < 3 else 0 for _ in [0]) if h == 0 else sum(w * inside(h - 1, v - n) for n, w in zip(SCORE, TILT))


def total(h):  # the masses of a sum of h nonces
    out = {0: Fr(1)}
    for _ in range(h):
        new = {}
        for a, p in out.items():
            for z, w in NONCE.items():
                new[a + z] = new.get(a + z, 0) + p * w
        out = new
    return out


def toy(rule):
    """The largest ratio of real to simulated mass off a release, whether it is ever below 1, and the largest over the largest r at a release."""
    off, under, on, bad = Fr(0), False, Fr(0), False
    for kinds, v in product(((0, 1, 0, 1), (0, 0, 1, 1), (1, 0, 0, 0)), range(-3, 6)):
        if inside(4, v) == 0:
            continue
        def walk(k, left, free, keep, kept, lost, top):
            # free: product of free masses; kept[Z]: simulated mass, not spoiled, with the sum Z still hidden; lost: spoiled mass
            nonlocal off, under, on, bad
            h, w = 4 - k, inside(4 - k, left) / inside(4, v)
            real, sim = free * w, sum(kept.values()) + lost
            if real:
                off, under = max(off, real / sim if sim else Fr(10**9)), under or real < sim
                for zs in total(h):
                    mass = free / inside(4, v) * sum(np.prod([FREE[kinds[j]].get(x, 0) for j, x in zip(range(k, 4), xs)])
                                                     for xs in product(FREE[0].keys() | FREE[1].keys(), repeat=h)
                                                     if sum(x[0] for x in xs) == zs and 0 <= left - sum(x[1] for x in xs) < 3)
                    if mass:
                        on = max(on, mass / kept[zs] / top if kept.get(zs) else Fr(10**9))
            if k == 3 or not real:
                return
            ws = {n: inside(h - 1, left - n) / inside(4, v) for n in SCORE}
            nxt = {n: {"min": min(keep, ws[n]), "last": min(1, ws[n]), "none": Fr(1), "law": min(keep, ws[n])}[rule] for n in SCORE}
            bad |= any(a > keep for a in nxt.values())
            rest, gone = total(h - 1), Fr(0)
            step = {x: {zs - x[0]: m * p * rest.get(zs - x[0], 0) / total(h)[zs] for zs, m in kept.items()} for x, p in FREE[kinds[k]].items()}
            gone = lost + sum(m * (1 - nxt[x[1]] / keep) for x, d in step.items() for m in d.values())
            spare = {n: (ws[n] if rule == "law" else ws[n] - nxt[n]) for n in SCORE}
            norm = sum(t * spare[n] for n, t in zip(SCORE, TILT))
            for x, p in FREE[kinds[k]].items():
                more = gone * p * spare[x[1]] / norm if norm > 0 else 0
                rho = 1 / inside(h - 1, left - x[1]) if ws[x[1]] else Fr(1)
                walk(k + 1, left - x[1], free * p, nxt[x[1]] or Fr(1), {zs: m * nxt[x[1]] / keep for zs, m in step[x].items() if m}, more, max(top, rho))
        walk(0, v, Fr(1), Fr(1), total(4), Fr(0), 1 / inside(4, v))
    return float(off), under, float(on), bad


for rule, what in (("min", "the sampler"), ("last", "control, a_i = min(1, b_i)"), ("none", "control, no spoiling"), ("law", "control, spoiled draws from the real law")):
    got = toy(rule)
    print(f"   {what}: ratio off a release {got[0]:.3f}, below 1 somewhere {got[1]}; at a release over the largest r {got[2]:.3f}; a chance above 1 {got[3]}")
    assert (got[0] == 1 and not got[1] and got[2] <= 1 and not got[3]) == (rule == "min")

print("4. Terms in queries at 17 of 25, Q = 2^128, n = 2^104, squares in log2. D | x_pad; x_sr | x_id | extraction in ST+ | binding in ST+ | leading terms 261 u")
for d in (32, 64, 96):
    q, n, f, dq = 2.0**128, 2.0**104, 8, 2.0**(128 + d)
    lg = lambda x: 2 * log2(x) - 512
    pad, sr = lg(2 * pi * sqrt(3 * q) * (sqrt(dq) + n)), lg(2 * pi * sqrt(6 * f * q) * (2 * sqrt(f * dq) + f * n))
    bind = lg((pi * sqrt(2 * dq) + 2 * sqrt(2) * n) * sqrt(q))
    print(f"   2^{d} | {pad:.0f}; {sr:.0f} | {lg(2 * sqrt(q)):.0f} | {lg(8 * q * sqrt(f)):.0f} | {bind:.0f} | {log2(261) + d - 128:.0f}")
    assert round(pad) == {32: -169, 64: -169, 96: -153}[d] and sr < log2(261) + d - 128 - 70  # the first is the figure of pingo-quantum.md
print("5. Bits that a database at weight w adds, log2(1 + w c): c = 2^34.8 at w = 2^-39, c = 2^58.8 at 2^-63; control w = 1:",
      [round(log2(1 + 2.0**(r - h)), 2) for r, h in ((34.8, 39), (58.8, 63), (34.8, 0), (58.8, 0))])
print("6. A collision of g on coins of 64 bytes at one of 25 places, log2: g of 2,048 bits", round(log2(25) + 1023 - 2048), "; control, 1,024 bits", round(log2(25) + 1023 - 1024))
