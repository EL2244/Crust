"""Work of the other forms of Graupel's lock: unstructured matrices, the paired lock and the checked form.

Run: python3 lock_work.py
Counts are exact for the steps named. Times are for one thread. Steps on limbs take the unit costs of acyclic_costs.py, at a quarter in the
small ring. Keccak and the values of a matrix take the rates set below, for a Xeon at 2.8 GHz with one lane of Keccak.
The engine runs calls on shares in portable code, so a second figure takes portable rates for these steps and for Keccak.
Controls: the table's bytes and largest modulus (928.6 bits), the 905 switches and modelled seconds of a block, and a sampled rounding against its formula.
"""
from cmath import exp
from functools import lru_cache
from itertools import count as numbers
from math import log, log2, pi, sqrt

import numpy as np
from sympy import isprime

import _acyclic_counts as counts
from _acyclic_base import DERIVED, SHAPES, last_lines, lines
from _acyclic_clear import read as parse
from _acyclic_program import N, SUB, Program

P, q = 769, Program().q
UNIT = dict(forth=88.5, back=117.4, convert=23.0, key=24.5, limb=38.0, embed=648, divisions=392, cuts=620)  # microseconds in the large ring
PERMUTATION, VALUE = 0.41, 0.011  # microseconds
PLAIN = dict(permutation=0.52, value=0.0146, small=240, short=2.4, limb=19)  # microseconds in portable code; transforms in the small ring and in degree 256
READ = 2 * 1024 / P  # bytes of the stream for one value below P

print("unstructured matrices, one attempt")
for name, n, places in (("dimension 960", 960, {17: 86, 128: 128}), ("the generator's row", 767, {17: 128, 128: 256})):
    for t, c in places.items():
        v = 5 * n * c * t
        print(f"  {name}, {t} signers: {v / 1e6:.1f} M values, {v * READ / 1e6:.0f} MB of cSHAKE256, {6 * v / 1e6:.0f} M products by residues, {v * VALUE / 1e6:.2f} s, portable {v * PLAIN['value'] / 1e6:.2f} s")

print("the paired lock, beside the specified lock, one attempt")
cost = lambda **n: sum(UNIT[k] * x for k, x in n.items()) * SUB / N / 1e3
cut = cost(cuts=1, back=6, forth=10, convert=30)                      # one half into two digits, on six primes and two special ones
product = cost(key=64, divisions=1, back=4, forth=12, convert=24)     # four digits times a row's two halves, and the division
share = cost(limb=6, back=12)                                         # the share, and the second half by coefficient
digest = 322560 / 72 * PERMUTATION / 1e3                              # SHA3-512 of that half
second_list = cost(limb=16 * 2 * 6)
cuts = (8 + 1 + 2 * 2) - (2 + 2)   # eight first halves with their own constants, one second half up to sign, two verdicts; now two ciphertexts
for t, rows in ((17, 6), (128, 64)):
    matrix = rows * (4 * 256 * READ / 136 * PERMUTATION + 6 * (4 * (UNIT["forth"] + UNIT["limb"]) + UNIT["back"]) * 256 / N) / 1e3
    whole = cuts * cut + second_list + 5 * (product + share + digest + matrix)
    print(f"  {t} signers, ms: {cuts} cuts {cuts * cut:.1f}, second list {second_list:.1f}, five products {5 * product:.1f}, shares {5 * share:.1f},"
          f" digests {5 * digest:.1f}, matrices {5 * matrix:.1f}; in all {whole:.0f}")
    share2 = cost(back=6) + 6 * (PLAIN["limb"] + PLAIN["small"] + 4 * PLAIN["short"]) / 1e3   # with the four columns' transforms
    digest2 = digest * PLAIN["permutation"] / PERMUTATION
    matrix2 = rows * (4 * 256 * READ / 136 * PLAIN["permutation"] + 6 * (5 * PLAIN["short"] + 4 * PLAIN["limb"] / 60)) / 1e3
    print(f"    portable: shares {5 * share2:.1f}, digests {5 * digest2:.1f}, matrices {5 * matrix2:.1f};"
          f" in all {cuts * cut + second_list + 5 * (product + share2 + digest2 + matrix2):.0f}")
print(f"  20 rows {20 * SUB * (168 + 60) / 8e6:.1f} MB; 9,600 values of 10 bits {9600 * 10 / 8e3:.0f} kB; ten hybrids for five {log2(10 / 5):.0f} bit")

print("the checked form: key switches of a block")
block, split = (counts.total(x)["switches"] for x in counts.cycle())
assert (block, split) == (905, 33)
unsplit = 1 + 7 + 1 + 1   # invert-zeta5, a sweep, Frobenius and X^257
come = 7 * 2 * 9, 7 * 4, (7 * 6 + 7 + 1) // 2
print(f"  added {come[0]} + {come[1]} + {come[2]} = {sum(come)}; eight splits of {split} become sums of {unsplit}, which removes {8 * (split - unsplit)} of {block}")

print("the checked form: noise")
z = [exp(2j * pi * a / 5) for a in (1, 2)]
pi4 = max(abs(529061 * (x + x**4) + 806786 * (x**2 + x**3)) for x in z)
peak = sqrt(N / 12 * (log(N / 4) + 0.577))   # the largest embedding of a rounding, in the mean, where pi is larger
r = np.random.default_rng(1).uniform(-0.5, 0.5, (8, 4, 6, 10, 256))
root = lambda m, rows, cols: np.exp(2j * pi * np.outer(rows, cols) / m)
seen = np.einsum("kabct,a,bx,cy->kxyt", r, root(5, [1], range(1, 5))[0], root(7, range(1, 7), range(1, 7)), root(11, range(1, 11), range(1, 11)))
seen = np.abs(seen @ root(512, range(256), range(1, 512, 2))).max(axis=(1, 2, 3)).mean()
assert abs(seen / peak - 1) < 0.03 < abs(seen / sqrt(N / 12) - 1)
floor = log2(pi4 * peak * (1 + 643.8))
dual = lambda m: sum(abs(exp(2j * pi * k / m) - 1) for k in range(1, m)) / m
read, pack = log2(dual(7) * dual(11)), [abs(1 - x**2 - 2 * x**3 + 2 * x**4) for x in z]
# The fold sums four embeddings of zeta5, two for each value of pi: the error lies evenly on the two values, or wholly where pi is larger.
pack = sum(pack), 2 * pack[0]
print(f"  a key after a drop 2^{floor:.1f} (rounding {peak:.0f}, sampled {seen:.0f}); one component {read:.2f} bit; packing {log2(pack[0]):.1f} to {log2(pack[1]):.1f} bits")
nats = lambda e: 12 + 60 + log2(43) + 2 * (8 + 4 * log2(P) + e) - 2   # as in security/generator-lock-budget.py
grown = [-101.492 + floor + read + log2(x) for x in pack]
print("  2^-5 nat, an error of 2^-86.6, takes a prime of %.1f to %.1f bits" % tuple(g + 86.56 for g in grown))
for b in (25, 26, 28):
    print(f"  a prime of {b} bits: error 2^{grown[0] - b:.1f} to 2^{grown[1] - b:.1f}, ln F_1 2^{nats(grown[0] - b):.1f} to 2^{nats(grown[1] - b):.1f}")

print(f"  this charges all 43 values the error of the 21 on v; with the others at a seventh of it, ln F_1 falls by {log2(43 / (21 + 22 / 49)):.1f} bit")

print("the checked form: keys")
lg, size = [log2(x) for x in q], lambda primes: sum(x.bit_length() for x in primes) * N / 8e6
assert round(sum(lg[:34]), 1) == 928.6
dealt = {k: SHAPES[k][1:] for k in SHAPES if k not in {d[0] for d in DERIVED}}
for b in (26, 28):
    new = next(x for x in range(2**b // 197120 * 197120 + 1, 1, -197120) if isprime(x) and x not in q)
    chain = q[:6] + [new] + q[6:29]

    @lru_cache(None)
    def digit(i, k, top):
        """The least largest digit, in bits, over cuts of chain[i:top] into k digits."""
        part = lambda a, c: sum(log2(x) for x in chain[a:c])
        return part(i, top) if k == 1 else min(max(part(i, j), digit(j, k - 1, top)) for j in range(i + 1, top - k + 2))

    old = now = 0
    moved = []
    for level, special, starts in dealt.values():
        old += len(starts) * size(q[:level] + q[29:29 + special])
        top, s = level + (level > 6), special - (level == 29)
        room = sum(lg[29:29 + special]) - max(sum(lg[a:c]) for a, c in zip(starts, [*starts[1:], level]))
        k = next(k for k in range(len(starts), top + 1) if digit(0, k, top) + room <= sum(lg[29:29 + s]) + 1e-9)
        now += k * size(chain[:top] + q[29:29 + s])
        moved.append(f"{len(starts)} to {k}")
    print(f"  prime {new} ({log2(new):.1f} bits): largest modulus {sum(lg[:34]) + log2(new):.1f} with five special primes, {sum(lg[:33]) + log2(new):.1f} with four ({sum(lg[29:33]):.1f} bits);"
          f" largest digit {digit(0, 7, 30):.1f} in seven, {digit(0, 8, 30):.1f} in eight")
    print(f"    digits that keep each key's room under its special primes: {', '.join(moved)}; keys {old:.0f} to {now:.0f} MB, {now / old - 1:+.0%}")
    small = 32 / 1e6 + size(q[:6])   # the seed, and four rows in the small ring
    table = small + 5 * size(q[:6] + q[29:31]) + old + 3 * size(q[:29]) + 5 * size(q[:8]) + size(q[:6]), small + now + 3 * size(chain) + 6 * size(chain[:9])
    assert round(table[0] * 1e6) == 268738592
    print(f"    the table, with no lock rows and Gamma as a conjugate row: {table[0]:.0f} to {table[1]:.0f} MB, {table[1] / table[0] - 1:+.0%}")

print("the checked form: time of a block, with the last prime above")
bits = lambda a, c: sum(log2(x) for x in chain[a:c])
SWITCHING, REST = ("mulsum", "apply", "shift", "mixsum"), 6.04   # the other calls took 6.04 s (acyclic_costs.py) and scale with their counts
model = lambda w, on: sum(n[x] * UNIT[x] for (op, _), n in w.items() if (op in SWITCHING) == on for x in UNIT) / 1e6
base = counts.cycle()[0]
seconds = lambda w: model(w, True) + REST * model(w, False) / model(base, False)
assert round(seconds(base), 1) == 32.7


def starts_of(k, top):
    """Digits filled from below up to the least largest size."""
    out = [0]
    for j in range(1, top):
        if bits(out[-1], j + 1) > digit(0, k, top) + 1e-9:
            out.append(j)
    return tuple(out)


for what, keep in (("only the top keys keep their room, the others their count of digits", False), ("each key keeps its room", True)):
    shape = {}
    for name, (_, level, special, starts) in SHAPES.items():
        top, s = level + (level > 6), special - (level == 29)
        room = sum(lg[29:29 + special]) - max(sum(lg[a:c]) for a, c in zip(starts, [*starts[1:], level]))
        k = next(k for k in range(len(starts), top + 1) if digit(0, k, top) + room <= sum(lg[29:29 + s]) + 1e-9)
        shape[name] = starts_of(k if keep or level == 29 else len(starts), top), s

    def used(key, l, d):   # special primes that a switch takes, by the rule of _acyclic_base.count
        cut_at = [a for a in shape[key][0] if a < l] + [l]
        return sum(bits(l - d, l) + sum(lg[29:29 + i]) < 16 + max(bits(a, c) for a, c in zip(cut_at, cut_at[1:])) for i in range(shape[key][1]))

    calls, wire = [], numbers(10**6)

    def put(op, l, key=None, d=0, n=1, on=None):   # l is the level before the drop
        c = {"op": op, "lvl": l - d, "drop": d, "part": "last", "sp": 0, "in": on or ",".join(str(next(wire)) for _ in range(n))}
        calls.append(c | ({"key": key, "sp": used(key, l, d)} if key else {}))

    def plus(l, *keys):
        on = str(next(wire))
        for k in keys:
            put("apply", l, k, on=on), put("lin", l, n=2)

    for c in parse("\n".join(lines()))[1]:
        if c.get("key") == "ks1":
            put("rescale", 7, d=1), calls.append(c)
            continue
        l, d = int(c["lvl"]) + 1, int(c.get("drop", 0))
        key = c["key"] if c["op"] in ("apply", "mulsum") else "gol1" if c["op"] in ("shift", "mixsum") else None
        calls.append(c | {"lvl": l, "sp": used(key, l + d, d) if key else 0})
    for _ in range(14):   # keys
        put("lin", 10, n=3), [plus(10, "rs%d" % i) for i in range(9)], put("rescale", 10, d=3)
    for _ in range(8):    # sums over 120 maps
        plus(7, "rs8"), plus(7, "gol1", "gol2", "gol3", "gol4"), plus(7, "gol5"), plus(7, "z2", "z4"), put("apply", 7, "frob"), plus(7, "rs6")
    heads = [w for x in last_lines()[last_lines().index("list heads"):] for w in x.split() if w.startswith("key=") and w != "key=ks1"]
    [plus(7, w[4:]) for w in heads]
    [put("mulsum", 7, "rk_mid", 1, on="0*1") for _ in range(28)]
    [put("rescale", 7, d=1) for _ in range(14 + 8)]
    [(put("root", 6), put("root", 6), put("lin", 6, n=2), put("apply", 6, "ks1"), put("fold", 6), put("fold", 6)) for _ in range(25)]
    w = counts.tally(calls, shape.get)
    print(f"  {what}: {counts.total(w)['switches']} switches, {seconds(base):.1f} to {seconds(w):.1f} s, {seconds(w) / seconds(base) - 1:+.0%}")
