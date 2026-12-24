"""Cells from cosets of the subgroup of order 16 modulo 769: the set J, the mixture, the lift, the scale and the key switches.

Run: python3 cosets.py
It serves ideas/test-hidden/graupel-power-classes.md.
Controls: a lift with no terms in u^49 - u fails, and a cell of zero with one coset of J left out breaks the mixture.
One line prints the error of two fixed scales, that of the main form and that for units of four.
The last lines count key switches and depth. A sum of products of ciphertexts takes one switch, and a sum with public
weights takes none. The schedule on cosets runs in the clear on each residue, and fails with no term in u^48. The main
form's counts are read from the list of calls in code/graupel/fhe/vectors/circuit.txt. Noise is not followed here.
"""
import random
import re
from fractions import Fraction as F
from math import comb, log2
from pathlib import Path

P, g = 769, 11
P4 = P**4
index = {pow(g, i, P): i % 48 for i in range(P - 1)}
E = [x for x in index if index[x] == 0]
mu = [sum(index[(e - 1) % P] == j for e in E if e != 1) for j in range(48)]
S = [j for j in range(48) if mu[j]]
print("J =", S, "multiplicities", [mu[j] for j in S], "disjoint from J + 24:", not set(S) & {(j + 24) % 48 for j in S})
mass = {x: F(0) for x in range(P)}
for e in E:
    for e2 in E:
        mass[(e - e2) % P] += F(16, P) / 256
for x in index:
    mass[x] += F(16 - mu[index[x]], P) / 16
print("the mixture is uniform:", set(mass.values()) == {F(1, P)})
covered = lambda cell: all(x == 0 or index[x] in cell for x in ((e - e2) % P for e in E for e2 in E))
assert covered(S) and not covered(S[1:])

TABLES = (
    (43, 44, 66, 83, 83, 83, 84, 107, 108, 108, 109, 110, 110, 158, 171, 229),
    (25, 25, 25, 26, 26, 27, 27, 27, 27, 27, 27, 41, 46, 46, 54, 143),
    (41, 41, 42, 64, 65, 65, 66, 66, 66, 66, 66, 82, 107, 109, 126, 158),
    (18, 18, 18, 19, 19, 20, 20, 20, 22, 31, 32, 39, 39, 48, 48, 143),
)
free = [j for j in range(24) if j not in {s % 24 for s in S}]
value = lambda t, x: 0 if x == 0 or index[x] % 24 not in free else t[free.index(index[x] % 24)] * (1 if index[x] < 24 else -1)
moment = lambda t, k: F(sum(value(t, x) ** k for x in range(P)), P)
k2 = sum(moment(t, 2) for t in TABLES)
k4 = sum(moment(t, 4) - 3 * moment(t, 2) ** 2 for t in TABLES)
print(f"deviation of an entry {float(k2) ** 0.5:.2f}, excess kurtosis 2^{log2(abs(k4 / k2**2)):.1f}")

# The lift: the expansion in powers of u^49 - u, by long division at the 49 points.
root = pow(pow(g, P**3, P4), 16, P4)
points = [0] + [pow(root, j, P4) for j in range(48)]
times = lambda a, b: [sum(a[i] * b[k - i] for i in range(k + 1)) % P4 for k in range(4)]


def at(a, x):
    s = [0] * 4
    for c in reversed(a):
        s = times(s, [x, 1, 0, 0])
        s[0] = (s[0] + c) % P4
    return s


def through(ys):
    d, c = list(ys), [0] * 49
    for j in range(1, 49):
        for i in range(48, j - 1, -1):
            d[i] = (d[i] - d[i - 1]) * pow(points[i] - points[i - j], -1, P4) % P4
    for i in range(48, -1, -1):
        c = [(d[i] - c[0] * points[i]) % P4] + [(c[k - 1] - c[k] * points[i]) % P4 for k in range(1, 49)]
    return c


def inverse(v):
    out = [pow(v[0], -1, P4), 0, 0, 0]
    for k in range(1, 4):
        out[k] = -sum(v[j] * out[k - j] for j in range(1, k + 1)) * out[0] % P4
    return out


w = [0, P4 - 1] + [0] * 47 + [1]
five = lambda x: [sum(c * pow(x, n - k, P4) * comb(n, k) for n, c in enumerate(w) if n >= k) % P4 for k in range(1, 5)]
over, r, expansions = [inverse(five(x)) for x in points], random.Random(2), []
for t in TABLES:
    rest, a = [[value(t, 0 if i == 0 else pow(g, i - 1, P)) % P4, 0, 0, 0] for i in range(49)], []
    for _ in range(4):
        a.append(through([s[0] for s in rest]))
        rest = [times([(s[k] - n[k]) % P4 for k in (1, 2, 3)] + [0], o) for s, n, o in zip(rest, (at(a[-1], x) for x in points), over)]
    wrong = [0, 0]
    for x in range(P):
        y = (pow(x, 16, P) + P * r.randrange(P**3)) % P4
        terms = [at(c, y)[0] * pow(at(w, y)[0], i, P4) for i, c in enumerate(a)]
        wrong = [wrong[0] + ((sum(terms) - value(t, x)) % P4 != 0), wrong[1] + ((terms[0] - value(t, x)) % P4 != 0)]
    print("residues with a wrong value, with the lift and without:", wrong)
    assert wrong[0] == 0 and wrong[1] > 700
    expansions.append(a)

kappa = F(8380417 * 197256, P4)
error = lambda a, b, entries: log2(abs(F(2 * a * b, a + b) / (40 * kappa * entries) - 1))
print(f"error of the scale: main form 2^{error(17365 * 223, 31483 * 123, 20480):.1f}, units of four 2^{error(31229 * 62, 22514 * 86, 10240):.1f}")


class Run:
    """Values are pairs of a residue and its depth in products. Each sum of products counts one key switch."""

    def __init__(self, modulus):
        self.modulus, self.switches = modulus, 0

    def products(self, pairs, rest=(0, 0)):
        self.switches += 1
        return (sum(a[0] * b[0] for a, b in pairs) + rest[0]) % self.modulus, max(rest[1], 1 + max(max(a[1], b[1]) for a, b in pairs))

    def times(self, a, b):
        return self.products([(a, b)])

    def weighted(self, constant, weights, values):
        return (constant + sum(k * x[0] for k, x in zip(weights, values))) % self.modulus, max(x[1] for x in values)


def table_and_lift(run, u, a):
    """u a0 + w a1 + w^2 (u a2 + w a3) for w = u^49 - u and polynomials a_i of degree at most 24 in z = u^2."""
    z = [run.times(u, u)]
    z.append(run.times(z[0], z[0]))
    z += [run.times(z[1], x) for x in z]
    z += [run.times(z[3], x) for x in z]
    z16, u17 = run.times(z[7], z[7]), run.times(u, z[7])
    w = run.products([(u17, z16)], run.weighted(0, [-1], [u]))
    leaf = lambda k, at, last: run.weighted(k[at], k[at + 1 : at + 8] + [last], z)
    a = [run.products([(leaf(k, 8, 0), z[7]), (leaf(k, 16, k[24]), z16)], leaf(k, 0, 0)) for k in a]
    inner = run.products([(w, a[3]), (u, a[2])])
    return run.products([(run.times(w, w), inner), (w, a[1]), (u, a[0])])


counts = set()
for t, a in zip(TABLES, expansions):
    assert all(c == 0 for i in range(4) for c in a[i][i % 2 :: 2]), "a0 and a2 are odd in u, a1 and a3 even"
    in_z, wrong = [(a[i][1 - i % 2 :: 2] + [0])[:25] for i in range(4)], [0, 0]
    for x in range(P):
        low, high, u = Run(P), Run(P4), (x, 0)
        for _ in range(4):
            u = low.times(u, u)
        lifted = (u[0] + P * r.randrange(P**3), 0)
        out = table_and_lift(high, lifted, in_z)
        counts.add((low.switches, u[1], high.switches, out[1]))
        cut = table_and_lift(Run(P4), lifted, [k[:24] + [0] for k in in_z])
        wrong = [wrong[0] + (out[0] != value(t, x) % P4), wrong[1] + (cut[0] != value(t, x) % P4)]
    print("residues with a wrong value, by the schedule and with no term in u^48:", wrong)
    assert wrong[0] == 0 and wrong[1] > 500
[(power, power_depth, lift, lift_depth)] = counts
print(f"cosets: the power x^16 takes {power} key switches at depth {power_depth}, table and lift {lift} at depth {lift_depth};"
      f" {power + lift} at depth {power_depth + lift_depth} in all")

calls = {}
for line in (Path(__file__).resolve().parents[2] / "graupel/fhe/vectors/circuit.txt").open():
    if m := re.match(r"(\d+) (\w+) (.*) lvl=(\d+) ", line):
        named = " ".join(re.findall(r"\b(?:in|rest)=(\S+)", m[3]))
        calls[int(m[1])] = m[2], [int(x) for x in re.findall(r"\d+", named)], int(m[4])


def after(start):
    """Key switches and depth of the calls that read this wire alone, up to the next change of the plaintext modulus."""
    depth, switches = {start: 0}, 0
    for wire, (kind, inputs, _) in calls.items():
        if wire > start and kind != "widen" and inputs and all(x in depth for x in inputs):
            depth[wire] = max(depth[x] for x in inputs) + (kind == "mulsum")
            switches += kind in ("mulsum", "apply", "shift")
    return depth, switches


residues = [wire for wire, (kind, _, level) in calls.items() if kind == "rescale" and level == 28]
main = set()
for wire in (wire for wire, (kind, _, level) in calls.items() if kind == "widen" and level == 18):
    [(arc, arc_switches)] = [x for x in map(after, residues) if calls[wire][1][0] in x[0]]
    lifted, lift_switches = after(wire)
    main.add((arc_switches, max(arc.values()), lift_switches, max(lifted.values())))
[(arc, arc_depth, lift, lift_depth)] = main
print(f"main form, each of six look-ups: the arc takes {arc} key switches at depth {arc_depth}, the lift {lift} at depth {lift_depth};"
      f" {arc + lift} at depth {arc_depth + lift_depth} in all")
