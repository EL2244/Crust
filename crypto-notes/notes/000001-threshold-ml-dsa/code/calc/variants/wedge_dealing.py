"""Checks and numbers for proofs/wedge-dealing.md: Shamir sharings dealt on keys that groups of parties share.

Run:  python3 wedge_dealing.py

Section 1 builds the dealing as linear forms in the stream values, over prime fields, GF(16) and Galois rings. It tests the fit by
interpolation, and hiding as full rank with unit pivots, for every corrupt set. Section 2 holds the controls: cases that must leak or
must not fit, each leak beside a case in which the same test gives the other answer.
Section 3 checks that a plain MDS mix meets the same count with no Shamir points (n and t are the text's m and f). Section 4 prints keys and work among 25 parties.
Products take each receiver as one outside U (those in U take up to a quarter more), and leave out the matrix that draws outputs.
Lines with no mark are arithmetic, and test nothing.
"""
import importlib
import sys
from itertools import combinations
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "moulin"))
moulin = importlib.import_module("_majority_model")


class Ring:
    """Z_{p^l}[X]/(h) for a monic h that is irreducible modulo p."""
    def __init__(self, p, l, h):
        self.p, self.n, self.d, self.h, self.seen = p, p ** l, len(h) - 1, h, {}
        self.zero, self.one = (0,) * self.d, (1,) + (0,) * (self.d - 1)

    def add(self, a, b): return tuple((x + y) % self.n for x, y in zip(a, b))
    def sub(self, a, b): return tuple((x - y) % self.n for x, y in zip(a, b))
    def unit(self, a): return any(x % self.p for x in a)
    def points(self, count): return [tuple(i // self.p ** j % self.p for j in range(self.d)) for i in range(count)]

    def mul(self, a, b):
        if (a, b) not in self.seen:
            r = [0] * (2 * self.d - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    r[i + j] += x * y
            for i in range(2 * self.d - 2, self.d - 1, -1):
                for j in range(self.d):
                    r[i - self.d + j] -= r[i] * self.h[j]
            self.seen[a, b] = tuple(x % self.n for x in r[:self.d])
        return self.seen[a, b]

    def inv(self, a):
        e, r = (self.p ** self.d - 1) * (self.n // self.p) ** self.d - 1, self.one
        while e:
            r, a, e = self.mul(r, a) if e & 1 else r, self.mul(a, a), e >> 1
        return r


def rank(ring, rows):
    """The number of unit pivots."""
    rows, found = [list(r) for r in rows], 0
    for c in range(len(rows[0]) if rows else 0):
        at = next((i for i in range(found, len(rows)) if ring.unit(rows[i][c])), None)
        if at is not None:
            rows[found], rows[at] = rows[at], rows[found]
            scale = ring.inv(rows[found][c])
            rows[found] = [ring.mul(x, scale) for x in rows[found]]
            for i in range(found + 1, len(rows)):
                t = rows[i][c]
                if t != ring.zero:
                    rows[i] = [ring.sub(x, ring.mul(t, y)) for x, y in zip(rows[i], rows[found])]
            found += 1
    return found


def weights(ring, xs, x):
    out = []
    for a in xs:
        top = low = ring.one
        for b in xs:
            if b != a:
                top, low = ring.mul(top, ring.sub(x, b)), ring.mul(low, ring.sub(a, b))
        out.append(ring.mul(top, ring.inv(low)))
    return out


def deal(ring, m, e, a, slots, signs=True):
    """Points, list and slots as rows of coefficients on the values w_B."""
    s, places = m - e - 1, ring.points(m + slots)
    xs, neg = places[slots:], lambda v: ring.sub(ring.zero, v)
    col = {p: [ring.one if p == j else ring.zero for j in range(s)] for p in range(s)}
    rows = [weights(ring, xs[s:], xs[p]) for p in range(s)]
    col.update({p: [neg(rows[i][p - s]) for i in range(s)] for p in range(s, m)})
    memo = {(): {(): ring.one}}

    def wedge(group):
        if group not in memo:
            memo[group] = out = {}
            for J, c in wedge(group[1:]).items():
                for i in set(range(s)) - set(J):
                    K, t = tuple(sorted(J + (i,))), ring.mul(col[group[0]][i], c)
                    out[K] = ring.add(out.get(K, ring.zero), neg(t) if signs and K.index(i) % 2 else t)
        return memo[group]
    sets, polys, listed = (list(combinations(range(n), k)) for n, k in ((m, a), (s, a - 1), (s, a)))
    point = {p: {J: [ring.zero] * len(sets) for J in polys} for p in range(m)}
    for n, B in enumerate(sets):
        for at, p in enumerate(B):
            for J, c in wedge(B[:at] + B[at + 1:]).items():
                point[p][J][n] = neg(c) if signs and at % 2 else c
    D = {K: [wedge(B).get(K, ring.zero) for B in sets] for K in listed}
    for i in range(s):
        for J in (J for J in polys if i not in J):
            K = tuple(sorted(J + (i,)))
            step = ring.add if signs and K.index(i) % 2 else ring.sub
            point[i][J] = [step(x, y) for x, y in zip(point[i][J], D[K])]

    def value(J, x):
        out = [ring.zero] * len(sets)
        for c, r in zip(weights(ring, xs[:e + 1], x), range(e + 1)):
            out = [ring.add(t, ring.mul(c, u)) for t, u in zip(out, point[r][J])]
        return out
    fits = all(value(J, xs[p]) == point[p][J] for p in range(e + 1, m) for J in polys)
    return dict(sets=sets, polys=polys, D=list(D.values()), point=point, fits=fits, slots=[value(J, x) for J in polys for x in places[:slots]])


def unread(d, rows, C, missing=()):
    """The rows on the values that C does not read. The value of a set in missing has shown, or is absent."""
    keep = [n for n, B in enumerate(d["sets"]) if not set(B) & set(C) and B not in missing]
    return [[r[n] for n in keep] for r in rows]


def hidden(ring, d, m, e, C):
    """Are the list and e + 1 - |C| honest points of each polynomial uniform, given all values that C reads?"""
    honest = [p for p in range(m) if p not in C][:e + 1 - len(C)]
    rows = d["D"] + [d["point"][p][J] for p in honest for J in d["polys"]]
    return rank(ring, unread(d, rows, C)) == len(rows)


def unknown(ring, d, C, missing=()):
    """Over a field: the number of independent forms in the secrets that stay uniform, given the list and all values that C reads."""
    return rank(ring, unread(d, d["D"] + d["slots"], C, missing)) - rank(ring, unread(d, d["D"], C, missing))


def unknown_in_two(ring, d, C, B):
    """The same for two deals, in which the set B reads one value for both."""
    keep = [n for n, x in enumerate(d["sets"]) if not set(x) & set(C)]
    at, zeros = d["sets"].index(B), [ring.zero] * len(keep)
    first = lambda rows: [[r[n] for n in keep] + zeros for r in rows]
    second = lambda rows: [[r[n] if n == at else ring.zero for n in keep] + [ring.zero if n == at else r[n] for n in keep] for r in rows]
    lists = first(d["D"]) + second(d["D"])
    return rank(ring, lists + first(d["slots"]) + second(d["slots"])) - rank(ring, lists)


bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name)
    if not holds:
        bad.append(name)


RINGS = {"F_q": Ring(8380417, 1, [0, 1]), "GF(11)": Ring(11, 1, [0, 1]), "GF(16)": Ring(2, 1, [1, 1, 0, 0, 1]),
         "GR(16, 4)": Ring(2, 4, [1, 1, 0, 0, 1]), "GR(9, 2)": Ring(3, 2, [1, 0, 1])}
print("1. Fit, count and hiding, for every size of group and every corrupt set")
for name, ring in RINGS.items():
    for m, f, slots, e in ((6, 2, 1, 2), (7, 3, 1, 3), (8, 3, 1, 3), (7, 2, 2, 3), (7, 1, 1, 3)):
        if ring.p ** ring.d >= m + slots:
            s, good = m - e - 1, True
            for a in range(1, s + 2):
                d = deal(ring, m, e, a, slots)
                good &= d["fits"] and len(d["D"]) * a == (s - a + 1) * len(d["polys"])
                good &= all(hidden(ring, d, m, e, C) for C in combinations(range(m), f))
            check(f"{name}: {m} receivers, {f} corrupt, degree {e}, {slots} slot(s)", good)

print("\n2. Controls")
ring = RINGS["F_q"]
d = deal(ring, 8, 3, 2, 1)
left = lambda x, size: [unknown(ring, x, C) for C in combinations(range(8), size)]
check("four receivers at degree 3 learn all 4 secrets, in all 70 sets, and three learn nothing, in all 56", left(d, 4) == [0] * 70 and left(d, 3) == [4] * 56)
short = left(dict(d, D=d["D"][1:]), 4)
check(f"with one value of the list withheld, four receivers lack a form in the secrets in {70 - short.count(0)} sets", any(short))
check("with no signs the points do not fit modulo q", not deal(ring, 8, 3, 2, 1, signs=False)["fits"])
ring = RINGS["GF(16)"]
d = deal(ring, 8, 3, 3, 1)
left = lambda missing: [unknown(ring, d, C, missing) for C in combinations(range(3, 8), 3)]
check("with one key missing, all 10 corrupt sets that avoid it learn one form in the 6 secrets, and with all keys they learn nothing", left(((0, 1, 2),)) == [5] * 10 and left(()) == [6] * 10)
ring = RINGS["F_q"]
for a in (1, 2, 3, 4):
    d = deal(ring, 7, 3, a, 1)
    cases = lambda f: [(C, B) for C in combinations(range(7), f) for B in d["sets"] if not set(B) & set(C)]
    n = len(d["polys"])
    check(f"7 receivers, degree 3, a {a}: beside 3 corrupt, a value of an honest set that shows gives one form in the {n} secret(s), in all {len(cases(3))} cases, and beside 2 corrupt none",
          all(unknown(ring, d, C, (B,)) == n - 1 for C, B in cases(3)) and all(unknown(ring, d, C, (B,)) == n for C, B in cases(2)))
    check(f"   a value that serves two deals gives one form in their {2 * n} secrets, and beside 2 corrupt none",
          all(unknown_in_two(ring, d, C, B) == 2 * n - 1 for C, B in cases(3)) and all(unknown_in_two(ring, d, C, B) == 2 * n for C, B in cases(2)))
d, pairs = deal(ring, 4, 1, 2, 1), deal(ring, 4, 1, 1, 1)
check("4 receivers, degree 1: six keys give two lines for one listed value, and pair keys list two values for a line",
      [len(x[k]) for x in (d, pairs) for k in ("sets", "polys", "D")] == [6, 2, 1, 4, 1, 2] and d["fits"] and pairs["fits"])

print("\n3. A plain MDS mix of the message and all values meets (n - t)/a")
ring = RINGS["F_q"]
for n, t, a in ((5, 2, 2), (6, 2, 2), (6, 2, 3), (7, 3, 2)):
    sets, length, height = list(combinations(range(n), a)), comb(n - t - 1, a - 1), comb(n - t, a)
    mix = lambda step: [[(pow(x // step + 1, i, ring.n),) for x in range(len(sets) + length)] for i in range(height)]
    part = lambda rows, C, message: [[r[k] for k in range(len(r)) if (k >= len(sets) and message) or (k < len(sets) and not set(sets[k]) & set(C))] for r in rows]
    hides = lambda rows: all(rank(ring, part(rows, C, False)) == len(rows) for C in combinations(range(n), t))
    opens = lambda rows: all(rank(ring, x) == len(x[0]) for x in (part(rows, C, True) for C in combinations(range(n), t + 1)))
    check(f"n {n}, t {t}, a {a}: {height} rows hide and open {length} values, and a mix with each point twice does neither",
          hides(mix(1)) and opens(mix(1)) and not hides(mix(2)) and not opens(mix(2)))
    print(f"     rows per value {height / length:g}, (n - t)/a {(n - t) / a:g}; t receivers lack {comb(n - t, a)} values, so one more row cannot hide")

print("\n4. Among 25 parties with 12 corrupt, all dealing and 13 outputs drawn; keys of 32 bytes")
M, f, table = 25, 12, {}
for g in (2, 3, 5, 7, 13):
    m, a = M - 1, g - 1
    s = m - f - 1
    polys, keys = comb(s, a - 1), comb(M - 1, a)
    replace = lambda size, order: sum(s * comb(k - 2, order - 1) for k in range(s + 1, size + 1)) if order else 0
    products = (m * replace(m - 1, a - 1) + replace(m, a) + a * comb(m, a) + replace(m, a - 1)) / (polys * (M - f))
    table[g] = ((s - a + 1) / a, s - a + 1, keys, g * keys / (polys * (M - f)))
    print(f"   g {g}: listed {table[g][0]:g}, delivered {table[g][1]}, keys at a party {keys:,} ({keys * 32 / 1e6:.3g} MB), set-up sent {(keys * (g - 2) / g + 24) * 32 / 1e6:.2g} MB, sent for an output {table[g][0] / (M - f):.2f}, hashes of run keys {keys * 192 / 1e6:.2g} MB, "
          f"outputs in a deal {polys * (M - f):,}, stream values for an output {table[g][3]:.3g}" + f", products from {products if g < 13 else table[g][3]:.2g}" + ", one for each stream value" * (g == 13))
least, earlier = lambda n, t, a: (n - t) / a, lambda n, t, a: n * (t + 1) / (a + t) - t
print(f"   pair keys list {table[2][0]:g} values (the packed deal of Moulin prints 11); the bound (13 - g)/(g - 1) gives", ", ".join(f"{(M - f - g) / (g - 1):g}" for g in table))
print(f"   at n 24, t 12, a 6 a chosen value takes {least(24, 12, 6):g} listed values, the formula n(t + 1)/(a + t) - t gives {earlier(24, 12, 6):.1f}, and at t 6 the counts are {least(24, 6, 6):g} and {earlier(24, 6, 6):g}")
print(f"   one group of 18 and six pair keys list {least(18, 12, 6) + 6:g} values on {comb(18, 6) + 6:,} keys, and the MDS mix has {comb(24, 6) + comb(11, 5):,} columns")
print(f"   a dealer in an unpacked batch of 32 attempts of majority Moulin deals {sum(size for kind, size in moulin.plain_batch(f, M, 32) if kind.startswith('deal')) / 1e6:.1f} MB on pair keys")
sys.exit(1 if bad else 0)
