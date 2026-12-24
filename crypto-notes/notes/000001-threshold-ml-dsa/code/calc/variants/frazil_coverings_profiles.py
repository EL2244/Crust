"""The eight profiles of specs/moulin-on-coverings.md, its two coverings and its families for signers, against the conditions of proofs/frazil-coverings-as-specified.md, and two plays among nine with a rule dropped.

Run:  python3 frazil_coverings_profiles.py      (under a minute)
"""
import random
import re
import sys
from itertools import combinations
from math import comb, prod
from pathlib import Path

from mpmath import ceil, mp, mpf, sqrt

mp.dps = 80
Q = 8380417
P = 60392640 * Q + 1
ROWS = {"3": (17, 8, "9.13", 128), "2": (18, 8, "9.12", 16), "2s": (17, "6.8", "9.14", 32)}  # n, v_2, level over B, G
bad = []


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def members(s):
    return [i for i in range(s.bit_length()) if s >> i & 1]


def sets(n, k):
    return sorted(sum(1 << i for i in c) for c in combinations(range(n), k))


def lowest(s, count):
    return sum(1 << i for i in members(s)[:count])


def uncovered(n, f, family):
    """The sets of f holders in no member, by a count over the subsets of each member."""
    seen = set()
    for v in family:
        seen.update(sum(1 << i for i in c) for c in combinations(members(v), f))
    return comb(n, f) - len(seen)


def plane():
    point = lambda x, y: 1 << (3 * x + y)
    lines = {sum(point((x + t * a) % 3, (y + t * b) % 3) for t in range(3)) for x in range(3) for y in range(3) for a, b in ((0, 1), (1, 0), (1, 1), (1, 2))}
    return sorted(lines)


def orbits(base):
    inv = lambda x: pow(x, -1, 23)
    maps = [[(x + 1) % 23 for x in range(23)] + [23, 24], [2 * x % 23 for x in range(23)] + [23, 24], [23] + [-inv(x) % 23 for x in range(1, 23)] + [0, 24]]
    seen, stack = set(base), list(base)
    while stack:
        s = stack.pop()
        for m in maps:
            t = sum(1 << m[i] for i in members(s))
            if t not in seen:
                seen.add(t)
                stack.append(t)
    return sorted(seen)


class Cover:
    """For each set of signers, the sets of helpers that lie with it in a member, as bits of one number."""

    def __init__(self, n, t):
        self.t, self.h = t, n - t
        self.below = [sum(1 << b for b in range(1 << self.h) if b & ~a == 0) for a in range(1 << self.h)]
        self.cover = [0] * (1 << t)

    def close(self, family):
        for v in family:
            self.cover[v & (1 << self.t) - 1] |= self.below[v >> self.t]
        for i in range(self.t):
            for a in range(1 << self.t):
                if a >> i & 1:
                    self.cover[a ^ 1 << i] |= self.cover[a]

    def add(self, v):
        low, a = v & (1 << self.t) - 1, v & (1 << self.t) - 1
        while True:
            self.cover[a] |= self.below[v >> self.t]
            if a == 0:
                return
            a = (a - 1) & low

    def has(self, s):
        return self.cover[s & (1 << self.t) - 1] >> (s >> self.t) & 1


def for_signers(n, f, d, t):
    """The rule of section 1, on ranks: pairs of a member V and its set V_S."""
    size, low, mask = min(n - 1 - d, 2 * d), (1 << t) - 1, (1 << 64) - 1
    helpers, out = sets(n - t, min(size - f, n - t)), []
    for a in sets(t, f):
        x = (a + 1) * 0x9E3779B97F4A7C15 & mask
        y = (x ^ x >> 32) * 0xD6E8FEB86659FD93 & mask
        out.append(a | helpers[(y >> 32) % len(helpers)] << t)
    cover, high = Cover(n, t), (1 << n) - 1 - low
    cover.close(out)
    for a in sets(n, f):
        if not cover.has(a):
            v = a | lowest(high & ~a, size - f)
            v |= lowest(low & ~v, min(size - v.bit_count(), f - (v & low).bit_count()))
            out.append(v)
            cover.add(v)
    return sorted((v, v & low | lowest(low & ~v, f - (v & low).bit_count())) for v in out)


def level(row, n0, m0):
    n, v2, times, _ = ROWS[row]
    if row == "3":
        margin = mpf("10.9") * sqrt(n0) / 2 ** 22 + mpf(25 * (n0 + 1)) / P
    else:
        margin = mpf("10.9") * sqrt(n0 * (mpf(2) ** -44 + mpf(7450) / m0 ** 2)) + mpf(448) / m0
    return int(ceil((mpf(times) * 3140 * sqrt(mpf(v2) / 3) / 2 ** n + margin) * 2 ** 40))


text = (Path(__file__).resolve().parents[3] / "specs" / "moulin-on-coverings.md").read_text()
number = lambda s: int(s.replace(",", ""))
table = re.findall(r"^\| (\d+) of (\d+); (\d+), (\d+) \| (\w+); ([\d,]+) \| (\d+) \| (\d+), (\d+), (\d+); ([\d,]+) \| (\w+), (\d+); (\d+), (\d+), (\d+); ([\d,]+) \|$", text, re.M)
base = [int(x, 16) for x in re.findall(r"[0-9a-f]+", re.search(r"eleven base sets \((.*?), in hexadecimal", text).group(1).replace(" and ", ", "))]
check("the table has eight rows and eleven base sets", len(table) == 8 and len(base) == 11)

print("1. Coverings")
first = {9: plane(), 25: orbits(base)}
for n, d, f in ((9, 3, 2), (25, 10, 8)):
    u = first[n]
    check(f"{len(u):,} distinct sets of {d} among {n}; sets of {f} in no member: {uncovered(n, f, u)}", all(v.bit_count() == d for v in u) and uncovered(n, f, u) == 0)
check(f"control: with the orbit of the first base set left out, {uncovered(25, 8, orbits(base[1:])):,} sets of 8 lie in no member", uncovered(25, 8, orbits(base[1:])) > 0)

print("2. Families for signers, by the rule on ranks")
second = {}
for n, f, d, t in ((9, 2, 3, 5), (25, 8, 10, 17)):
    pairs, size, low = for_signers(n, f, d, t), min(n - 1 - d, 2 * d), (1 << t) - 1
    second[n], fresh = len(pairs), Cover(n, t)
    fresh.close([v for v, _ in pairs])
    left = sum(not fresh.has(a) for a in sets(n, f))
    shape = all(f <= v.bit_count() <= size and (v & low).bit_count() <= f and s.bit_count() == f and s & ~low == 0 and v & low & ~s == 0 for v, s in pairs)
    check(f"{t} of {n}: {len(pairs):,} distinct members of {f} to {size} holders, at most {f} of them signers, each V_S a set of {f} signers over them; sets of {f} in no member: {left}",
          shape and left == 0 and len({v for v, _ in pairs}) == len(pairs))
    if n == 9:
        check("   the same count by subsets", uncovered(n, f, [v for v, _ in pairs]) == 0)
    cut = Cover(n, t)
    cut.close([v for v, _ in pairs if (v & low).bit_count() == f and v >> t in sets(n - t, min(size - f, n - t))][: comb(t, f) - 1])
    check(f"   control: without one member, {sum(not cut.has(a) for a in sets(t, f))} set of {f} signers lies in no member", sum(not cut.has(a) for a in sets(t, f)) > 0)

print("3. Profiles")
for row in table:
    t, n, d, f = map(int, row[:4])
    seeds, n0, kappa = row[4], number(row[5]), int(row[6])
    wide = min(n - 1 - d, 2 * d)
    u0 = comb(n, d) if seeds == "all" else len(first[n])
    ok = n0 == {"all": u0, "covering": u0, "both": second.get(n)}[seeds] and (seeds != "all" or d == f)
    ok &= 1 <= f <= d and 2 * d + 1 <= n <= 3 * d and 2 <= kappa <= min(n - 2 * d, d + 1) and n + kappa <= (16 if n + kappa - 1 <= 15 else 256)
    ok &= comb(n - 1, d) <= 2 ** 22 and u0 * (2 ** 26 - 1) + 8 < P and u0 < 2 ** 22.8 and n0 <= 5200300
    groups = (n - f - 1) // (kappa - 1)
    ok &= groups >= 1 and f + groups * (kappa - 1) + 1 <= n  # f holders leave kappa in one group
    ok &= (n // d) * d <= n and n - d > f  # parts are disjoint, and an honest preparer sees each
    if seeds == "both":
        late = f
        ok &= 2 * f + 1 <= t <= 2 * d and d <= wide <= 2 * d and d + wide < n
    else:
        late = d
        ok &= 2 * d + 1 <= t <= n and 2 * t - n > d
    primes = (31, 37, 41, 43, 47) if n0 < 2 ** 15 else (41, 43, 47, 53, 59)
    ok &= min(primes) > n and 576 + 26 * (late + 1) <= 4352 and 224 + 3 * n <= 320
    for name, last, panels, printed in (("3", 0, row[7:9], row[10]), (row[11], int(row[12]), row[13:15], row[16])):
        for size in map(int, panels):
            ok &= d < size <= n and 1 <= size - f <= 24
            if seeds == "both":
                helpers = min(size - f - 1, n - t)
                ok &= f + 1 <= size - helpers <= t
        ok &= ROWS[name][3] <= 128 and level(name, n0, prod(primes)) == number(printed)
        if name != "3":
            ok &= 61 <= last <= 211 and all(last % p for p in range(2, last)) and last > ROWS[name][3] and (name != "2s" or (n0 < 2 ** 15 and last >= 151))
            cells = ROWS[name][3]
            ok &= len({-(-cells * (2 ** 40 * (2 * x + 5) + 2 * last * number(printed)) // (2 ** 41 * last)) % cells for x in range(last)}) == cells
    check(f"{t} of {n}; d = {d}, f = {f}; {seeds}: sizes, slots, anchors, parts, panels, primes, arcs, positions and both levels", ok)
check("control: a level for one set more differs", level("3", 24323, 1) != level("3", 24322, 1))

older = re.findall(r"^\| (\d+) of (\d+), (\d+) \|", (Path(__file__).resolve().parents[3] / "specs" / "frazil.md").read_text(), re.M)
check(f"T, N and the degree differ in all {len(older) + len(table)} rows of both tables", len(older) == 11 and len({tuple(r[:3]) for r in older + table}) == 19)

print("4. Strings with spares")
most = 1280 + 256 + 52 * 11 + 2 + 52 * 25 + 6 * 25
check(f"an attempt with its kit and its batch reads at most {most:,} such strings under one seed (mu, gamma, K, the mask, Delta, blinds)", most < 2 ** 12)
refuse_q, refuse_p = 1 - mpf(Q) / 2 ** 23, 1 - mpf(P * ((2 ** 64 - 1) // P)) / 2 ** 64
spares = (1280 + 11 * 25) * refuse_q ** 33 + (128 + 6 * 25) * refuse_p ** 17
check(f"masks and blinds of a move run out of spares under one seed with chance 2^{float(mp.log(spares, 2)):.1f}; over 2^64 moves and 39,468 seeds 2^{float(mp.log(spares * 39468, 2)) + 64:.1f}", spares < mpf(2) ** -258)

print("5. Plays among nine, modulo P, with a rule dropped")
ranks, everyone = for_signers(9, 2, 3, 5), range(9)
phi = lambda v, j: prod((u - j) * pow(u + 1, -1, P) for u in members(v)) % P
weight = lambda panel, j: prod((u + 1) * pow(u - j, -1, P) for u in panel if u != j) % P


def family(s):
    to = members(s) + members(511 & ~s)
    image = lambda v: sum(1 << to[i] for i in members(v))
    return sorted((image(v), image(w)) for v, w in ranks)


def misread(made, read, cheaters, seed):
    """Seeds from a run on the family of one set are read, in their stored order, on the family of another. A move on g_0 Gamma follows."""
    draw, honest, signers = random.Random(seed), [j for j in everyone if not cheaters >> j & 1], members(read)
    held = lambda s, j: [v for v, _ in family(s) if not v >> j & 1]
    as_read, signed = {j: dict(zip(held(made, j), held(read, j), strict=True)) for j in honest}, dict(family(read))
    key = {u: draw.randrange(P) for u in first[9]}
    mask = {(v, w): draw.randrange(P) for v, _ in family(made) for w in signed}  # the key of a stream names the set as read
    known = lambda v, only: not only or v & cheaters != cheaters
    gap = lambda j, only=False: (sum(x * phi(u, j) for u, x in key.items() if known(u, only)) - sum(mask[v, w] * phi(w, j) for v, w in as_read[j].items() if known(v, only))) % P
    arc, pick = range(6), next(u for u in first[9] if u & cheaters == cheaters)
    hidden = sum(weight(arc, j) * (gap(j) - gap(j, True)) for j in arc if j in honest) % P  # from the honest sum and known pieces
    reply = (hidden + sum(weight(everyone, j) * phi(pick, j) * gap(j, True) for j in honest)) % P  # cancels the hidden piece of each blind
    passed = True
    for _ in honest:
        blind = {u: draw.randrange(P) for u in first[9]}
        sent = sum(weight(everyone, j) * sum(b * phi(u, j) for u, b in blind.items()) * (gap(j) - reply) for j in honest)
        cancel = sum(b * (hidden + sum(weight(everyone, j) * phi(u, j) * (gap(j, True) - reply) for j in honest)) for u, b in blind.items() if u != pick)
        passed &= (sent - cancel) % P == 0
    over = next(signed[v] for v, _ in family(made) if v & cheaters == cheaters)
    point = lambda j: sum(mask[v, w] * phi(signed[w], j) for v, w in as_read[j].items()) + reply
    value = sum(weight(signers, j) * phi(over, j) * point(j) for j in signers if j in honest) % P  # what a test by blinds reads
    return passed, value == sum(key.values()) % P


one, other, pair = 0b1101011, 0b1110011, 0b11000
runs = [misread(one, other, pair, seed) for seed in range(5)]
check(f"no family in the stored digest: {sum(p and not t for p, t in runs)} of 5 moves pass at all honest holders on a false value", all(p and not t for p, t in runs))
check("   control: on the family of the run the value is true", all(misread(one, one, pair, seed) == (True, True) for seed in range(5)))
shown = []
for pair in sets(9, 2):
    bare = [{k for k in everyone if all(sum(weight([(k + i) % 9 for i in range(4)], j % 9) * phi(v, j % 9) for j in range(k, k + 4)) % P == 0 for v, _ in family(s) if v & pair == pair)} for s in sets(9, 5)]
    shown.append((len(set().union(*bare)), max(map(len, bare))))
check(f"d + 1 senders: the best pair reads {max(a for a, _ in shown)} pieces of nine over all sets of signers, and up to {max(b for _, b in shown)} in one move", max(shown)[0] > 0)
sys.exit(1 if bad else 0)
