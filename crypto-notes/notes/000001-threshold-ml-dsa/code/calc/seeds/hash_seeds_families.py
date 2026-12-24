#!/usr/bin/env python3
# python3 calc/seeds/hash_seeds_families.py [--whole | --search N d t s TRIES RATIO SEED]
# The families of key sets for hash seeds (ideas/seeds/checked-seeds.md).  About two minutes on four cores.
"""_hash_seeds_families.txt lists the families, and _hash_seeds_families.c tests them over GF(2^16) at the points 1 to N, in exact arithmetic.
A: each set of t parties is missed by keys of full rank, d + 1 - t, where t is f for sparse keys and f' with no pins.  B: what more disks than t give away.
C: the share of a party's keys that are proved when parties fall silent.  D: what the search gives.
The three families with no pins and that for 13 parties are its outputs.  The other lists are data, and no claim rests on how they were found.
The test at 49 parties takes about 20 core-minutes.  --whole runs its 16 parts and writes _hash_seeds_families_49.txt, and part A sums this file and repeats one part.
--search prints a family in the form of the list: the greedy search of the C file, then, for a set of t whose rank is low, a set that raises it,
with its rotations if those of the set of t are low too."""
import os
import sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path = [p for p in sys.path if os.path.abspath(p or ".") != HERE]  # numbers.py beside this file would hide the standard module
import hashlib
import random
import subprocess
import tempfile
from concurrent.futures import ThreadPoolExecutor
from itertools import combinations
from math import comb, prod

sys.path.append(HERE)
from _hash_seeds_list import bound, expand, families, held, orbit

WORK = tempfile.TemporaryDirectory()
EXE, WHOLE, PARTS, AGAIN = WORK.name + "/families", os.path.join(HERE, "_hash_seeds_families_49.txt"), 16, 5
subprocess.run(["cc", "-O3", "-o", EXE, os.path.join(HERE, "_hash_seeds_families.c")], check=True)
pool, bad = ThreadPoolExecutor(int(os.environ.get("PYTHON_CPU_COUNT", os.cpu_count()))), []
COVERS = {10: 6, 13: 10, 16: 22, 19: 42, 22: 87, 25: 150}       # blocks of 2f + 1 that cover all sets of f, from the La Jolla tables of April 2026


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def part(fam, n, d, t, k, parts, ranks):
    """Sets visited, of low rank, missed by no key, the least count of keys that miss a set, and some sets of low rank."""
    out = subprocess.run([EXE, "test", *map(str, (n, d, t, k, parts, ranks))], input="\n".join("%x" % a for a in fam), capture_output=True, text=True, check=True).stdout.split("\n")
    return [*map(int, out[-2].split()), [int(x, 16) for x in out[:-2]]]


def test(fam, n, d, t, ranks=1, parts=16):
    done = list(pool.map(lambda k: part(fam, n, d, t, k, parts, ranks), range(parts)))
    assert sum(x[0] for x in done) == comb(n, t)
    return comb(n, t), sum(x[1] for x in done), sum(x[2] for x in done), min(x[3] for x in done), [c for x in done for c in x[4]]


def search(n, d, t, s, tries, ratio, seed):
    words = subprocess.run([EXE, "search", *map(str, (n, d, t, s, tries, ratio, seed))], capture_output=True, text=True, check=True).stdout.split()
    rng = random.Random(seed)
    while low := test(expand(words, n), n, d, t)[4]:
        for c in low:
            fam = expand(words, n)
            rank = slow_rank(fam, n, d, c)
            while rank < d + 1 - t and slow_rank(fam, n, d, c) == rank:
                a = sum(1 << i for i in rng.sample([i for i in range(n) if not c >> i & 1], s))
                fam = expand(words, n) + [a]
            if rank < d + 1 - t:
                words.append(("%x" if set(orbit(c, n)) <= set(low) and not set(orbit(a, n)) & set(fam[:-1]) else "=%x") % a)
    return words


digest = lambda fam: hashlib.sha256(" ".join(map(str, fam)).encode()).hexdigest()[:16]


def slow_rank(fam, n, d, c):
    """The rank of the whole vectors of the sets that miss c, with products bit by bit."""
    def mul(a, b):
        r = 0
        for i in range(16):
            r ^= a * (b >> i & 1)
            a = a << 1 ^ (a >> 15) * 0x1100B
        return r

    rows = []
    for a in (a for a in fam if not a & c):
        v = [a >> i & 1 for i in range(n)]
        for j in (j for j in range(n) if not a >> j & 1):
            v = [mul(x, (i + 1) ^ (j + 1)) for i, x in enumerate(v)]
        for e in range(d - n + a.bit_count() + 1):
            w = v
            for at, row in rows:
                w = [mul(x, row[at]) ^ mul(y, w[at]) for x, y in zip(w, row)] if w[at] else w
            rows += [(next(i for i in range(n) if w[i]), w)] if any(w) else []
            v = [mul(x, i + 1) for i, x in enumerate(v)]
    return len(rows)


def main():
    fams = families()
    print("A. N, d, t, holders of a key: keys in all; most keys of a party; counting bound times (N - d) / N; cover form; sets of t tested; of low rank")
    for (n, d, t, s), fam in fams.items():
        assert len(set(fam)) == len(fam) and all(a.bit_count() == s and a < 1 << n for a in fam)
        if n == 49:
            head, *rows = [line.split() for line in open(WHOLE) if line[0] != "#"]
            rows = [[int(x) for x in r] for r in rows]
            assert head == [digest(fam)] and [r[0] for r in rows] == list(range(PARTS)), "the family has changed: run --whole"
            again = list(pool.map(lambda k: part(fam, n, d, t, AGAIN + k * PARTS, 4 * PARTS, 1), range(4)))
            check("part %d of the stored test at 49 repeats, on %d sets" % (AGAIN, rows[AGAIN][1]), [sum(x[0] for x in again), sum(x[1] for x in again), min(x[3] for x in again)] == rows[AGAIN][1:])
            seen, low = sum(r[1] for r in rows), sum(r[2] for r in rows)
        else:
            seen, low = test(fam, n, d, t)[:2]
        plain = s == n - d
        check("%d, %d, %d, %d: %d; %d; %s; %s; %d; %d" % (n, d, t, s, len(fam), held(fam, n), "%.1f" % (bound(n, d, t) * s / n) if plain else "-",
              "%.1f" % (COVERS[n] * (d + 1) * s / n) if plain and d == 2 * t and n in COVERS else "-", seen, low), seen == comb(n, t) and low == 0)
    sparse = {n: fam for (n, d, t, s), fam in fams.items() if d == 2 * t and s == t + 1}
    steps = [held(sparse[n], n) / held(sparse[n - 3], n - 3) for n in range(13, 32, 3)]
    print("keys of a party grow with each step of f from 10 to 31 parties by", *("%.2f" % x for x in steps), "and by %.2f in the geometric mean" % prod(steps) ** (1 / 7))
    print("with no pins at 64 parties, d = 31, t = 10: bound %.0f, and %.1e sets of t" % (bound(64, 31, 10) * 33 / 64, comb(64, 10)))
    for n, d, t, s, cut in ((16, 10, 5, 6, 1), (25, 16, 8, 9, 50), (25, 16, 8, 12, 50), (25, 12, 4, 13, 25)):
        low = test(fams[n, d, t, s][:-cut], n, d, t)
        check("control, the last %d of the keys cut at %d, %d, %d, %d: %d sets of low rank, %d of them missed by %d keys or more" % (
            cut, n, d, t, s, low[1], sum(sum(not a & c for a in fams[n, d, t, s][:-cut]) * (d - n + s + 1) > d - t for c in low[4]), -(-(d + 1 - t) // (d - n + s + 1))), low[1] > 0)
    rng = random.Random(1)
    for (n, d, t, s), more in (((13, 8, 4, 5), 1), ((25, 16, 8, 10), 1), ((25, 12, 4, 13), 2)):
        fam, low = fams[n, d, t, s], test(fams[n, d, t, s], n, d, t + more, parts=64)
        some = [sum(1 << i for i in rng.sample(range(n), t)) for _ in range(12)]
        check("a second rank test at %d, %d, %d, %d: full on 12 sets of t, and low on 12 sets of t + %d that the C file names" % (n, d, t, s, more),
              all(slow_rank(fam, n, d, c) == d + 1 - t for c in some) and all(slow_rank(fam, n, d, c) < d + 1 - t - more for c in rng.sample(low[4], 12)))

    print("B. sparse keys, N: least count of keys that f + 1 disks lack; sets of f + 2 disks that hold all keys")
    for n, fam in sparse.items():
        f = (n - 1) // 3
        print("%d: %d; %d of %d" % (n, test(fam, n, 2 * f, f + 1, 0)[3], test(fam, n, 2 * f, f + 2, 0)[2], comb(n, f + 2)))
    print("N = 25, j: share of the sets of f + 1 disks with a rank under f, so an earlier release; shares of the sets of f + 1 to f + 4 disks that hold all keys")
    for j in range(4):
        fam = fams[25, 16, 8, 9 + j]
        first = test(fam, 25, 16, 9)
        print("%d: %.4f; %.5f" % (j, first[1] / first[0], first[2] / first[0]), *("%.4f" % (test(fam, 25, 16, t, 0)[2] / comb(25, t)) for t in (10, 11, 12)))

    print("C. N = 25, j: share of a party's keys with more than j holders among z = 1, ..., 8 silent parties, as a mean over all sets of z; their sum; the largest share at z = 1 to 4")
    for j in range(4):
        mine = [a for a in fams[25, 16, 8, 9 + j] if a & 1]         # the families at 25 are whole orbits, so one party stands for all
        mean = [sum(comb(8 + j, a) * comb(16 - j, z - a) for a in range(j + 1, z + 1)) / comb(24, z) for z in range(1, 9)]
        shares = [[sum((a & zs).bit_count() > j for a in mine) / len(mine) for zs in (sum(1 << i for i in c) for c in combinations(range(1, 25), z))] for z in range(1, 5)]
        assert all(abs(sum(x) / len(x) - m) < 1e-9 for x, m in zip(shares, mean))
        print("%d:" % j, *("%.3f" % m for m in mean), "; sum %.2f ;" % sum(mean), *("%.3f" % max(x) for x in shares))

    print("D. the search with 300 tries, ratio 2 and seed 1.  N, d, t, holders: keys in all; most keys of a party; sets of t + 1 disks that hold all keys; the listed family")
    for n, d, t, s in [(3 * f + 1, 2 * f, f, f + 1) for f in range(3, 9)] + [(25, 16, 8, 10), (25, 12, 4, 13), (37, 18, 6, 19)]:
        fam = expand(search(n, d, t, s, 300, 2, 1), n)
        print("%d, %d, %d, %d: %d; %d; %d; %s" % (n, d, t, s, len(fam), held(fam, n), test(fam, n, d, t + 1, 0)[2], "the same" if fam == fams[n, d, t, s] else "another"))
    return 1 if bad else 0


if __name__ == "__main__":
    if "--search" in sys.argv:
        print("family", *sys.argv[2:6])
        print(*search(*map(int, sys.argv[2:7]), float(sys.argv[7]), int(sys.argv[8])))
    elif "--whole" in sys.argv:
        fam = families()[49, 24, 8, 25]
        rows = list(pool.map(lambda k: part(fam, 49, 24, 8, k, PARTS, 1), range(PARTS)))
        open(WHOLE, "w").write("# python3 hash_seeds_families.py --whole\n# The digest of the family at 49, then for each part: its number, sets tested, sets of low rank, least count of keys that miss a set.\n"
                               + digest(fam) + "\n" + "".join("%d %d %d %d\n" % (k, r[0], r[1], r[3]) for k, r in enumerate(rows)))
    else:
        sys.exit(main())
