"""Keys of six parties for masks that vanish on five slots, among 25 with 8 corrupt (proofs/cores.md, section 5, on packing; the keys of the packed rows).

Run:  python3 cores_six_sets.py              (about a minute)
      python3 cores_six_sets.py --search     runs the search of _cores_six_sets.cpp and writes _cores_six_sets.txt

The family is stored as one set of each orbit under turns of the 25 parties. Both tests run on each of the 1,081,575 honest sets of 17.
Growth: from some set of the family, sets that share five parties with the union so far join until the union is the honest set.
Rank: over GF(32), with five slots and 25 further points, the words of the sets inside the honest set span the 12 dimensions of all polynomials
of degree at most 24 that vanish on the slots and on the corrupt parties.
"""
import subprocess
import sys
import tempfile
from math import comb
from pathlib import Path

import numpy as np
from numba import njit

HERE, N, F, SLOTS, bad = Path(__file__).resolve().parent, 25, 8, 5, []
if "--search" in sys.argv:
    with tempfile.TemporaryDirectory() as folder:
        subprocess.run(["g++", "-O2", "-o", folder + "/search", HERE / "_cores_six_sets.cpp"], check=True)
        found = subprocess.run([folder + "/search"], check=True, capture_output=True, text=True).stdout.split()
    (HERE / "_cores_six_sets.txt").write_text("# python3 cores_six_sets.py --search\n" + " ".join(found) + "\n")


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


def times(a, b):
    """The product in GF(32), modulo x^5 + x^2 + 1."""
    out = 0
    for i in range(5):
        out ^= a * (b >> i & 1)
        a = a << 1 ^ (37 if a & 16 else 0)
    return out


TIMES = np.array([[times(a, b) for b in range(32)] for a in range(32)], np.uint8)
INVERSE = np.array([0] + [int(np.flatnonzero(TIMES[a] == 1)[0]) for a in range(1, 32)], np.uint8)


def value(roots, x):
    out = 1
    for r in roots:
        out = times(out, x ^ r)
    return out


def word(mask):
    """The values at the parties of the polynomial whose roots are the slots 0 to 4 and the points 5 + j of the parties outside the set."""
    roots = list(range(SLOTS)) + [SLOTS + j for j in range(N) if not mask >> j & 1]
    return [value(roots, SLOTS + j) for j in range(N)]


@njit(cache=True)
def ones(x):
    n = 0
    while x:
        x &= x - 1
        n += 1
    return n


@njit(cache=True)
def test(sets, words, times_, inverse):
    """Honest sets in all, those that no start grows to, those of rank under 12, and those that grow at a rank under 12."""
    every, want, inside, basis, lead = (1 << N) - 1, N - F - SLOTS, np.empty(len(sets), np.int64), np.zeros((N, N), np.uint8), np.zeros(N, np.int64)
    total = short = low = clash = 0
    corrupt = (1 << F) - 1
    while corrupt <= every:
        n = 0
        for i in range(len(sets)):
            if not sets[i] & corrupt:
                inside[n] = i
                n += 1
        best = 0
        for s in range(n):
            u = sets[inside[s]]
            if not u & ~best:      # it lies in a union that has stopped, and grows no further than that
                continue
            moved = True
            while moved:
                moved = False
                for i in range(n):
                    m = sets[inside[i]]
                    if m & ~u and ones(m & u) >= SLOTS:
                        u |= m
                        moved = True
            best = u
            if u == every ^ corrupt:
                break
        rank = 0
        for s in range(n):
            v = words[inside[s]].copy()
            for r in range(rank):
                c = v[lead[r]]
                if c:
                    for j in range(N):
                        v[j] ^= times_[c, basis[r, j]]
            j = 0
            while j < N and not v[j]:
                j += 1
            if j < N:
                c = inverse[v[j]]
                for k in range(N):
                    basis[rank, k] = times_[c, v[k]]
                lead[rank] = j
                rank += 1
                if rank == want:
                    break
        grown = best == every ^ corrupt
        total, short, low, clash = total + 1, short + (not grown), low + (rank < want), clash + (grown and rank < want)
        b = corrupt & -corrupt
        c = corrupt + b
        corrupt = c | ((c ^ corrupt) >> 2) // b
    return total, short, low, clash


orbits = [int(x, 16) for x in (HERE / "_cores_six_sets.txt").read_text().splitlines()[1].split()]
family = lambda part: sorted({(m << r | m >> (N - r)) & ((1 << N) - 1) for m in part for r in range(N)})
run = lambda sets: test(np.array(sets, np.int64), np.array([word(m) for m in sets], np.uint8), TIMES, INVERSE)
sets = family(orbits)
held = {sum(m >> j & 1 for m in sets) for j in range(N)}
check(f"{len(orbits)} orbits give {len(sets):,} sets of six, and each party lies in {min(held)}", all(bin(m).count("1") == 6 for m in sets) and len(held) == 1)
check("each word is nonzero exactly on its set", all([bool(x) for x in word(m)] == [bool(m >> j & 1) for j in range(N)] for m in sets))
total, short, low, _ = run(sets)
check(f"of {total:,} honest sets {short} do not grow whole, and {low} have a rank under 12", (total, short, low) == (comb(N, F), 0, 0))
for n in (26, 20, 13):
    part = family(orbits[:n])
    total, short, low, clash = run(part)
    check(f"control, the first {n} orbits, {len(part):,} sets: {short:,} honest sets do not grow whole, {low:,} have a rank under 12, and none grows whole at a lower rank", short > 0 and clash == 0 and (low > 0 or n > 13))
sys.exit(1 if bad else 0)
