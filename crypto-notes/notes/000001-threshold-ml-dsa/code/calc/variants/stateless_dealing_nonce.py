"""The rounded nonce of the seedless form: cells, the identity of the circuit, the arc and the envelope, over all residues (proofs/stateless-dealing.md).

Run:  python3 stateless_dealing_nonce.py   (about a minute, 1 GB of memory)

The envelopes and the terms of the mean over matrices are those of proofs/exact-tests.md, sections 4 and 5. Sums of characters are in floating point, on exact phases.
"""
import sys
from math import comb, log2, pi

import numpy as np

Q, BETA, BOX, LOW, HIGH, bad = 8380417, 196, 523579, 1577, 8378848, []
P = (Q - 1) // 8
LONG = 2 * BOX + 1


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    bad.extend([] if holds else [name])


def circuit(z, R, zero=True):
    """8^-1 (zeta' - l3 + b0) from the opening D, the slot R and the comparison of R with q - 1 - D."""
    z1 = (z - 1) % Q
    D = (z1 - R) % Q
    return (z1 - (D % 8 + R % 8 - (R > Q - 1 - D)) % 8 + (R == Q - 1 - D) * zero) % Q * pow(8, -1, Q) % Q


z = np.arange(Q, dtype=np.int64)
y = P * z // Q
cells, plain = np.bincount(y), np.bincount(z // 8)
check("the rounding has %d cells, %d of eight residues and the lowest of %d, while the top cell of the plain quotient has %d" % (len(cells), (cells == 8).sum(), cells[0], plain[-1]), len(cells) == P and (cells[1:] == 8).all() and cells[0] == 9 and plain[-1] == 1)
slots = [np.random.default_rng(k).integers(0, Q, Q) for k in range(2)] + [z * 0 + r for r in (0, 1, 7, 8, Q - 2, Q - 1)]
wrong, edge = sum(int((circuit(z, R) != y).sum()) for R in slots), sum(int((circuit(z * 0 + v, z) != P * v // Q).sum()) for v in (0, 1, 8, 9, Q - 1))
without = int((circuit(z, slots[0], False) != y).sum())
check("the circuit misses the rounded value %d times on all residues under 8 choices of slots, %d times on 5 residues under all slots, and %d time without b0" % (wrong, edge, without), wrong == edge == 0 and without == 1)
z, y, apart, passing, moved = z.astype(np.int32), (y - P // 2).astype(np.int32), 0, set(), 0
for v in range(-BETA, BETA + 1):
    psi, box = (z + 8 * v) % Q, np.abs(y + v) <= BOX
    apart, moved = apart + int((((psi >= LOW) & (psi <= HIGH)) != box).sum()), moved + int(((psi == LOW - 1) & ~box).any() and ((psi == HIGH + 1) & ~box).any())
    passing.add(int(box.sum()))
check("arc and box differ at %d residues over all 393 shifts, %s = 8 x %d residues pass, and an arc longer by one at either end fails in %d shifts" % (apart, *passing, LONG, moved), apart == 0 and passing == {8 * LONG} and moved == 393)
check("the failing values weigh %.3f" % ((Q - 8 * LONG) / 8), Q - 8 * LONG == 8 * 393 + 1)


def turn(k): return np.exp(2j * pi * (k % Q) / Q)


def worst(nu):
    """The largest sum of the moduli on the passing and on the failing piece over all shifts, over the weight q / 8."""
    den, end, best = 1 - turn(nu), turn(P * nu), 0
    for a in range(1, 394):      # the passing values are a to a + LONG - 1 of 0 to p - 1
        best = np.maximum(best, np.abs((1 - turn(a * nu) + turn((a + LONG) * nu) - end) / den + 1 / 8))
    return (np.abs((1 - turn(LONG * nu)) / den) + best) / (Q / 8)


nu = np.arange(1, (Q + 1) // 2, dtype=np.int64)
old = np.where(nu <= 2, 1 - nu ** 2 / 42, np.where(nu <= 14, 17 / 20, 12 / nu))
top = nu > 0.47 * Q
new, bound = np.where(top, 12.5 / nu, old), (3 / np.sin(pi * nu / Q) + 1 / 8) / (Q / 8)
room = (old[:14] - worst(nu[:14])).min()
check("the envelope holds at the frequencies 1 to 14, with %.4f to spare" % room, room > 0)
check("the bound 3 / sin + 1/8 lies under 12 / nu from 15 to 0.47 q", (bound <= old)[14:][~top[14:]].all())
true = np.concatenate([worst(x) for x in np.array_split(nu[top], 8)])
check("above 0.47 q the sum passes 12 / nu by up to %.1f%% and the bound by %.1f%%, and the bound lies under 12.5 / nu" % (100 * (true / old[top]).max() - 100, 100 * (bound / old)[top].max() - 100), (true > old[top]).any() and (true <= bound[top]).all() and (bound <= new)[top].all())
cell = np.where(nu <= 10, 1 - 3 * nu ** 2 / 2000, np.where(nu <= 16384, 10.19 / nu + 0.00076, 33 / nu))
sums = lambda f: {m: 1 + 2 * float((f ** m).sum()) for m in {256 // s for s in range(1, 257)}}
Y, Y2, W = sums(old), sums(new), sums(cell)
rise = log2(2 * float((new ** 2 - old ** 2).sum()))
check("the raise adds %.3f to Lambda_y(1) = %.1f, and 2^%.1f at the second power" % (Y2[1] - Y[1], Y[1], rise), rise < -21)


def terms(Ly):
    """log2 of the bound for all sets of s slots."""
    out = []
    for s in range(1, 257):
        m = 256 // s
        if s <= 4:
            n0, kappa, chi = ((128, 0, 0.006), (32, 7 / 8, 0.0098), (11, 4 / 5, 0.00321), (8, 3 / 4, 0.0187))[s - 1]
            x = n0 * log2(chi) + (log2(Q) if s == 1 else s * log2(W[m] + Q * kappa ** m))
        out.append(log2(comb(256, s)) + 5 * s * log2(Ly[m] / Q) + (x + log2(6) + 5 * log2(1 + 2 ** x) if s <= 4 else 6 * s * log2(W[m])))
    return np.array(out)


a, b = terms(Y), terms(Y2)
mean = log2((2 ** (b + 400)).sum()) - 400
check("each term of the mean over matrices grows by at most %.2f bit, and the mean is at most 2^%.1f" % ((b - a).max(), mean), (b - a).max() < 0.4 and mean < -395)
sys.exit(bool(bad))
