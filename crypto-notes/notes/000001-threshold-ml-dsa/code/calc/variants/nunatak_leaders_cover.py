"""The encoding, the masks and Lemma A1 of proofs/nunatak-wider.md (section A1), on one coefficient and in whole numbers.

Run:  python3 nunatak_leaders_cover.py      (one to two minutes, 1.6 GB)

Part 1 runs all 2^23 strings through gamma, and part 2 all bit strings of a mask at each admitted width. Part 3 finds the least and the largest
start a_0 over all known summands, for the digits of section A4, with a witness for each. Part 4 runs all hidden values and dithers against
these witnesses. Nothing is ideal or sampled here, apart from one random choice of known summands for each row.
"""
import sys
from itertools import product
from math import ceil, log2
from pathlib import Path

import numpy as np

Q, bad, rng = 8380417, [], np.random.default_rng(1)
exec("def odd" + (Path(__file__).resolve().parent / "_plain_cores.py").read_text().split("def odd")[1].split("JOINT =")[0])
ROWS = {2: (288, 18, 19, 15), 3: (216, 27, 19, 14), 4: (180, 27, 19, 14), 6: (144, 36, 20, 14), 8: (126, 36, 17, 14)}      # f: W, W', b, b' in section A4


def check(name, holds):
    print(("ok   " if holds else "FAIL ") + name, flush=True)
    if not holds:
        bad.append(name)


class Code:
    """gamma(F) = F - floor(F / 2^k) on strings of n bits, onto the residues modulo q = 2^n - 2^(n - k) + 1."""

    def __init__(s, n, k):
        s.n, s.k, s.q = n, k, 2 ** n - 2 ** (n - k) + 1
        s.x = np.arange(s.q, dtype=np.int32)
        s.larger = np.minimum(s.x + s.x // (2 ** k - 1), 2 ** n - 1)

    def gamma(s, F): return F - (F >> s.k)

    def window(s, known, arcs, b, e, honest=None):
        """All hidden values and dithers beside these strings and arcs: the start a_0, and whether (g, N) meets each point of Z_k x [a_0, a_0 + q) once."""
        k, q, cell = 2 ** e, s.q, (s.larger if honest is None else honest) >> s.n - b
        index, total = sum((a << b) + (F >> s.n - b) for F, a in zip(known, arcs)) % (k << b), sum(q * a + s.gamma(F) for F, a in zip(known, arcs)) % (k * q)
        seen, start = np.zeros(k * q, bool), None
        for u in range(k):
            arc = (u - s.x) & k - 1
            g = ((arc << b) + cell + index >> b) & k - 1
            N = ((arc - g) * q + s.x + total + k * q // 2) % (k * q) - k * q // 2
            start = int(N.min()) if start is None else start
            if N.min() != start or N.max() >= start + q:
                return start, False
            seen[g * q + (N - start)] = True
        return start, bool(seen.all())

    def ends(s, f, b):
        """The least and the largest a_0, each with strings that reach it. A cell lies in one block of 2^k strings, so beside the heights
        a_0 reads only the sum T of the cells and the sum A of their blocks. For each T we take the most and the fewest blocks."""
        c, r, top = 2 ** (s.n - b), 2 ** (b - s.n + s.k), 2 ** (s.n - s.k) - 1      # strings in a cell, cells in a block, last block
        T = np.arange(f * (2 ** b - 1) + 1, dtype=np.int64)
        theta = 2 ** b - T % 2 ** b
        base = np.where(theta == 2 ** b, s.q, s.gamma(theta * c)) - s.q * (T // 2 ** b + 1) + c * T
        out = []
        for A, height, pick in ((np.minimum(T // r, top * f), 0, np.argmin), (np.maximum(0, -((f * (r - 1) - T) // r)), c - 1, np.argmax)):
            a0 = base - A + f * height
            i = int(pick(a0))
            blocks, rest, strings = int(A[i]), i - int(A[i]) * r, []
            for _ in range(f):
                strings.append((min(blocks, top) * r + min(rest, r - 1)) * c + height)
                blocks, rest = blocks - min(blocks, top), rest - min(rest, r - 1)
            out.append((int(a0[i]), strings))
        return out


C = Code(23, 10)
print("1. The encoding")
F = np.arange(2 ** 23, dtype=np.int32)
G, count = C.gamma(F), np.bincount(C.gamma(F))
check("gamma is the sum of the bits under the weights 2^j - 2^(j - 10) [j >= 10]", (sum((F >> j & 1) * (2 ** j - (j >= 10) * 2 ** max(j - 10, 0)) for j in range(23)) == G).all())
check("it never falls, starts at 0, ends at q - 1 and meets each residue", C.q == Q and (np.diff(G) >= 0).all() and G[0] == 0 and G[-1] == Q - 1 and count.min() == 1)
two = np.nonzero(count == 2)[0]
check(f"the {len(two):,} values 1023 j, j = 1 to 8,191, have two preimages, and all others one", count.max() == 2 and (two == 1023 * np.arange(1, 8192)).all())
check("min(x + floor(x / 1023), 2^23 - 1) is the larger preimage", (np.searchsorted(G, C.x, "right") - 1 == C.larger).all())
gaps = []
for b in range(13, 23):
    tau = np.arange(2 ** b, dtype=np.int64)
    start = np.searchsorted(C.larger >> 23 - b, tau)      # the least residue that an honest party puts into cell tau
    gaps.append(np.abs(start * 2 ** b - tau * Q).max() / 2 ** b)
    assert (start * 2 ** b - tau * Q == tau * 2 ** 13 % 2 ** b - tau).all() and ceil(Q / 2 ** b) == 2 ** (23 - b)
check(f"at 13 to 22 digits each cell starts as the proof says, at most {max(gaps):.4f} from tau q / 2^b", max(gaps) < 1)
check("control: F - floor(F / 2^11) leaves the range, and plain strings do", (F - (F >> 11)).max() >= Q and F.max() >= Q)
del F, G, count

print("2. Masks as weighted bits, at all widths from 9 to 342 that are multiples of 9")
def mask(W, last=0, plain=False):
    """Whether the weights add up to W - 1, all strings name values in [0, W), and an honest draw meets each value once."""
    entered, free = odd(W)
    W0, half = W >> free, 2 ** (entered - 1)
    weights = [2 ** i for i in range(free + entered - 1)] + [((half if plain else W0 - half) << free) + last]      # free bits lowest, then the entered ones
    sums = {sum(w * x for w, x in zip(weights, bits)) for bits in product((0, 1), repeat=len(weights))}
    rule = lambda v: [(v - (v >= half) * (W0 - half)) >> j & 1 for j in range(entered - 1)] + [int(v >= half)]      # an honest leader's bits for v in [0, W0)
    drawn = sorted(sum(w * x for w, x in zip(weights, [*low, *rule(v)])) for v in range(W0) for low in product((0, 1), repeat=free))
    return sum(weights) == W - 1, sums == set(range(W)), drawn == list(range(W))


check("the weights add up to W - 1, all strings name values in [0, W), and an honest draw meets each value once", all(all(mask(W)) for W in range(9, 343, 9)))
check("control: powers of two alone, or a last weight one less, miss all three at each width", not any(any(mask(W, **kw)) for W in range(9, 343, 9) for kw in (dict(plain=True), dict(last=-1))))

print("3. The ends of a_0 over all known summands: f, digits, cell | range of the lemma | least and largest, with the strings F of the f summands | the low end of the test beside the key's term: cells, masks")
toy, met = Code(8, 4), True
for f, b in product((1, 2, 3), (4, 5, 6, 7)):
    strings = np.indices((256,) * f).reshape(f, -1)
    _, first = np.unique((strings >> 8 - b).sum(0) * 1000 + toy.gamma(strings).sum(0), return_index=True)      # the window reads these two sums only
    runs = [toy.window([int(v) for v in strings[:, i]], [0] * f, b, 3) for i in first]
    met &= all(w for _, w in runs) and (min(runs)[0], max(runs)[0]) == tuple(x[0] for x in toy.ends(f, b))
check("modulo 241, on strings of 8 bits, the search meets a run over all summands at f = 1, 2, 3 and 4 to 7 digits", met)
found = {}
for e, name in ((3, "psi"), (4, "psi'")):
    for f, (W, W2, b, bp) in ROWS.items():
        b, masks = (b, (f + 1) * (8 * W - 1) - 8183) if e == 3 else (bp, (f + 1) * (16 * W2 - 1) + 1)
        kappa, (low, high) = ceil(Q / 2 ** b), C.ends(f, b)
        found[e, f, b] = low, high, kappa
        print(f"   {name}: {f}, {b}, {kappa} | {-f}, {f * kappa - 1} | {low[0]} at {low[1]}, {high[0]} at {high[1]} | {f * kappa - 1}, {masks}")
check("all starts lie in [-f, f kappa - 1]", all(-f <= low[0] and high[0] <= f * kappa - 1 for (_, f, _), (low, high, kappa) in found.items()))
both = [(e, f) for (e, f, _), (low, high, kappa) in found.items() if (low[0], high[0]) == (-f, f * kappa - 1)]
check(f"both ends are reached on psi at f = {[f for e, f in both if e == 3]}, and on psi' at f = {[f for e, f in both if e == 4]}", [f for e, f in both if e == 3] == list(ROWS))
check("control: a range with one cell less misses the largest start in each row", all(high[0] > (f - 1) * kappa - 1 for (_, f, _), (_, high, kappa) in found.items()))

print("4. All q hidden values with all 8 or 16 dithers: starts beside the two witnesses and beside random strings and arcs")
tight = True
for (e, f, b), (low, high, kappa) in found.items():
    some = [int(v) for v in rng.integers(0, 2 ** 23, f)]
    runs = [C.window(x, [int(v) for v in rng.integers(0, 2 ** e, f)], b, e) for x in (low[1], high[1], some)]
    check(f"f = {f}, {b} digits, k = {2 ** e}: {[a for a, _ in runs]}, each a bijection", all(w for _, w in runs) and [a for a, _ in runs[:2]] == [low[0], high[0]] and low[0] <= runs[2][0] <= high[0])
    tight &= e == 4 or (f * kappa - 2 < runs[1][0] and Q - f >= runs[0][0] + Q)
check("on psi the value f kappa - 2 lies under the window of one witness and q - f over that of the other, so there N is not the value that step (i) of Lemma 2 reads", tight)
swapped = C.larger.copy()
swapped[[0, Q - 1]] = swapped[[Q - 1, 0]]
check("control: with the cells of 0 and q - 1 swapped the map is no bijection onto a window", not C.window(found[3, 2, 19][1][1], [0, 0], 19, 3, honest=swapped)[1])
smaller = C.larger - ((C.x % 1023 == 0) & (C.x > 0) & (C.x < Q - 1))
a, b = (C.window(found[3, 2, 19][0][1], [0, 0], 19, 3, honest=h)[0] for h in (None, smaller))
check(f"control: with the smaller preimage the start moves from {a} to {b}, so a free choice of the honest party leaves it unfixed", a != b)
sys.exit(1 if bad else 0)
