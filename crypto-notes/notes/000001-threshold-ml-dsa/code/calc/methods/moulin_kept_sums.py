"""The factor r_H of the counted reductions of majority and helped Moulin where the adversary keeps sponge states and one
permutation serves several events (proofs/counted-reductions.md, Designs with a larger library).

Run: python3 moulin_kept_sums.py
Formulas, numbers and rows are those of lean/MoulinMajority/Counted: takes and ends in Kept/Forgery.lean, step, finish and Ratios
in Kept/ForgeryNumbers.lean, units and answer in Forgery.lean, calls and Call in ForgeryNumbers.lean. Helped Moulin has the same.
An event that costs the reduction U units adds 2 U / g. A query ends by ends on kept blocks, and by units if it has no whole block.
The numbers for later parts of an answer are tested against rows only in units, for H, the matrix and G.
Which events share a permutation is an input, for these reasons. H, G and Prf have blocks of 136 bytes, so a state of G or Prf is
also one of H, and a padded last block or a squeeze is also a whole block of longer queries. The suffix bits part H (1111),
Hash (01) and the pair G, Prf (00), which differ in their first block. So a permutation ends one query, if no label of G is
empty, as in the specification. Hash has blocks of 72 bytes, which are blocks of the others with 64 zero bytes, and one of them
passes at most one multiple of 136. A last block of H, G or Prf is not zero there. The matrix has one block, padded past byte 136.
"""
G, ADDRESS, LENGTH = 148000, 125, 32  # units of a permutation, bits of an address, bits of the length of a string
KINDS, PROBLEMS = ("H", "matrix", "Hash", "G", "Prf"), ("ML-KEM", "MLWE", "SelfTargetMSIS")
STRINGS = (1, 1, 1, 2, 3)
PARTS = (2, 5, 1, (2**28 + 1087) // 1088, (2**28 + 1087) // 1088)  # permutations in an answer, for the matrix in one polynomial
SHARED = {0: ((0, 3), (0, 4)), 1: ((),), 2: ((2, 0, 3), (2, 0, 4)), 3: ((3, 0),), 4: ((4, 0),)}  # kinds that also take in a block
STEP_ROWS = {0: (31, 31, 51), 2: (31, 31, 31), 3: (31, 51, 51), 4: (31, 31, 31)}
END_ROWS = {0: (52, 85, 85), 1: (54, 71, 71), 2: (51, 51, 51), 3: (72, 142, 142), 4: (92, 92, 92)}
WHOLE_ROWS = {0: (51, 53, 50), 1: (57, 69, 69), 2: (51, 51, 51), 3: (73, 142, 142), 4: (92, 92, 92)}
CALL_ROWS = [(0, 0, 1088, 2, 8432, 8432, 3), (0, 1, 257, 150, 3911666, 3911666, 300), (0, 2, 1088, 1, 3833, 3833, 2), (0, 3, 1088, 10, 40506, 40506, 13),
             (0, 4, 2176, 1, 10017, 10017, 3), (1, 0, 6657, 2, 1063884, 1137428, 8), (1, 1, 257, 150, 4198475, 4198475, 300),
             (1, 3, 736, 1, 310192, 336616, 1), (1, 3, 1088, 10, 1529584, 1637160, 13), (1, 3, 2176, 1, 491632, 529576, 3),
             (2, 0, 1088, 2, 117934, 125614, 3), (2, 0, 6657, 2, 1060901, 1134445, 8), (2, 3, 1088, 10, 1529584, 1637160, 13)]


def step(i, j):
    return {0: [11, 2] if i == 2 else [7, 1], 2: [7, 1], 3: [1717, 2] if i else [13, 1], 4: [7, 1]}[j]


def finish(i, j):
    return {0: [11180, 0, 1, 0, 0, 1, 1, 18, 129, 1731, 2, 1, 3842, 960, 1] if i else [6530, 1, 0, 0, 0, 1, 1, 19, 0, 0, 0, 0, 2879, 0, 1],
            1: [154650 if i else 26980, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 66240 if i else 25920, 0, 2],
            2: [4810, 1, 0, 0, 0, 1, 1, 22, 0, 0, 0, 0, 0, 0, 0],
            3: [19290, 0, 7, 525, 3, 1, 1, 899, 1274, 1731, 2, 2, 4882, 1088, 1] if i else [12450, 0, 1, 0, 0, 1, 1, 42, 0, 0, 0, 0, 3927, 0, 1],
            4: [6590, 1, 0, 0, 0, 1, 1, 43, 0, 0, 0, 0, 3927, 0, 1]}[j]


def calls(i, j):
    """The thirteen numbers of units."""
    return {0: [[3377, 2, 0, 0, 0, 0, 1, 1, 17, 2879, 0, 1, 0], [3414, 3, 7753, 0, 0, 2, 1, 1, 16, 2879, 960, 1, 6657],
                [1210, 3, 7753, 0, 0, 2, 1, 1, 0, 2100, 960, 1, 6657]][i],
            1: [135368, 3, 0, 0, 0, 0, 2, 1, 0, 27264, 0, 2, 0] if i else [49072, 2, 0, 0, 0, 0, 2, 1, 0, 25920, 0, 2, 0],
            2: [1657, 2, 0, 0, 0, 0, 1, 1, 20, 0, 0, 0, 0],
            3: [5988, 10, 1127, 1, 25504, 6, 1, 1, 344, 4352, 1088, 1, 0] if i else [6778, 4, 0, 0, 0, 0, 1, 1, 41, 3264, 0, 1, 0],
            4: [3489, 3, 0, 0, 0, 0, 1, 1, 43, 3264, 0, 1, 0]}[j]


def takes(i, j, g=G):
    c = step(i, j)
    return c[0] + c[1] * (g + 1600)


def ends(i, j, k, p, g, a):
    c = finish(i, j)
    return (c[0] + c[1] * k + c[2] * LENGTH + (c[3] + c[4] * a) * a + (2 if j > 2 and p > 9 else 1) * (c[5] * g + c[6] * g * ((k + c[7]) // 1088))
            + ((c[9] + c[10] * a) * a + c[11] * g if k <= c[8] else 0) + (c[12] + c[13] * a + c[14] * g) * (p - 1))


def units(i, j, k, p, g, a):
    c = calls(i, j)
    return (c[0] + c[1] * k + (0 if k < c[12] else (c[2] + c[3] * min(k, c[4]) + c[5] * a) * a)
            + (2 if j > 2 and p > 9 else 1) * (c[6] * g + c[7] * g * ((k + c[8]) // 1088)) + (c[9] + c[10] * a + c[11] * g) * (p - 1))


def most(price, i, j, p, g=G, a=ADDRESS):
    """The most units over all last parts, which have up to 135 bytes and a bit for each string."""
    return max(price(i, j, k, p, g, a) for k in ([257] if j == 1 else range(1, 1081 * STRINGS[j] + 1)))


def paid(price, i, j, g=G, a=ADDRESS):
    """The share of an end for which the adversary pays each permutation that it reads."""
    return max(2 * most(price, i, j, p, g, a) / (g * p) for p in (1, 2, 5, 9, 10, 11, 100, PARTS[j]) if p <= PARTS[j])


def whole(i, j, g, a):
    """The share of a query on n bytes in all, cut into its strings so that the adversary pays the fewest blocks."""
    return max(2 * units(i, j, 8 * n + STRINGS[j], p, g, a) / (g * (max(0, -((135 * STRINGS[j] - n) // 136)) + p))
               for n in ([32] if j == 1 else range(4000)) for p in (1, 2, 10) if p <= PARTS[j])


def rows_met(g, a):
    gaps = [r[i] / 10 - 1 - 2 * takes(i, j, g) / g for j, r in STEP_ROWS.items() for i in range(3)]
    gaps += [r[i] / 10 - 1 - paid(ends, i, j, g, a) for j, r in END_ROWS.items() for i in range(3)]
    gaps += [r[i] / 10 - 1 - whole(i, j, g, a) for j, r in WHOLE_ROWS.items() for i in range(3)]
    return all(0 <= x <= 0.1 for x in gaps)


calls_met = lambda a, b: all(units(i, j, k, p, G, a) == u + n * G and units(i, j, k, p, G, b) == v + n * G for i, j, k, p, u, v, n in CALL_ROWS)
assert rows_met(G, ADDRESS) and not rows_met(G, 140) and not rows_met(2**16, ADDRESS) and calls_met(116, 124) and not calls_met(116, 125)
print("ok   control: the 42 rows Step, End and Whole return within a tenth, and are passed at addresses of 140 bits and at g = 2^16")
print("ok   control: 13 rows Call return exactly, and not at another address")
end = lambda i, j: max(paid(ends, i, j), paid(units, i, j))
blocks = lambda i, j: max(sum(2 * takes(i, k) / G for k in kinds) for kinds in SHARED[j])
show = lambda xs: ", ".join(f"{x:,.2f}" for x in xs)
print("factors for", ", ".join(PROBLEMS))
for j, name in enumerate(KINDS):
    print(f"{name}: a block", show(1 + 2 * takes(i, j) / G for i in range(3)) if j != 1 else "none", "| an end", show(1 + end(i, j) for i in range(3)),
          "| an end with the blocks that it also takes in", show(1 + end(i, j) + blocks(i, j) for i in range(3)))
print("an end and a block of the same function, largest:", show(max(1 + end(i, j) + 2 * takes(i, j) / G for j in STEP_ROWS) for i in range(3)))
print("an end and all blocks, largest:", show(max(1 + end(i, j) + blocks(i, j) for j in range(5)) for i in range(3)))
print("the same from Lean's rows:", show(max(max(END_ROWS[j][i], WHOLE_ROWS[j][i]) + max(sum(STEP_ROWS[k][i] - 10 for k in kinds) for kinds in SHARED[j])
                                             for j in range(5)) / 10 for i in range(3)))
for p in (2, 3, 5, 6, 9, 10, 100, PARTS[3]):
    late = lambda i, j: 1 + 2 * max(most(price, i, j, p) for price in ((ends,) if j == 1 else (ends, units))) / G + blocks(i, j)
    print(f"block {p:,} of an answer squeezed later for one permutation, with all blocks, largest:",
          show(max(late(i, j) for j in range(5) if p <= PARTS[j]) for i in range(3)))
