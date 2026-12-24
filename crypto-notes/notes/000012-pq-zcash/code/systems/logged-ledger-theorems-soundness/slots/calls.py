# calls.py: calls of Check for a group with its approval proof, by capacity, and the least j of 31, 35, 36 whose slot holds them.
# The count follows the formats, and gives the three counts that slots.py reads off the library.
def calls(K):
    polynomials, rows = 12 + 91 * K // 32, 4 * (1 + K // 32) + 1
    blocks = lambda lanes: lanes // 17 + 1
    column = blocks(18 + (polynomials + 3) // 4)
    messages = [60, 4 + 1280, 4 + 632, 4 + 312, 4 + 2 * (5 * rows - 4), 4 + 2 * (1624 + 93 + rows), 4 + 1752, 526]
    return 40 * (column + 10) + sum(map(blocks, messages)) + 5 + 21 + 6 + 351

assert [calls(K) for K in (128, 256, 512)] == [1553, 1764, 2227]
for K in range(128, 608, 32):
    print(K, calls(K), next((j for j in (31, 35, 36) if calls(K) <= 64 * j), 'none'))
