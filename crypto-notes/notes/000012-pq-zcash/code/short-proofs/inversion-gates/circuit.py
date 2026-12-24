#!/usr/bin/env python3
"""What the two verifiers would cost inside a circuit, in AND gates, with XORs free.

The unit is one BLAKE3 compression. A field product has two prices: by evaluation at points of the field
of 256 elements, which needs the fewest ANDs, and by Karatsuba's method, which needs far fewer XORs."""
from math import ceil

CALL = 7 * 8 * 6 * 32            # 336 additions of 32-bit words
SBOX, BYTE = 32, 27              # an AES S-box (Boyar and Peralta); a product of two bytes
blocks = lambda n: ceil(n / 64)  # calls that absorb or produce n bytes


def show(title, rows):
    print(title)
    for name, count, low, high in rows:
        print(f"  {name:58}{count:8,}{count * low / CALL:9,.0f}{count * high / CALL:9,.0f}")
    print(f"  {'total':66}", *(f"{sum(r[1] * r[i] for r in rows) / CALL:8,.0f}" for i in (2, 3)))


# The gate proof. Leaves are numbered by their offset from the closed one, so that the sums of the opened vectors are linear.
n, k, depth, rows, check, column = 114, 72, 3, 23, 29, 397
cells, terms, copies = 1309, 32, 32
inner = sum(2**i - 1 for i in range(depth))  # opened seeds above the leaves
leaves = 2**depth - 1
K = (31 * BYTE, 3**7)                        # a product in K
SHORT = (31 * BYTE, 2 * 3**6)                # an element of K times a 40-bit entry
calls = {
    "leaves": n * leaves, "root": blocks(n * 2**depth * 32),
    "corrections, all hashed and then selected": (n - k) * blocks(column),
    "statement and digests of corrections": blocks(256) + blocks((n - k) * 32),
    "key of the check": blocks(2 * rows * 16), "check": blocks(n * check) + blocks(k * check) + 1,
    "differences": blocks((cells + 1) * 16), "top challenges": blocks(307 * 16),
    "section B": blocks(copies * 16) + 1 + 7 + 1 + 2 + 2 + 5 + 1 + 2 * blocks(128 * 16),
    "fold and opening": 5 + blocks(k * 16) + blocks(n * 16) + 1, "last challenge": 2,
}
products = {
    "hashes and combination of the columns": 3 * n * rows,
    "weights of cells, and their use on the differences": cells + 12 * 31 + cells,
    "fold of the weights": (rows + 1) * k,
    "terms of step 4 and checks of step 5": 512 + terms * 128 + 256,
    "weights of the glue": 288 + 1216 + 320 + 2 * (3 * 224 + 320 + 51 + 102),
}
print("Gate verifier: hash calls", sum(calls.values()), calls)
print("Gate verifier: products in K", sum(products.values()), products)
proof = [
    ("AES blocks", n * (2 * inner + leaves * ceil(column / 16)), 160 * SBOX, 160 * SBOX),
    ("AES key schedules", n * (inner + leaves), 40 * SBOX, 40 * SBOX),
    ("hash calls", sum(calls.values()), CALL, CALL),
    ("products in K", sum(products.values()), *K),
    ("sums of 128 elements of K selected by bits (Lemma 5(c))", cells, 128 * 128, 128 * 128),
    ("bytes times a leaf label", (n - k) * column + n * (check + 16), 8 * depth, 8 * depth),
    ("swaps and selections of digests", n * depth * 2**(depth - 1) + n - k, 256, 256),
]
table = [
    ("hash calls for the digest of the table", blocks(96 * 160 * 21 + 320 * 16), CALL, CALL),
    ("products with entries of 128 bits", 96 * 160 + 320, *K),
    ("products with entries of 40 bits", 94 * 160, *SHORT),
]
show("Gate verifier without the table: count, then calls at the two prices", proof)
show("The table", table)
show("Gate verifier", [("without the table", 1, *(sum(r[1] * r[i] for r in proof) for i in (2, 3))),
                       ("the table", 1, *(sum(r[1] * r[i] for r in table) for i in (2, 3)))])

# The streamed proof.
trees, groups, bits = 69, 9, 3136
show("Streamed verifier", [
    ("hash calls", trees * 29 + 8 * 11 + 9 + 4, CALL, CALL),
    ("products in K1 with a key of 17 bytes", trees * 12 + groups * 18, 48 * BYTE, (2 * 3**4 + 32) * BYTE),
    ("products in E", groups * (2 * 320 + 8), 3 * BYTE, 3 * BYTE),
    ("bytes of round keys and outputs times D", groups * 11 * 32, 2 * BYTE, 2 * BYTE),
    ("products in K2", groups * 3, 15 * 3 * BYTE, 3**3 * 3 * BYTE),
    ("bits of c_j and R times a bit of the challenge", trees * 2 * (bits + 256), 1, 1),
    ("swaps of digests", trees * 4, 256, 256),
    ("AES key schedules", 2, 40 * SBOX, 40 * SBOX),
])
