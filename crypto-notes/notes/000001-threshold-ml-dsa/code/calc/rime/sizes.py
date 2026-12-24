"""Bytes of key generation at the busiest party, of the recovery data and of a repair parcel, from the lengths of the specification.

The table leaves out acknowledgements, as Table 3 of specs/rime-variants.md does.

Run: python3 sizes.py
"""
import itertools
import math
from _table import control, rows

IDENTITY, SIGNATURE, KEM = 2592, 4627, 1568


def sizes(kind, level, t, n, name=4, digest=64):
    """kind is pairs (pair keys in the box), seeds (keys from seeds) or open. It gives (sent, recovery data, parcel)."""
    image, held = 736 * (6 if level == 65 else 8), math.comb(n - 1, t - 1)
    sets = [set(U) for U in itertools.combinations(range(1, n + 1), t - 1)]
    dealt = {i: [U for U in sets if min(set(range(1, n + 1)) - U) == i] for i in range(1, n + 1)}
    ids = lambda i: {"pairs": digest * (n - i + 1), "seeds": digest * len(dealt[i]), "open": digest + IDENTITY}[kind]
    box = digest + 32 * (held + {"pairs": n, "seeds": 0, "open": 1}[kind])

    def sent(i):
        above, m = n - i, len(dealt[i])
        first = 32 + (96 if kind == "seeds" else digest) + digest * above
        third = digest * above + ids(i) + digest * min(m, 1) + image * m
        private = sum(KEM + 32 * sum(j not in U for U in dealt[i]) for j in range(i + 1, n + 1))
        return first + KEM + 32 + SIGNATURE + third + private + 48 * min(m, 1) + box + SIGNATURE

    public = 96 + image * len(sets) + sum(ids(i) for i in dealt)
    data = 4 + 5 + name + IDENTITY * n + digest + public + n * (box + SIGNATURE)
    return max(map(sent, dealt)), data, 2 + KEM + 32 * math.comb(n - 2, t - 1) if kind == "seeds" else None


print("form | T of N | key generation, B sent | recovery data, B | parcel, B")
for kind, table in [("pairs", "STOCK_65"), ("pairs", "STOCK_87"), ("seeds", "STOCK_65"), ("seeds", "ESTIMATES_65"), ("seeds", "ESTIMATES_87")]:
    for r in rows(table):
        if kind == "pairs" or r.n > r.t:
            print(f"{kind}, {table} | {r.cell} |", " | ".join(str(x or "-") for x in sizes(kind, r.level, r.t, r.n)))

# The rows bytes-keygen and store of benchmarks/rows, for a group name of four bytes. A row adds the acknowledgement to key generation.
# A party stores its seed and the confirmed data, which add 15 bytes and N acknowledgements to the recovery data.
ROWS = {("pairs", 65, 2, 3): (28393, 50062), ("pairs", 65, 3, 5): (50089, 106650), ("pairs", 87, 3, 5): (58921, 121370),
        ("seeds", 65, 3, 5): (50025, 105530), ("seeds", 65, 5, 7): (94601, 243750), ("seeds", 65, 7, 10): (418121, 1087000),
        ("seeds", 87, 7, 10): (541769, 1396120), ("open", 65, 3, 5): (52297, 118330)}
PARCELS = {(65, 3, 5): 1666, (65, 5, 9): 2690, (65, 7, 10): 2466, (87, 7, 10): 2466}  # lengths that the crate gave; no row holds them
as_row = lambda x, **more: (sizes(*x, **more)[0] + SIGNATURE, 32 + 15 + sizes(*x, **more)[1] + x[3] * SIGNATURE)
assert all(as_row(x) == y for x, y in ROWS.items()) and all(sizes("seeds", *x)[2] == y for x, y in PARCELS.items())
print(f"with acknowledgements of {SIGNATURE} B, {len(ROWS)} cases equal the measured rows; {len(PARCELS)} parcels equal the lengths that code/rime gave")
control("another length of digests", not any(a == b for x, y in ROWS.items() for a, b in zip(as_row(x, digest=48), y)))
