#!/usr/bin/env python3
"""Nonzero matrix entries in the constraints of one BLAKE3 compression, for two choices of wires.

Every bit is a linear form over GF(2) in the wires, held as a bit mask, and constants are ignored.
An addition s = x + y has 31 constraints (x_i + c_i)(y_i + c_i) = c_i + c_{i+1}, and 31 new wires:
either the carries c_1..c_31, or the sum bits s_1..s_31, with c_i = x_i + y_i + s_i.
"""

CALLS = 1022  # hash calls of one verifier, from closing.out
PERMUTATION = (2, 6, 3, 10, 7, 0, 4, 13, 1, 11, 12, 5, 9, 14, 15, 8)


def entries(wires):
    """(new wires, constraints, nonzero entries) of one call."""
    count = {"wires": 0, "constraints": 0, "entries": 0}

    def fresh(n):
        count["wires"] += n
        return [1 << (count["wires"] - n + i) for i in range(n)]

    def xor(x, y):
        return [a ^ b for a, b in zip(x, y)]

    def add(x, y):
        new = [0] + fresh(31)
        c = new if wires == "carries" else [0] + xor(xor(x, y), new)[1:]
        for i in range(31):
            count["constraints"] += 1
            count["entries"] += sum(form.bit_count() for form in (x[i] ^ c[i], y[i] ^ c[i], c[i] ^ c[i + 1]))
        return xor(xor(x, y), c)

    def rotate(x, r):
        return x[r:] + x[:r]

    v = [fresh(32) for _ in range(8)] + [[0] * 32] * 8  # the key, then constants
    m = [fresh(32) for _ in range(16)]
    for _ in range(7):
        for step in range(8):  # four columns, then four diagonals
            a, b, c, d = (4 * row + (step + row * (step // 4)) % 4 for row in range(4))
            for half, (r1, r2) in enumerate(((16, 12), (8, 7))):
                v[a] = add(add(v[a], v[b]), m[2 * step + half])
                v[d] = rotate(xor(v[d], v[a]), r1)
                v[c] = add(v[c], v[d])
                v[b] = rotate(xor(v[b], v[c]), r2)
        m = [m[i] for i in PERMUTATION]
    return count["wires"], count["constraints"], count["entries"]


for wires in ("carries", "sum bits"):
    n, rows, total = entries(wires)
    assert (n, rows) == (11184, 10416)
    print(
        f"{wires} as wires: {n} wires, {rows} constraints, {total / rows:.0f} entries per constraint,"
        f" {total} per call, {total * CALLS:.1e} for {CALLS} calls"
    )
