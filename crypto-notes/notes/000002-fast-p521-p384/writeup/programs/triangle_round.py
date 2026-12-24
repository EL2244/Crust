#!/usr/bin/env python3
"""A product in two lanes of a round shaped like a square. Lanes hold U; V is U with the two lanes of a product swapped, doubled in lanes that square.
Column i + j takes U_i V_j for i < j, and the diagonal once (masked off the second lane of a product). The two lanes are added afterwards."""
import random
def round_(U, pairs, n, w, mask=True):       # U[lane] = limbs; pairs: first lanes of products
    L = len(U); swap = {l: l for l in range(L)}
    for l in pairs: swap[l], swap[l + 1] = l + 1, l
    col = [[0] * (2 * n - 1) for _ in range(L)]; steps = 0
    for i in range(n):
        for j in range(i, n):
            steps += 1
            for l in range(L):
                v = U[swap[l]][j]
                if i < j: col[l][i + j] += U[l][i] * (2 * v if swap[l] == l else v)
                elif not (mask and l - 1 in pairs): col[l][i + j] += U[l][i] * v
    return [sum(c << w * k for k, c in enumerate(x)) for x in col], steps
random.seed(3)
for n, w in ((8, 48), (11, 48)):
    val = lambda x: sum(c << w * k for k, c in enumerate(x)); bad = 0
    for _ in range(200):
        U = [[random.getrandbits(w + 2) for _ in range(n)] for _ in range(4)]; a, b, c, d = map(val, U)
        r, s = round_(U, [0], n, w); assert s == n * (n + 1) // 2 and (r[0] + r[1], r[2], r[3]) == (a * b, c * c, d * d)
        r, _ = round_(U, [0, 2], n, w); assert (r[0] + r[1], r[2] + r[3]) == (a * b, c * d)
        r, _ = round_(U, [0], n, w, mask=False); bad += r[0] + r[1] != a * b
    assert bad == 200, "control: diagonal twice"
print("ok: [M,S,S] and [M,M] in 36 or 66 limb steps, the count of a square (a product takes 64 or 121); control fails")
