#!/usr/bin/env python3
"""The worked example of Theorem A, and the depths and counts of the layered block."""
from math import ceil, comb, log2


def pinned_level(k, w, t, depth, grind, rho, A, mm):
    n, r, mu, q = t << depth, rho - 1, 1 << mm, 2**192
    assert A >= k + 3 * r + 1 and k % mu == 0
    theta = max(A, k + 3 * mu - 1 + r) - 1
    seeds = rho * (64 - log2(w)) - log2(comb(n, k + 2 * r + 1)) + log2(comb(A - rho, k + r))
    pinned, johnson = log2(n / theta), log2(n / (k - 1)) / 2
    print(f"pinned level: k = {k}, n = {n}, w = {w}, rho = {rho}, A = {A}, mu = {mu}, Theta = {theta}")
    print(f"  bits per query: {pinned:.2f} pinned, {johnson:.2f} at the Johnson bound")
    print(f"  {t} pinned queries do the work of {ceil(t * pinned / johnson)}")
    print(f"  round errors in bits: seeds {seeds:.2f}, zeta {log2((q - 2**128) / (r + k // mu)):.2f},"
          f" queries {grind - log2((theta / n) ** t + t / q):.2f} (with {grind} of grinding)")
    g, h, g2 = k + r, 3 * k // mu, k + 3 * mu - 1
    print(f"  words in the clear: g {g} + h {h} + g2 {g2} = {g + h + g2}, against {3 * k} for f")


def layered_block(P):
    """Follow the AND depth of every state bit through one BLAKE3 compression."""
    wires, advice = [0] * (P + 1), {"carry": 0, "rotation": 0}

    def xor(x, y):
        return [max(a, b) for a, b in zip(x, y)]

    def add(x, y):
        z, carry = [], 0
        for i in range(32):
            depth = max(x[i], y[i], carry)
            assert depth <= i % P  # the word is graded
            z.append(depth)
            if i < 31 and i % P < P - 1:
                carry = i % P + 1
                wires[carry] += 1
            elif i < 31:
                carry = 0
                advice["carry"] += 1
        return z

    def rotate(x, r, last=False):
        z = [x[(i + r) % 32] for i in range(32)]
        for i in range(32):
            if not last and (i + r) % P > i % P:
                z[i] = 0
                advice["rotation"] += 1
        return z

    v, m = [[0] * 32 for _ in range(16)], [0] * 32
    for step in range(14):  # column and diagonal steps alternate
        for j in range(4):
            a, b, c, d = (4 * row + (j + row * (step % 2)) % 4 for row in range(4))
            for r1, r2 in ((16, 12), (8, 7)):
                v[a] = add(add(v[a], v[b]), m)
                v[d] = rotate(xor(v[d], v[a]), r1)
                v[c] = add(v[c], v[d])
                v[b] = rotate(xor(v[b], v[c]), r2, last=step == 13 and r2 == 7)
    print(f"layered block, period {P}: {sum(advice.values())} advice bits"
          f" ({advice['carry']} carries, {advice['rotation']} after rotations)")
    print(f"  uncommitted wires by layer: {wires[1:P]}; AND gates in all: {sum(wires) + advice['carry']}")


# The last level of the first shape in code/shared/cell-prototype/counts.out.
pinned_level(k=224, w=48, t=17, depth=11, grind=20, rho=43, A=351, mm=4)
layered_block(4)
layered_block(8)
