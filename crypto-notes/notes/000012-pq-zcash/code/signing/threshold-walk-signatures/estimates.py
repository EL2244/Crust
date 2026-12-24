"""Derived figures of Sections B, D, F and G, from the cover term, costs.out, prove.out and the cycle rates of Section G."""

import re
from math import comb, log, log2
from cover_term import bits, nodes

L, H, W, G, DELTA = 96, 2, 6, 12, 4095
N = nodes(L, H, W)
NODE, CALL = 1750, 1200  # Cortex-M4 cycles per node with its secret, and per other compression
FMA = 424 * 3000 / 2674  # a field product, scaled as the compression is
costs = open("costs.out").read()
lists = lambda key: [[int(x) for x in m.split(",")] for m in re.findall(key + r"[^\[\n]*\[([^\]]*)\]", costs)]

r, p = 128, 4.0**-W
f = lambda g: 4.0**-g + (1 - 4.0**-g) * (r - 1) * p
print(
    f"three layers at r = 128 divide the bound by {1 / f(3):.1f} (one class of three) and {1 / f(1) ** 3:.1f} (outsider)"
)


def half(U, V, theta, cover):
    """log2 of the Q at which Theorem 4's bound reaches 1/2."""
    mu = min(1 + U * U * 2.0**-60, 3 + U**3 * 2.0**-124)
    a = U * theta * 2.0**-cover + mu * (2.0**-128 + (theta + 1) * 2.0**-167) + V * 2.0**-222
    b = 2.0**-255
    return -log2(a + (a * a + 2 * b) ** 0.5)


c = bits(L, H, W, 3, 2**11)
for u in (0, 11, 20, 30):
    print(
        f"Theorem 4, 2-of-3, q_1 = 2^10, V = 2^64, U = 2^{u}: the bound reaches 1/2 at Q = 2^{half(2 ** u, 2 ** 64, 1, c):.1f}"
    )
for lives in (2, 3):
    c = bits(L, H, W, 3, lives * 2**11)
    print(
        f"{lives} lives of 1,024 approvals, U = 1: cover term {c:.2f} bits, the bound reaches 1/2 at Q = 2^{half(1, 2 ** 64, 1, c):.2f}"
    )

quorums = [("2-of-3", 3, 1), ("3-of-5 triangle", 3, 10), ("3-of-5 square", 2, 10)]
quorums += [(f"{t}-of-{n} square", 2, comb(n, t - 1)) for t, n in ((4, 7), (5, 9), (6, 11))]
for name, psi, theta in quorums:
    print(f"setup formula, {name}: {((1 - 1 / psi) * N * (1 + theta / 3) + N / 4) / 1e6:.1f} million compressions")
print(
    f"table {16 * N / 1e6:.0f} MB, one layer of one instance {16 * 4 ** W / 1e3:.0f} kB (w = 6), {16 * 4 ** 5 / 1e3:.0f} kB (w = 5)"
)
print(f"setup on a Cortex-M4, 2-of-3: {(NODE * 2 * N / 3 + CALL * N / 4) / 1e9:.1f} billion cycles")
t = lists("labels received")[0][0] + lists("labels output")[0][0]
print(
    f"traffic per device {t / 1e6:.0f} MB: {t / 1e6 / 60:.1f} minutes at 1 MB/s, {t / 64e3 / 60:.0f} minutes at 64 kB/s"
)

fixed = lists("one digest per response")[0][1] - 1
p99 = log(0.01) / log(1 - 2.0**-G)
cyc = lambda calls: (CALL * calls + FMA * 3 * (DELTA + 1)) / 1e6
print(
    f"field product {FMA:.0f} cycles; longest visit {cyc(lists('per visit')[0][1]):.0f} million cycles on average, {cyc(fixed + p99):.0f} million at the 99th percentile"
)

lack = max(len(range(z, L - H, 3)) for z in range(3))
print(
    f"steering: {L - H} instance nodes on a path, at most {lack} of one class, 2^{2 * (H + W) + G} digests each, {DELTA + 1 + lack} approvals and 2^{log2(lack) + 2 * (H + W) + G:.0f} digests in all"
)
print(
    f"lives of 1,024 approvals: {DELTA // 1024} within the degree, {-(-(DELTA + 1 + lack) // 1024)} for the steering attack"
)
print(f"a node is unopened after 2^20 signatures with probability at most 2^{2 ** 20 * log2(1 - 4.0 ** -(H + W)):.2f}")

rooms = [int(x) for x in re.findall(r"room for (\d+)", open("prove.out").read())]
print("53 calls as a share of the room:", *(f"{100 * 53 / x:.1f}% of {x}" for x in rooms))
