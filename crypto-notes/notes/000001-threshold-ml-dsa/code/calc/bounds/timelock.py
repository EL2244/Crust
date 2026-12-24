"""Numbers for proofs/lower-bounds/timelock.md: the horizon of a black-box KEM, and far keys.

Run: python3 timelock.py   (with --controls, a changed constant must fail its check)
"""
import sys
from fractions import Fraction as F
from math import ceil, floor, log, log2


def bits_per_view(lam, length):
    return length - 1.5 * lam - 1


def width(eps, n):
    return eps * (n + 1) + 1


def lower(eps, D, U, const=0.0861):
    return (log2(width(eps, D) / width(eps, U)) - const) / eps


def ahead(eps, D, j, s=2):
    return min(D + floor(eps * D), 2**j - s + ceil((2 ** (j + 1) - 1) / eps))


def binary(eps, D, U, s=2):
    return float(sum(F(max(ahead(eps, D, j, s) - U, 0), 2 ** (j + 1)) for j in range(200)))


def misses(eps, D, s):
    """Pairs (view, delay) that the binary schedule does not serve, over 2D views."""
    def lead(x):
        return ahead(eps, D, (x & -x).bit_length() - 1, s)
    return sum(
        not any(x - lead(x) <= y for x in range(y + d, y + d + floor(eps * d) + 1))
        for y in range(1, 2 * D) for d in range(1, D + 1))


def best_tree(G, L0):
    """Least sum of (gap - L0)+ over the inner nodes of a binary tree on G unit gaps."""
    c = [0, 0]
    for g in range(2, G + 1):
        c.append(max(g - L0, 0) + min(c[a] + c[g - a] for a in range(1, g // 2 + 1)))
    return c


def tree_ok(k, G=300):
    return all(c >= g * log2(g / (k * L0)) + L0 - 1e-9
               for L0 in (1, 2, 4, 8, 16) for g, c in enumerate(best_tree(G, L0)) if g >= L0)


if "--controls" in sys.argv:
    assert misses(F(1, 4), 64, 3) > 0 and not tree_ok(1.95)
    print("controls fail as they should")
    sys.exit()

for name, k, key in (("ML-KEM-768", 3, 1184), ("ML-KEM-1024", 4, 1568)):
    length = floor(256 * k * log2(3329) + 256)  # well-formed keys: 256 k residues and a 32-byte seed
    b = bits_per_view(256, length)
    print(f"{name}: {length} bits of key, {b:.0f} bits a view, {0.99 * b / 8:.0f} B at a loss of 1%, key {key} B")
assert floor(0.99 * bits_per_view(256, 9242)) == 8768
print(f"864,000 views: at least {floor(864000 * 8768 / 8e7) / 100:.2f} GB; announced ML-KEM-768 keys {864000 * 1184 / 1e9:.2f} GB")
kappa = ceil(1536 * log2(5) + 256)  # all s, e with coefficients in [-2, 2], and a matrix seed
print(f"expanded keys: {kappa} bits of secret key, {floor(0.99 * (9242 - kappa - 129) / 8)} B a view at a loss of 1%")
assert (kappa, floor(0.99 * (9242 - kappa - 129) / 8)) == (3823, 654)
wide = ceil(1536 * log2(7) + 256)  # coefficients in [-3, 3]
assert (wide, floor(0.99 * (9242 - wide - 129) / 8), (9242 - 1) // 2) == (4569, 562, 4620)
wider = [ceil(1536 * log2(2 * c + 1) + 256) for c in (4, 26, 27)]  # the written proof, which needs no kappa < L/2
assert (wider[0], floor(0.99 * (9242 - wider[0] - 129) / 8)) == (5126, 493) and wider[1] + 129 < 9242 < wider[2] + 129
print(f"coefficients up to 3: {wide} bits, {floor(0.99 * (9242 - wide - 129) / 8)} B a view; sparse up to {(9242 - 1) // 2} bits")
c = log2(log(2)) - 1 + 1 / log(2)
assert -0.0861 < c < -0.0860
print(f"constant of the far-key bound: {c:.5f}")
assert misses(F(1, 4), 64, 2) == 0 and misses(F(1, 8), 64, 2) == 0 and tree_ok(2)
print("U, eps, D: lower bound, at changes of committee (E = U), binary schedule")
for U, eps, e in ((864000, F(1, 4), 27), (864000, F(1, 4), 40), (864000, F(1, 4), 64), (864000, F(1, 32), 64),
                  (36000, F(1, 4), 64)):
    lo, ch, up = lower(eps, 2**e, U), lower(eps, 2**e, 2 * U - 1), binary(eps, 2**e, U)
    assert ch < lo < up
    print(f"{U}, {eps}, 2^{e}: {floor(lo * 10) / 10}, {floor(ch * 10) / 10}, {up:.1f}")
ratios = [(eps, binary(eps, 2**64, 864000) / lower(eps, 2**64, 864000)) for eps in (F(1, 32), F(1, 4), F(1), F(4))]
assert all(abs(r / (1 + eps / 2) - 1) < 0.06 for eps, r in ratios)
print("binary schedule over lower bound at 864000 and 2^64:", ", ".join(f"{r:.2f} at eps = {eps}" for eps, r in ratios))
s = -log2(2.0**-256 + 2.0 ** (64 - 256))
print(f"posted ciphertext, 32-byte message, 2^64 calls: {s:.0f} bits; 67 parties: {67 * s / 8:.0f} B")
