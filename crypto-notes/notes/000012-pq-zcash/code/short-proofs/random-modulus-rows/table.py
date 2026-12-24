"""The parameter sets and sizes of Section 7: errors in exact arithmetic, rounded down, and bytes by witness size."""
from fractions import Fraction as F
from math import ceil, log2, sqrt
from errors import chk
from sizes import NN, lC, ladd

# name, mu, H, strata opened, strata, d, early challenge, A, r + 1, s, -log2 eps'
SETS = (
    ("set 1", 8, 1664, 60, 64, 256, 0, 18190, 3196, 854, 113.4),
    ("set 2", 8, 1612, 58, 64, 256, 0, 17403, 3344, 893, 114.2),
    ("set 2 with all its mask entries", 8, 1620, 59, 64, 256, 0, 17799, 3164, 845, 113.4),
    ("set 3", 4, 1614, 40, 64, 128, 0, 9583, 2297, 609, 113.6),
    ("mu = 2", 2, 1620, 31, 32, 128, 0, 5484, 1442, 383, 115.7),
    ("set 4", 8, 1616, 96, 128, 256, 1, 29415, 1488, 398, 113.5),
    ("early challenge, mu = 4", 4, 1621, 67, 128, 128, 1, 20796, 1051, 279, 113.4),
)
SMALL, LARGE = (6, 8000), (21, 17088)  # blocks of rows, bytes of encrypted signature
WITNESSES = ((3, 8000), SMALL, (9, 8000), (13, 8000), (17, 17088), LARGE, (29, 17088))

for name, mu, H, t, strata, d, early, A, rho, s, ep in SETS:
    print(f"{name}, -log2 eps' {ep}")
    chk(65536, t, mu, H, A, rho, s, d, F(int(2 ** (150 - ep)), 2 ** 30), early)
    size = lambda blocks, ct, node: NN(blocks, H, t, mu=mu, six=early, strata=strata, wcap=d, E1=113.2 if early else 119.46,
                                       E6=113.25, e7=110.952, ct=ct, true3=ct == 8000 or H != 1664, nb=node)
    assert (size(*SMALL, 64)["A"], size(*SMALL, 64)["s"]) == (A, s)
    print("   bytes at 3,6,9,13 blocks; K 128,256,512:", [size(*w, 64)["body"] for w in WITNESSES],
          "32 B nodes", [size(*w, 32)["body"] for w in (SMALL, LARGE)])

print("set A of the joint format, -log2 eps' 117.4")
chk(65536, 59, 8, 1620, 17685, 3218, 860, 256, F(6357376, 2 ** 20))

targets = dict(wcap=256, E1=119.46, E6=113.25, e7=110.952)
x = NN(21, 1664, 60, true3=0, **targets)
print("set 1: answer", 16 * x["s"], "bytes; calls of a check", x["calls"], "and", -(-2 * x["t"] // 25), "for hints")  # two places a point, 25 places a call
print("set 2 with a sumcheck in two variables, six rounds, large and small witness:",
      [NN(blocks, 1612, 58, ct=ct, two=1, **targets)["body"] for blocks, ct in (LARGE, SMALL)])

# separate values in place of the modulus: col = ((J + d)/q)^s, for the baseline's 119.46 bits at the sample
for name, mu, H, t, strata, wp, early, A, rho, s, ep in (SETS[0], SETS[1], SETS[3]):
    d = mu * H + 128 * mu
    b = [lC(65536, d + v) - lC(A - v, d) for v in range(1, rho + 1)]
    need = 2 * (ladd(b) + log2(65536 / 65535) + ep) + 119.46
    values = ceil(need / (128 - log2(d + 128 * mu + 2 * (rho - 1) + wp)))
    print(f"{name}: {values} separate values in place of {s}, or {16 * (values - s)} bytes more")

# bits of the same t queries at the agreement A of the theorem, and at two larger agreements
for mu, H, t, A, s in ((8, 1664, 60, 18190, 854), (8, 1612, 58, 17403, 893), (4, 1614, 40, 9583, 609)):
    k = mu * H
    d = k + 128 * mu
    print("A/k %.2f Johnson/k %.2f answer/k %.2f; bits at A %.2f, at half the distance %.1f, at the Johnson bound %.1f"
          % (A / k, sqrt(65536 / k), 8 * s / k, t * log2(65536 / (A - 1)), t * log2(2 * 65536 / (65536 + d)), t / 2 * log2(65536 / d)))
