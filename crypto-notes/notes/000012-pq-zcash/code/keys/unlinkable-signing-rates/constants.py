# constants of the signing-history bounds
import math
from math import log, log2, ceil, e, sqrt

print("6e sqrt2 ln2 =", 6 * e * sqrt(2) * log(2), " 8e/160 =", 8 * e / 160)
# scales: tangent bound and normaliser, exact sums
worst = 0
for D in [1 + k * 0.37 for k in range(1, 4000)]:
    s = sum(max(0, log(D) - i * log(2)) for i in range(64))
    worst = max(worst, s / (log(sqrt(2) * D) ** 2 / (2 * log(2))))
print("tangent ratio max", worst)
worst = 0
for a in [0.01, 0.3, 0.9, 1, 1.5, 2.7, 10, 33.3, 200]:
    for D in [4.2, 6, 20, 100, 1000]:
        s = sum(log(1 + min(1, a / y)) for y in range(1, int(D * a) + 1))
        worst = max(worst, s / (a * log(2 * D)))
print("normaliser ratio max", worst)
# forger: calls / success
worst = 0
ws = 1
for lam in range(12, 400):
    for lz in range(0, 60):
        z = 2.0**lz
        N = math.floor(2.0**lam / (200 * lam * z * z * log(120 * lam)))
        if N < 1:
            continue
        h = lam * log(2) - log(160 * lam * z)
        if h <= 0:
            continue
        hp = h + 2 * log(2) + 1
        K = 2 * math.exp(hp)
        y = log(40 * lam)
        calls = (2 * N + K) * z + 2 * z * N * (1 + 2 * z * (y + 1)) + 2
        worst = max(worst, calls * lam / 2.0**lam)
        ws = min(ws, (1 / (4 * hp) - 1 / (40 * lam) - (K + N) * N * 2.0 ** (-2 * lam)) * lam)
print("calls const max", worst, "success const min", ws)
# main range: lam<=q, log^2 q<=lam/4
print("least lam with nonempty range", min(l for l in range(3, 2000) if log2(l) ** 2 <= l / 4))


def F(s, q, lam, z, Q0, qs):
    q = max(q, s)
    lN = min(log2(qs), lam - log2(200 * lam * z * z * log(120 * lam)))
    J = 1
    while True:
        n0 = ceil(max(1, 1.4 * Q0 * J / s))
        if log2(n0) + J > lN:
            return True
        if s * log2(16 * q * J / s) ** 2 < 2 * J * (lam - log2(160 * lam * z)):
            return False
        J += 1


for lam, q, z, Q0, lq in [
    (128, 2**17, 2**18, 2**20, 64),
    (256, 256, 2**12, 2**10, 64),
    (256, 256, 2**12, 2**10, 128),
    (1024, 2**16, 2**20, 2**20, 128),
    (4096, 2**32, 2**36, 2**20, 512),
]:
    s = 1
    while not F(s, q, lam, z, Q0, 2.0**lq):
        s += 1
    J = lq - log2(Q0)
    print(
        lam,
        log2(q),
        lq,
        "least s",
        s,
        "2 lam J/log^2 q",
        2 * lam * J / log2(q) ** 2,
        "one-time floor lam/log(q)",
        lam / log2(q),
    )
# sum identity for hash calls inside secure computation
import random

random.seed(1)
for _ in range(3):
    a = random.random() * 0.3
    b = random.random() * 0.3
    print(sum(((1 - b) ** i - (1 - a - b) ** i) / i for i in range(1, 200000)), log(1 + a / b))
# real threshold of s at one budget
s = 1.0
while not F(s, 2**17, 128, 2**18, 2**20, 2.0**64):
    s += 0.005
print('least real s', round(s, 3))
