"""The cost of wallets that fall silent at step 8, and the values of the bounds in Sections D.2 and E.3."""

from math import comb, log2
from params import cost

n, size, t, e = 128, 8, 20, 5
CALLS, BYTES = t * (5 + e), t * (232 + 64 + 64 * e - 32)  # saved on a dead slot


def proof(groups, live, s=2350, seeded=0):
    c = cost(n, groups, s, seeded)
    return c["calls"] - (n - live) * CALLS, c["bytes"] - (n - live) * BYTES


def retry(g, d):
    """d defectors in g groups: the first proof, and a second one for the slots of the dead groups"""
    a = proof(n // size, n - size * g)
    b = proof(size * g, size * g - d) if size * g > d else (0, 0)
    return [(x + y) / (n - d) for x, y in zip(a, b)]


def rerun(g, d):
    """one proof, in groups of one if anybody defected"""
    return [x / (n - d) for x in proof(n if d else n // size, n - d)]


show = lambda c: "calls %.1f bytes %.0f" % tuple(c)
print("per accepted wallet, n=128, groups of 8")
print("no defector:", show(rerun(0, 0)))
print("one defector, retry:", show(retry(1, 1)))
print("one defector, full rerun:", show(rerun(1, 1)))
print("retry with 16 defectors in 16 groups: calls %.0f" % proof(n, n - 16)[0])

q = 0.01
law = {(0, 0): 1.0}  # (dead groups, defectors)
for _ in range(n // size):
    new = {}
    for (g, d), w in law.items():
        for j in range(size + 1):
            key = (g + (j > 0), d + j)
            new[key] = new.get(key, 0) + w * comb(size, j) * q**j * (1 - q) ** (size - j)
    law = new
print("independent 1%% loss: some wallet is lost with probability %.3f" % (1 - law[0, 0]))
for name, f in (("retry", retry), ("full rerun", rerun)):
    rows = [(w, f(g, d)) for (g, d), w in law.items() if d < n]
    print("mean with", name + ":", show([sum(w * c[i] for w, c in rows) for i in (0, 1)]))
print(
    "groups of 1, seeded: calls %.1f, with one defector %.1f"
    % (proof(n, n, 2530, 1)[0] / n, proof(n, n - 1, 2530, 1)[0] / (n - 1))
)

eps, N, Q, H = 2**-128.1, 996300, 2**30, 2.0**256
T = 2.0**126
b = T * eps + 2 * (T + 7 * N * Q) ** 2 / H + (2 * Q * T + N * Q * Q) / H
print("Theorem 2(b) at Q = 2^30, T = 2^126: %.2f" % b)
print("Theorem 2(c) at Q = 2^30 reaches 1/2 at T = 2^%.1f" % -log2(2 * (Q + 1) * eps))
print("10 T^2 eps reaches 1 at T = 2^%.1f" % (-log2(10 * eps) / 2))
T = 2.0**64
seeds = 4 * T * T / (2**256 // Q) + Q * Q / (2 * H)
delta = 2 * 0.5 * (H * 2.0**-482) ** 0.5  # twice the mean, at 512 bits of salt
print("seeded wallets, Q = 2^30, T = 2^64: seeds 2^%.1f, salts 2^%.1f" % (log2(seeds), log2(Q * 2**20 * delta)))
