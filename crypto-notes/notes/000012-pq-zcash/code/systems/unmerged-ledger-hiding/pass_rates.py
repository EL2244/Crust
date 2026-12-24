"""Evaluate Lemmas 1 to 3 of notes/systems/unmerged-ledger-hiding.md."""

from math import comb, log, log1p, log2

Q = 2**16

print("Lemmas 1 and 2 at the four shapes of ../unmerged-ledger/params.out")
print(" k1  k2   l   d   q  log2 of 1(a)      (G)   points  attempt  fails one in")
for k1, k2, l, q in [(24, 8, 31, 14), (16, 13, 33, 14), (40, 8, 47, 15), (56, 11, 78, 17)]:
    d = 8 * l - k1 * k2 - 1
    assert k1 + k2 - 13 >= q - 1
    n = 8 * l
    g0 = f"{16 * (2 * d - 1) + 1 + l * (log2(d) - 128):.1f}" if d > 0 else "never fails"
    g, points = 1 - 2 * n / Q, 1 - q * (n + q) / Q
    fail = (2 * n + 2 * q + 2 + comb(q, 2)) / Q  # the tests of gamma and of the points, in one attempt
    print(f"{k1:3} {k2:3} {l:3} {d:3} {q:3} {g0:>13} {g:8.5f} {points:8.5f} {1 - fail:8.5f} {1 / fail:13.1f}")

# Each bound grows with l, q, k0 and the ground bits, so take the largest.
l, q, k0 = 512, 32, 2**16
n = 8 * l
rounds = [  # name, nonce bytes, ground bits, probability that the tests fail
    ("samples", 2, 8, l / 2**64 + (8 * l * l + l) / 2**128),
    ("zeta", 2, 8, 1 / 2**64 + k0 / 2**128),
    ("gamma", 3, 12, 2 * (n + 1) / Q),
    ("points", 4, 20, 1 - (1 - (n + q) / Q) ** q),
]
print("\nLemma 3: log2 of the bound on running out of nonces, and the probability that the tests fail")
logs = []
for name, width, ground, fail in rounds:
    logs.append(2 ** (8 * width) * log1p(-(1 - fail) / 2**ground) / log(2))
    print(f"{name:8} {logs[-1]:9.2f} {fail:10.4g}")
top = max(logs)
print(f"{'sum':8} {top + log2(sum(2 ** (x - top) for x in logs)):9.2f}")
