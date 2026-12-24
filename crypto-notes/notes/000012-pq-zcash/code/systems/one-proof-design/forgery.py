"""The figures under Theorem B(ii) of Appendix A, and those of the twin."""
from math import log2, sqrt

import walk_bound as wb
from measured import measured
from walk_bound import budget, p

U, N_r, m_h, M_h = 2.0**30, 2.0**94, 2.0**13, 2.0**13.5
N, sigma = 2.0**512, 2.0**257
m, walk = 1536, 2.0**13           # a signature's walk: names of one class, and positions; it has 128 readings
l = N_r * M_h                     # closed calls
K = wb.K + 3 * N_r * m_h
# Passes 1 and 3 close rows of keys. Elsewhere a closed call hides at most the row of its 2^32 nonces.
# Assumption (closed calls) takes 4 v.
row, nonces = 4 * U * p, 4 * l * 2.0**32 / N
vs = (row, nonces, row, nonces)
e_h = (U * p, l * 2.0**-512, U * p, N_r * 2.0**-318.9)
passes = (1, 80, 1, 1)


def eta(R):
    return N_r * m_h * (4 * R + 3 * N_r * M_h) * p


def closing(T, C):                # the sums of D_2 and of b over the passes
    D2 = sum(k * (2 * T * sqrt(e) + 14 * T * sqrt(v) + sqrt(2 * T * C * v) + 3 * C * v + l * (T + C + l + sigma) / N)
             for k, e, v in zip(passes, e_h, vs)) + 2 * sqrt(N_r * T) * (95 + 33 * 2**5.5) * sqrt(p)
    b = [C * (e + 2 * v) for e, v in zip(e_h, vs)]
    b[0] += U * U * p
    b[2] += U * U * p
    b[3] += 128 * N_r * (C + l) * p
    return D2, b


def classical(C):                 # alpha = 2; the terms add without square roots
    D2, b = closing(0, C)
    return wb.classical(C) + C * C * p / 4 + C * (K - wb.K) * p + eta(C) + 3 * D2 + 3 * sum(k * x for k, x in zip(passes, b))


def quantum(T, C, last):          # last is the amplitude that stands for D_M and one-wayness
    D2, b = closing(T, C)
    root_b = sum(k * sqrt(x) for k, x in zip(passes, b))
    total = C * (K + 3 * (T + C / 2)) * p
    part_c = lambda theta, Lam, Y: (sqrt(2 * Lam * theta * m * C * Y * p), sqrt(2 * total) + sqrt(m * C * T * p)
                                    + sqrt(2 * min(T + 1, walk) * C * 128 * m * (C / theta + T) * p))
    phi = sqrt(wb.quantum(T, C, K=K, D=2 * D2 + 2 * root_b, planted=sqrt(eta(T + C)), untagged=part_c))
    return (phi + D2 + root_b + last)**2


print(f"v = 2^{log2(row):.1f} in passes 1 and 3, 2^{log2(nonces):.1f} in the others")
print(f"without one-wayness: 2^{budget(classical, 1)} calls; at no malicious call 2^{log2(classical(1)):.1f}")
for c in (74, 96):
    print(f"beside 2^30 queries and 2^{c} calls: 2^{log2(quantum(2.0**30, 2.0**c, 2.0**-64)):.1f}")

unit = [t * 1e6 / 2 / measured["blake3_call_ns"] for t in measured["sign_ms"]]   # the device signs twice
print(f"one signature takes 2^{log2(unit[0]):.1f} to 2^{log2(unit[1]):.1f} times a BLAKE3 call; we take 2^17")
t0 = N_r * 2.0**17
print(f"t_B starts at 2^{log2(t0):.0f}")
for name, ow in (("t/2^164 for one key", lambda t: U * t / 2.0**164), ("t/2^128 for one key", lambda t: U * t / 2.0**128),
                 ("t/2^128 for the game", lambda t: t / 2.0**128)):
    start = ow(t0)
    bits = budget(lambda C: classical(C) + ow(t0 + 4 * C), 1) if start < 1 else "vacuous"
    print(f"{name}: the term starts at 2^{log2(start):.0f}; bits {bits}")
print(f"the signing runs leave up to 2^{log2(l):.1f} entries; at 128 units for each entry:")
for name, ow in (("t/2^164 for one key", lambda t: U * t / 2.0**164), ("t/2^128 for the game", lambda t: t / 2.0**128)):
    bits = budget(lambda C: classical(C) + ow(t0 + 128 * (l + C)), 1)
    print(f"  {name}: the term starts at 2^{log2(ow(t0 + 128 * l)):.0f}; bits {bits}")
print(f"the twin: {budget(lambda C: classical(C) + U * U * p, 1)} / "
      f"{budget(lambda T: quantum(T, 2.0**104, U * sqrt(p)), 1)} bits, the second beside 2^104 calls")
