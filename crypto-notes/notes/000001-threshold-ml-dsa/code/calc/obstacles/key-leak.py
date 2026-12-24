"""Numbers of the notes on the resharing leak and the other ways to lose a shared key.

Run: python3 key-leak.py
It uses the standard library alone. Each line gives a label and a value, in the order of the text.
The two demonstrations at the end follow one coefficient (the split run) or one ring element (a nonce answered
twice), with seeded draws, and print whether the secret came out.
"""
import math
import random
from fractions import Fraction

Q = 8380417                      # the modulus of ML-DSA (FIPS 204)
P = 240 * Q * 2**13 + 1          # the prime in which the engine adds words (ideas/across/key-leaks.md)

# The engine's prime, and why the wrap changes a point by one.
print("P bits:", P.bit_length())
print("P mod q:", P % Q)
print("log2 of P/2:", f"{math.log2(P / 2):.1f}")

# Bits an approval gives when a run shifts m coefficients and an approval allows 64 runs: a run passes with
# chance 2^-m, and a passed run gives one bit for each shifted coefficient
# (ideas/across/key-leaks.md).
RUNS = 64
def bits(m):
    return m * (1 - (1 - Fraction(1, 2**m)) ** RUNS)
best = max(range(1, 12), key=bits)
print("bits an approval, m = 5:", f"{float(bits(5)):.2f}")
print("best m:", best)
# The same when m may change from run to run: the best mean with n runs left, from that with n - 1.
left = 0.0
for _ in range(RUNS):
    left = max(m / 2**m + (1 - 1 / 2**m) * left for m in range(1, 12))
print("bits an approval, m chosen for each run:", f"{left:.2f}")

# A ternary key in ML-DSA-87's format: a run aimed at three arcs passes with chance 1/3 for each of three shifted
# coefficients, so it passes with chance 1/27, and a pass names all three
# (ideas/across/key-leaks.md).
coeffs = 3 * (1 - (Fraction(26, 27)) ** RUNS)
L87, N = 7, 256                  # s1 has l = 7 polynomials of 256 coefficients in ML-DSA-87
print("ternary coefficients an approval:", f"{float(coeffs):.1f}")
print("coefficients of s1 in ML-DSA-87:", L87 * N)
print("approvals for all of s1, about:", int(round(L87 * N / float(coeffs), -1)))

# Demonstration 1: the split run (ideas/across/key-leaks.md). A refresh of a key shared
# 2 of 3 at points 1, 2, 3, with dealers 1 and 2 and receivers 1, 2, 3. Party 2 is corrupt. The coordinator opens
# the run toward receiver 3, which reveals receiver 3's pads and so its points, and commits it toward the dealers.
# Later, receiver 3's host key leaks, the coordinator forges its consent, and the dealers publish their offsets.
rng = random.Random(20261202)
inv = lambda a: pow(a % Q, Q - 2, Q)
s = rng.randrange(-4, 5) % Q                          # one key coefficient
slope = rng.randrange(Q)
old = {j: (s + slope * j) % Q for j in (1, 2, 3)}     # old shares on a line with value s at 0
L = {1: 2, 2: Q - 1}                                   # weights of points 1 and 2 at 0
lines = {i: (rng.randrange(Q), rng.randrange(Q)) for i in (1, 2)}   # each dealer's fresh line (value at 0, slope)
at = lambda i, j: (lines[i][0] + lines[i][1] * j) % Q
offset = {i: (L[i] * old[i] - lines[i][0]) % Q for i in (1, 2)}   # published after the forged consent
# The coalition knows: party 2's old share and line, dealer 1's point at 2 (party 2 receives it), dealer 1's point
# at 3 (the opened run shows receiver 3's pad, and the word was on the wire), and the offsets.
known_12, known_13 = at(1, 2), at(1, 3)
phi1_0 = (3 * known_12 - 2 * known_13) % Q                   # a line through its values at 2 and 3, read at 0
s_found = (offset[1] + phi1_0 + L[2] * old[2]) % Q            # L1 s1 = o1 + phi1(0), and s = L1 s1 + L2 s2
print("split run: key coefficient found:", s_found == s)

# Demonstration 2: a nonce answered twice (ideas/across/key-leaks.md).
# Two responses z = y + c s and
# z' = y + c' s on one nonce y give (c - c') s, and c - c' is invertible in the ring for most pairs, so s follows.
# The ring is Z_q[X]/(X^256 + 1); c and c' have 49 nonzero coefficients of +1 or -1, as in ML-DSA-65.
def mul(a, b):
    r = [0] * N
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                k = i + j
                if k < N:
                    r[k] = (r[k] + x * y) % Q
                else:
                    r[k - N] = (r[k - N] - x * y) % Q
    return r
def challenge():
    c = [0] * N
    for i in rng.sample(range(N), 49):
        c[i] = rng.choice((1, Q - 1))
    return c
def solve(c, z):
    """Solves c s = z in the ring by Gaussian elimination on the negacyclic matrix of c."""
    rows = [[0] * N + [z[i]] for i in range(N)]
    for j in range(N):                            # column j is c times X^j
        col = [(-x) % Q for x in c[N - j:]] + c[:N - j] if j else c[:]
        for i in range(N):
            rows[i][j] = col[i]
    for j in range(N):
        p = next(i for i in range(j, N) if rows[i][j])
        rows[j], rows[p] = rows[p], rows[j]
        f = inv(rows[j][j])
        rows[j] = [(x * f) % Q for x in rows[j]]
        for i in range(N):
            if i != j and rows[i][j]:
                g = rows[i][j]
                rows[i] = [(x - g * y) % Q for x, y in zip(rows[i], rows[j])]
    return [rows[i][N] for i in range(N)]
s_poly = [rng.randrange(-4, 5) % Q for _ in range(N)]
y = [rng.randrange(-2**19 + 1, 2**19 + 1) % Q for _ in range(N)]
c1, c2 = challenge(), challenge()
z1 = [(a + b) % Q for a, b in zip(y, mul(c1, s_poly))]
z2 = [(a + b) % Q for a, b in zip(y, mul(c2, s_poly))]
diff_c = [(a - b) % Q for a, b in zip(c1, c2)]
diff_z = [(a - b) % Q for a, b in zip(z1, z2)]
print("nonce answered twice: share found:", solve(diff_c, diff_z) == s_poly)
