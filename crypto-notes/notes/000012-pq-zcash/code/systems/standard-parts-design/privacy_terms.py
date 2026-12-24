"""The terms ab, P_sig and P_obj of Theorem P (C.4), at the counts of C.7.

BLAKE2b, KMAC256, SHAKE256 and BLAKE3 are taken as ideal, as in the rest of C.7.
"""
from fractions import Fraction
from functools import lru_cache
from math import e, log2

p, Q = 2.0**-256, 2**192
n, U = 2.0**40, 2.0**30
ns, nA = 8 * n, 32 * n


def show(name, *values):
    print(f"{name:62}" + "".join(f"{v:9.1f}" for v in values))


# ab. An attempt to prove is abandoned if its challenges are not good (G.5), if
# the verifier would reject a challenge (G.3), or if grinding finds no nonce.
#
# The weights of L2 contain every monomial in v uniform elements of F, times one
# factor. With V the span over F_2 so far and r the next element, V + rV falls j
# or more short of min(2 dim V, 192) with probability at most
# (2^d - 1)^2 / ((q - 1)(2^j - 1)), for d = dim V if 2 dim V <= 192 and the
# codimension of V otherwise. This is Markov's inequality on the number of nonzero
# points that V shares with rV, or that their annihilators share.
@lru_cache(None)
def span_fail(steps, dim=1):
    if dim == 192:
        return Fraction(0)
    if dim << steps < 192:
        return Fraction(1)
    d, best = min(dim, 192 - dim), min(2 * dim, 192)
    total = last = span_fail(steps - 1, best)
    for j in range(1, best - dim + 1):
        now = span_fail(steps - 1, best - j)
        total += min(1, Fraction((2**d - 1) ** 2, (Q - 1) * (2**j - 1))) * max(0, now - last)
        last = max(last, now)
    return min(total, Fraction(1))


def lg(x):
    return log2(x.numerator) - log2(x.denominator)


def attempt_fails(R, k0, levels, m_last, lane, pinned):
    rows = R.bit_length() - 1                       # a full cube of rows below R
    span2 = span_fail(rows + 5) + Fraction(k0 - rows, Q)
    spanK = 4 * Fraction(1, 2**128) ** 3 + Fraction(k0 - 4, Q)  # fails only if three of four lie in K
    zero = 3 + k0 + 64 + sum(levels) + m_last       # the lambdas, eq(r'', eta*), z, sum rounds
    if lane:
        zero += 1 + 2 * lane + 8 * (4 + lane)
    fail = span2 + spanK + Fraction(zero, Q)
    if pinned:
        fail += Fraction(1, 2**64) + Fraction(32, Q)
    return span2, fail


print("log2 of the chance that one attempt to prove is abandoned: the span over F_2, and in all")
grind = 1 - 256 * log2(e)                        # two levels, 2^(g+8) nonces each
fails = {}
for name, shape in (("P", (25, 5, [3], 8, 0, False)), ("A, r = 3", (52, 6, [5], 9, 16, False)),
                    ("P with a seeded pin", (25, 5, [3], 8, 0, True))):
    span2, fails[name] = attempt_fails(*shape)
    show("  " + name, lg(span2), lg(fails[name]))
show("  no nonce below 2^(g+8), at either level", grind)
dist = [Fraction(1)] + [Fraction(0)] * 59           # Out, as in signature_check.py
for _ in range(128):
    take = [x * Fraction(197 + t, 256) for t, x in enumerate(dist)]
    dist = [dist[t] - take[t] + (take[t - 1] if t else 0) for t in range(60)]
sign = sum(dist) + Fraction(1, 2**256)              # and a loop cut at FIPS 204's 814 iterations
show("one attempt to sign is abandoned", lg(sign))
ab = max(sign, fails["P"], fails["A, r = 3"]) ** 8
show("ab, and 2 n_s ab", lg(ab), lg(ab) + log2(2 * ns))
show("2 n_s ab with a seeded pin", 8 * lg(fails["P with a seeded pin"]) + log2(2 * ns))
show("2 n_s ab if the device made one attempt only", lg(sign) + log2(2 * ns))

# P_sig, for N = 15 U keys and at most 8 * 3 * n_s runs of Sign.
N, S = 15 * U, 24 * ns
pairs = N * N / 2
terms = {
    "two keys share kd (equal xi, rho or digest)": 3 * pairs * p,
    "an upgrade word equals another, or a kd": 3 * pairs * p,
    "two names give one rnd": S * S / 2 * p,
    "other equal signatures (equal tr, mu or c, 64 bytes each)": 3 * S * S / 2 * p * p,
}
print("log2 of the parts of 2 P_sig that need no work")
for name, v in terms.items():
    show("  " + name, log2(2 * v))
# With mu fixed and rnd different, z is uniform on its range given c.
show("  the same z from another rnd", log2(S * S) - 7 * 256 * log2(2 * (2**19 - 120) - 1))
show("  in all", log2(2 * sum(terms.values())))
show("bits at which a vk of the adversary's meets a kd (cl., qu.)",
     -log2(2 * N * p), -log2(2 * 8 * N * p) / 2)

# P_obj. Each object sends its own key a, of R + 10 uniform words (G.3, step 0).
show("log2 of 2 P_obj", log2(nA * nA) - 64 * (25 + 10))
