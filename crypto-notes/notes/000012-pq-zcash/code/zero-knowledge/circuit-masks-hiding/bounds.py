# Terms of the hiding and binding bounds, sizes of salts and masks, and failure probabilities of the public test.
# Probabilities and query counts are printed as log2. U is the univariate protocol and M the multilinear one.
from math import log2

p = 2**31 - 2**24 + 1
lp = log2(p)
print('log2 p', lp)


# Theorem 13 for 2^lgQ proofs of R attempts, with n0 leaves, n1 tuples, sig-word digests and sw-word salts.
# Returns sqrt(2 Q R n0 delta), Q R eta, and the replacement R eta sqrt(2Q) for the latter when only outputs are shown.
def U(D, n0, n1, R, lgQ, sig, sw):
    ld = (sig - sw) * lp  # delta = p^(digest words - salt words)
    t1 = (1 + lgQ + log2(R) + log2(n0) + ld) / 2
    eta = log2(n1) - D * lp
    return round(t1, 2), round(lgQ + log2(R) + eta, 2), round(log2(R) + eta + (1 + lgQ) / 2, 2)


print('U D=5 Q=1    ', U(5, 3 * 2**18, 2**18, 4, 0, 9, 20))
print('U D=5 Q=2^40 ', U(5, 3 * 2**18, 2**18, 4, 40, 9, 20))


# M has the first term only. Prime: Q = 1 and 2^40. Binary: R = 4, R = 16, and R = 16 with Q = 2^40.
def M(n0, R, ld, lgQ=0):
    return round((1 + lgQ + log2(R) + log2(n0) + ld) / 2, 2)


print(
    'M prime',
    M(2**18, 4, -11 * lp),
    M(2**18, 4, -11 * lp, 40),
    ' binary',
    M(2**20, 4, 256 - 6 * 128),
    M(2**20, 16, 256 - 6 * 128),
    M(2**20, 16, 256 - 6 * 128, 40),
)
print('salt MB U', 3 * 2**18 * 20 * 4 / 1e6, ' M prime', 2**18 * 20 * 4 / 1e6, ' binary', 2**20 * 6 * 16 / 1e6)

# The running example: t queries, extension degree D, d quotient chunks, N rows, h0 = |H_0|, k groups, |L| = L, b buses.
t, D, d, N, h0, k, L, b = 56, 5, 4, 2**14, 2**13, 5, 2**18, 1
w = 300  # columns in the table, a round figure; the results barely depend on it
print(
    't,D',
    t,
    D,
    'A',
    2 * t + 5 * D,
    'B',
    2 * t + 5 * D + 1,
    'sum',
    4 * t + 10 * D + 1,
    'share %.2f%%' % (100 * (4 * t + 10 * D + 1) / N),
    'l',
    t + 3 * D,
    'min N',
    (D * (d - 1) + 1) * (t + 3 * D) + h0,
    'N',
    N,
)
print('min N at h0=0, d=4', (D * (d - 1) + 1) * (t + 3 * D))
# Random cells in the masks of U: every column on A, kD columns on B, mu, D unread columns, the tag.
c = (2 * t + 5 * D) * w + (2 * t + 5 * D + 1) * k * D + (N - h0) + D * N + D
print('mask words', c, 'MB', c * 4 / 1e6)
# Good fails if one of b+3 challenges is not a generator (D is prime, so it lies in F), or if z or z* is excluded.
print('nongen D=5', round((1 - D) * lp, 2))
print('Good fail D', D, round(log2((b + 3) * 2 ** ((1 - D) * lp) + (w + 1) * (N + L + 2 * D + 2) * 2 ** (-D * lp)), 2))

# Binding: the number q of hash queries at which q^2 n0 / (2 p^10), q^2 / 2^257 and q^2 / (2 p^9) reach 1.
print(
    'bind U',
    round((10 * lp + 1 - log2(3 * 2**18)) / 2, 2),
    'binary',
    257 / 2,
    'digest collision 9 words',
    round((9 * lp + 1) / 2, 2),
)
print('salt bytes per proof U: 3 trees*56*20*4', 3 * 56 * 80, ' key (5+2)*5*4*3', 7 * 20 * 3, ' M prime 80*80', 80 * 80)
# Lemma 10: the test of the binary layout.
print(
    'binary test 134 t/2^20 at t=56',
    round(log2(134 * 56 / 2**20), 2),
    'all 16 attempts fail',
    round(16 * log2(134 * 56 / 2**20), 1),
)
# Proposition 17: the expected number of side nodes of 56 random paths in a tree of height 18.
nodes = [2**i * (1 - (1 - 2.0**-i) ** 56) for i in range(19)]
print('side nodes', round(sum(2 * nodes[i - 1] - nodes[i] for i in range(1, 19))))
# True randomness per attempt: salts and masks.
print('true randomness MB: U', round((3 * 2**18 * 80 + c * 4) / 1e6, 2))
# The tree generator (Theorem 6 of unlinkable-reproofs): 64 subtrees of height 12, labels of 29 words, 9-word digests.
g = ((12 * 2 * t + 64) * 29 + 12 * (3 * 29 - 1)) * 4
print(
    'tree generator: bytes per tree',
    g,
    'MB per attempt',
    round((3 * g + c * 4) / 1e6, 2),
    'added at Q=1',
    round(log2(3) + (1 + log2(4) + 18 + (2 * 9 - 29) * lp) / 2, 3),
)
# Lemma 19: the leftover hash lemma, extracting 256 bits from 768.
print('leftover hash', -1 + (256 - 768) / 2)
