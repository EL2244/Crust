# The classical bounds of Sections 1, 3, 5, 10 and S3, at U = 2^30 keys and q = 2^94 signatures. Every value is
# printed as its log2.
from math import comb, log2

U, q, nS, eps = 2**30, 2**94, 2**15, 2.0**-128


def reach(c0, c1, c2, top):
    """log2 of the Q at which c0 + c1 Q + c2 Q^2 reaches top."""
    lo, hi = 0, 256
    for _ in range(80):
        x = (lo + hi) / 2
        if c0 + c1 * 2**x + c2 * 4**x > top:
            hi = x
        else:
            lo = x
    return lo


# The short set: a false polynomial passes 15 openings, and the union bound of the degree test.
N, l, d = 3328, 15, 22
print(
    'short set: false sum passes %.1f; sets of d + 2 positions %.1f'
    % (log2(comb(d, l)) - log2(comb(N, l)), log2(comb(N, d + 2)))
)

# The main theorem: the oracle terms are c0 + (eps + c1) Q + Q^2 / 2^257.
c0 = (nS * q * q + U * U) / 2**256
c1 = (nS * q + U) / 2**256
print('oracle terms: constant %.2f, linear beyond epsilon %.2f' % (log2(c0), log2(c1)))
for top in (0.5, 1):
    print('oracle terms reach %g at Q = %.3f' % (top, reach(c0, eps + c1, 2.0**-257, top)))
print('constant term reaches 1 at q = %.1f' % ((256 - log2(nS)) / 2))

# The level log2(t / Adv) of each key map: from a single-key game, and for an ideal cipher.
u = log2(U)
print('AES-128, one block: %.0f, %.0f' % (128 - u - 1, 128 - u - 1))
print('AES-128, a block per key: %.0f, %.0f' % (127 - u, 127))
print('AES-192, two blocks: %.0f, %.0f' % (192 - u, 192 - u))
print('AES-256, two blocks: %.0f, %.0f' % (256 - u - 1, 256 - u - 1))

# The key term, at the time that simulating q signatures can take.
t = q * 2**26
print('key term at t = %.0f: AES-256 %.0f, AES-192 %.0f' % (log2(t), log2(2 * U * t / 2**256), log2(U * t / 2**192)))
print('key term with sqrt(t / 2^256), at t = 127.5: %.2f' % (log2(2 * U) + (127.5 - 256) / 2))

# Proposition 1.
print(
    'simulation: reaches 1 at Q = %.0f, constant term %.0f in suite C, %.0f in suite P'
    % (256 - log2(U + q), log2(nS * q * q / 2**257), log2(U * U / 2**256 + N * q * q / 2**1473))
)
# With BLAKE3's 256-bit chaining value, two requests to one key share a tape with probability about 2^-255.
qK = q // U
print('shared tape in BLAKE3: %.0f' % log2(U * comb(qK, 2) / 2**255))
print('with 128-bit seeds: reaches 1 at Q = %.0f' % (128 - u))

# Theorem 7(a) adds (Q + q) / 2^128 + 2^-129.
h0 = c0 + q * eps + 2.0**-129
print(
    'hidden keys: constant %.0f, oracle terms reach 0.5 at Q = %.2f'
    % (log2(h0), reach(h0, 2 * eps + c1, 2.0**-257, 0.5))
)

# Theorem 7(b): the term n_S q^2 / 2^256, with n_S from counts/nonces.out for the two hidden-key sets in suite C.
print(
    'hiding: reaches 1 at q = %.1f (short), %.1f (fast); 10 n / 2^128 at n = 94: %.1f'
    % ((256 - log2(19087)) / 2, (256 - log2(9698)) / 2, log2(10 * q * eps))
)

# Section S3, on faults. The first bound of Theorem C with 2^64 patterns, and repeats of 256-bit noise (Theorem D).
print('refusals: the first bound has the linear term Q / 2^%.0f' % -log2(2**64 * eps))
print('repeated noise: one key %.0f, all keys %.0f' % (log2(qK * qK / 2**257), log2(q * qK / 2**257)))
