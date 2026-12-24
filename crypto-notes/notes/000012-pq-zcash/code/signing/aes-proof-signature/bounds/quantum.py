# The quantum figures of Section 6, and the key term of Section 8 with the wait for signatures added to the depth.
# Every value is printed as its log2.
import contextlib
import io
import os
import sys
from math import lgamma, log, log2

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../aes-proof-signature-blake3/quantum'))
with contextlib.redirect_stdout(io.StringIO()):
    from oracle_terms import KEY_SEARCH, QUERY_DEPTH, added, forgery, reaches

# Theorem 4(a): collisions under quantum queries.
print('collision: 6 Q^3 / 2^256 reaches 1/2 at Q = %.1f' % reaches(lambda Q: 6 * Q**3 / 2.0**256, 0.5))

# Theorem 4(c): the longest signature, pk', a byte for par', and 2,048 bits at the first challenge point.
ways = 8 * 7775 + 256 + 8 + 2048
many = lgamma(2**13 + 1) / log(2)
print('non-resignability: ways %d, 1 / 8192! = %.0f, union %.0f' % (ways, -many, ways - many))
print('  valid with probability at most %d, square root %.1f' % (13 - 256, (13 - 256) / 2))


def key_term(Q, U, q, qram, wait):
    """The estimate of Section 8 for Q sequential queries, with the wait added to the depth."""
    gates, depth = added(Q, Q, q, qram, 'P')
    return 2 * U * gates * (QUERY_DEPTH * Q + depth + wait) / KEY_SEARCH


def bits(U, q, qram, wait):
    return reaches(lambda Q: forgery(Q, U, q, key=key_term(Q, U, q, qram, wait)), 0.5)


# The wait for 2^64 signatures in sequence, each a leaf, 7 nodes, the root and 19 rounds.
calls = 1 + 7 + 1 + 19
wait = calls * QUERY_DEPTH * 2**64
print('wait: %d calls, depth %.1f, which fits %.1f queries' % (calls, log2(wait), log2(wait / QUERY_DEPTH)))
for u, s, qram in ((0, 64, False), (30, 94, True), (30, 94, False)):
    print(
        '  U = 2^%d, q = 2^%d, %s: key term at Q = 62.2 is %.1f, the bound reaches 1/2 at %.2f'
        % (
            u,
            s,
            'QRAM' if qram else 'no QRAM',
            log2(key_term(2**62.2, 2**u, 2**s, qram, wait)),
            bits(2**u, 2**s, qram, wait),
        )
    )
