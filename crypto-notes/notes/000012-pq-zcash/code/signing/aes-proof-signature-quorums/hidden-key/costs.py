# Levels and sizes for Sections S6 and S8. Exponents are base 2, and pairs are for the short and the fast set.
from math import log2, sqrt


def reaches(bound, level):
    """log2 of the number of queries at which an increasing bound reaches the level."""
    lo, hi = 1, 200
    for _ in range(60):
        t = (lo + hi) / 2
        lo, hi = (lo, t) if bound(2**t) > level else (t, hi)
    return t


# Theorem S at U = 2^30 keys and q = 2^94 signing queries, with n_S = 2^15 as in aes-proof-signature.
U, q, nS, eps = 2.0**30, 2.0**94, 2.0**15, 2.0**-128
col = lambda Q: (Q * Q + nS * q * (2 * Q + q)) / 2.0**257
sim = lambda Q: (Q * (U + q) + U * U) / 2.0**256 + nS * q * q / 2.0**257
shown = lambda Q: Q * eps + col(Q) + 3 * sim(Q)
hidden = lambda Q: shown(Q) + (Q + q) / 2.0**128 + 2.0**-129
print(
    'Theorem S: oracle terms reach 1/2 at %.2f, for a shown key at %.2f; constant term %.1f'
    % (reaches(hidden, 0.5), reaches(shown, 0.5), log2(hidden(0)))
)
# With the signers' 2q queries counted in Q in the two terms over 2^128, and the key term at 2t''/2^256 for each key.
print('the same with 2q more queries: constant term %.1f' % log2(2 * q * eps + 3 * q / 2.0**128))
print('key term at 2^120 and 2^126 steps: %.1f %.1f' % tuple(log2(U * 2 * 2.0**t / 2.0**256) for t in (120, 126)))
# Theorem T: the honest hash calls (n_S in suite C, from the counts of aes-proof-signature), and 128-bit PRFs.
print('Theorem T: honest calls %.1f %.1f' % (log2(q * 19087), log2(q * 9698)), end='; ')
print(
    'for a 128-bit PRF, 2U prf reaches 1 at %.1f, and 3P prf at %.1f for 2^40 plans'
    % (reaches(lambda t: 2 * U * t / 2.0**128, 1), reaches(lambda t: 3 * 2.0**40 * t / 2.0**128, 1))
)


def unlink(Q, n_sh, n_row, n_B=4):
    """The terms of Theorem UL other than the two advantages."""
    d = (Q * (n_sh + n_row) + n_sh**2) / 2.0**256 + nS * n_row**2 / 2.0**257
    return 2 * (2 * d + n_B * (Q + 4 * n_row) / 2.0**256 + 10 * n_sh / 2.0**128)


n = 2.0**40
print(
    'Theorem UL at 2^40 commitments and requests: constant term %.1f, for each query %.1f, for each step %.1f'
    % (log2(unlink(0, n, n)), log2(unlink(2.0**200, n, n)) - 200, log2(4 * n / 2.0**256))
)
print(
    'Theorem UL: a 128-bit pad reaches 1 at %.1f; the bound reaches 1 at %.1f requests'
    % (reaches(lambda t: 2 * n * t / 2.0**128, 1), reaches(lambda r: unlink(0, n, r), 1))
)
print('binding, quantum queries to one call: reaches 1 at %.2f' % reaches(lambda Q: 8 * (Q + 1) ** 2 / 2.0**128, 1))
print('binding, 160-byte pin: reaches 1 at %.2f' % reaches(lambda Q: Q / 2.0**128 + Q * Q / 2.0**257 + 2.0**-129, 1))
# The 32-byte pin, with Col(2t) = (2t)^2 / 2^257 for a generic hash and t = Q.
print(
    'binding, 32-byte pin: reaches 1 at %.2f' % reaches(lambda Q: Q / 2.0**128 + sqrt(Q * (2 * Q) ** 2 / 2.0**257), 1)
)


def length(l, k, eta, g1, cap, nz, gates, wires):
    """The signature's bytes, by parts 4 and 5 of Section S1 in aes-proof-signature-hiding."""
    d, ka = k + l - 1, k.bit_length() - 1
    T = -(-gates // (4 << nz))
    pads, kr = T + 9 + 2 * nz, -(-wires // (8 * k))
    room = (kr * k - wires // 8) // 2
    rows = 2 * max(2, -(-(pads - room + 2) // k)) + 2 + kr
    return 32 + 8 * eta * (d + 1) + 16 * (pads + 1 + 2 * ka + d) + 3 * (g1 > 0) + 7 + nz + ka + 8 * rows * l + 32 * cap


pair = lambda f, xs: ' '.join(f % x for x in xs)
S = [length(15, 8, 5, 10, 107, 5, 480, 496), length(20, 8, 5, 0, 98, 5, 480, 496)]
P5 = [length(17, 16, 6, 10, 113, 7, 1536, 1600), length(20, 16, 6, 0, 110, 7, 1536, 1600)]
P4 = [length(17, 16, 6, 10, 113, 7, 1088, 1136), length(20, 16, 6, 0, 110, 7, 1088, 1136)]
attached = [x + 160 + 80 for x in P5]
print(
    'shown key',
    pair('%d', S),
    '; P5',
    pair('%d', P5),
    'attached',
    pair('%d', attached),
    '; P4',
    pair('%d', P4),
    'saves',
    pair('%d', [a - x - 208 for a, x in zip(attached, P4)]),
)
# bytes: the key proof, the 81 kB proof, a payment on chain, a block
KEY_PROOF, UPLOAD, BODY, BLOCK = 11568, 81000, 470, 2000000
print('saving against the key proof, %', pair('%.1f', [100 - 100 * a / KEY_PROOF for a in attached]))
print('added to the 81 kB proof, %', pair('%.1f', [100 * a / UPLOAD for a in attached]))
print('payments in a block, mode K', pair('%d', [BLOCK // (a + BODY) for a in attached]))
# The short reply leaves out seven words of each opened column and adds the 32 bytes of r_0.
print('short reply saves', pair('%d', [7 * 8 * l - 32 for l in (17, 20)]))
# Section S8: key and signature of a transparent spend, and how many fit in a block.
for name, sizes in (
    ('ours', [x + 32 for x in S]),
    ('SLH-DSA-128s, 128f', [32 + 7856, 32 + 17088]),
    ('ML-DSA-87, 65, 44', [2592 + 4627, 1952 + 3309, 1312 + 2420]),
    ('FAEST-128s, 128f, version 3', [32 + 4066, 32 + 5170]),
    ('unlinked address', [x + 32 + 80 for x in P5]),
):
    print(name, pair('%d', sizes), 'fit', pair('%d', [BLOCK // x for x in sizes]))
# Proposition S8.1 with an ideal 256-bit address hash; part (a) without and with stolen seeds.
spend = lambda Q, c: Q * eps + col(Q) + c * sim(Q) + (Q + q) / 2.0**128 + (Q + q) ** 2 / 2.0**257
print(
    'Proposition S8.1(a): oracle terms reach 1/2 at %.2f, with theft at %.2f; constant term %.1f'
    % (reaches(lambda Q: spend(Q, 1), 0.5), reaches(lambda Q: spend(Q, 3), 0.5), log2(spend(0, 1)))
)
print('Proposition S8.1(b): 2^40 addresses give %.1f, simulation %.1f' % (log2(10 * n / 2.0**128), log2(sim(0))))
