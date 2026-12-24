# Hash calls of a verifier that takes a separate Merkle path for each opened column (S1, part 8), the count
# n_S of Theorem 3 in aes-proof-signature, the oracle terms of Theorem 7(a) at U = 2^30 keys and q = 2^94 requests,
# and the terms of Theorem 7(b).
from math import ceil, log2

up = lambda a, b: -(-a // b)
lg = lambda n: (n - 1).bit_length()
#        ng    nw    words of hs, claims
S, P5, P4 = (480, 496, 4, 1), (1536, 1600, 18, 5), (1088, 1136, 16, 4)
# the last entry is log2 of the mean tries for J, from errors.out
FORMATS = (
    (1, S, 3328, 7, 8, 15, 5, 10, 5, 12.24),
    (2, S, 1024, 6, 8, 20, 5, 0, 5, 10.28),
    (3, P5, 3072, 7, 16, 17, 6, 10, 7, 11.27),
    (4, P5, 1536, 6, 16, 20, 6, 0, 7, 10.80),
    (5, S, 864, 5, 8, 27, 6, 0, 5, None),
    (6, S, 4352, 8, 8, 17, 6, 0, 5, None),
    (7, P4, 3072, 7, 16, 17, 6, 10, 7, 11.27),
    (8, P4, 1536, 6, 16, 20, 6, 0, 7, 10.80),
)

for fmt, (ng, nw, hs, nl), N, ht, k, l, eta, g1, nz, tries in FORMATS:
    plain, d, T = tries is None, k + l - 1, up(ng, 4 << nz)
    n, pads, kr = nz + lg(T), T + 9 + 2 * nz, up(nw, 8 * k)
    rows = 2 * max(2, up(pads - (kr * k - nw // 8) // 2 + 2, k)) + 2 + kr
    nr = rows + 2 + eta
    # (words of the message, words of the challenge) in each round
    rounds = (
        [(8 + hs, rows + eta + 1), (eta * (d + 1), 2 * n), (6, 2)]
        + [(4, 2)] * nz
        + [(2, 2), (2 * T + 2, 2), (2, 2)]
        + [(2, 2 * (1 + T + nl))]
        + [(2, 2)] * 3
        + [(4, 2)] * lg(k)
        + [(2 * (d + plain), 6)]
    )
    chain = sum(up(m + 1, 8) + up(max(0, c - 6), 8) for m, c in rounds)
    fixed = up(hs + 4, 8) + up(4 * (N >> ht), 8) + chain  # sid, root, transcript
    line = f'format {fmt}: {fixed + l * (up(nr, 8) + ht)} calls with separate paths'
    if not plain:
        addresses = fixed + up(20 + hs + 4 + 4 * (hs > 4), 8) + nr * up(d + 1, 8) + N * up(nr, 8) + N - (N >> ht)
        addresses += 5 * (hs > 4)  # the calls of H for the outer bytes
        nonces = 2**g1 + 2 ** lg(n) + 8 + 2 * (nz + lg(k)) + 7 + 2**tries
        line += f'; log2 n_S = {log2(addresses + nonces):.2f}'
    print(line)

U, q, nS = 2**30, 2**94, 2**15
for name, hidden in (('shown key', 0), ('hidden key', 1)):
    terms = lambda Q: (
        Q / 2**128
        + (Q * Q + nS * q * (2 * Q + q)) / 2**257
        + (Q * (U + q) + U * U) / 2**256
        + nS * q * q / 2**257
        + hidden * ((Q + q) / 2**128 + 2**-129)
    )
    out = []
    for top in (0.5, 1):
        lo, hi = 100, 130
        for _ in range(60):
            lo, hi = (lo, (lo + hi) / 2) if terms(2 ** ((lo + hi) / 2)) > top else ((lo + hi) / 2, hi)
        out.append(lo)
    print(
        f'{name}: oracle terms reach 1/2 at 2^{out[0]:.2f} and 1 at 2^{out[1]:.2f}; constant term 2^{log2(terms(0)):.1f}'
    )

n = q
twice_sim = lambda Q: (2 * (Q * (n + q) + n * n) + nS * q * q) / 2**256
print(
    f'hiding, n = q = 2^94: 10 n / 2^128 = 2^{log2(10 * n) - 128:.1f}; 2 delta_sim has constant term '
    f'2^{log2(twice_sim(0)):.1f} and reaches 1 at Q = 2^{log2((1 - twice_sim(0)) * 2**256 / (2 * (n + q))):.1f}'
)
print(
    f'  2 n t / 2^256 is 2^{log2(2 * n) + 120 - 256:.1f} at t = 2^120 and 1 at t = 2^{256 - log2(2 * n):.1f}; '
    f'n_S q^2 / 2^256 is 1 at q = 2^{(256 - log2(nS)) / 2:.1f}'
)
