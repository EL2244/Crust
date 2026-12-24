# Estimates for Section 9: the final proof of a block, on-chain bytes per payment, facts, and the growth of the log.
# The final proof is sized by the formulas of Part 9 of the instance page, at error 2^-120, with the best parameters
# found.
from fractions import Fraction as Fr
from math import comb, lgamma, log, log2
from node_sizes import check, calls, up, lg, PLACE

lc = lambda n, k: (lgamma(n + 1) - lgamma(k + 1) - lgamma(n - k + 1)) / log(2)


def final(sites, m=3, ell=2**16):
    J, best = 16 * up(sites, 16), None
    for t in range(14, 100):
        tall = 2 ** lg(t) - t
        hs = [17 - lg(t)] * tall + [16 - lg(t)] * (t - tall)
        A = int(t * 2 ** ((sum(hs) - 99) / t)) + 1  # points: 99 bits, and 21 of grinding
        for k in range(64, A, 64):
            # step 1: 110 bits, and 10 of grinding
            r = next(
                (
                    r
                    for r in range(1, (A - k - 1) // 2 + 1)
                    if lc(ell, k + 2 * r + 1) - lc(A - r - 1, k + r) - 32 * (r + 1) <= -110
                ),
                None,
            )
            if r is None:
                break
            rows = 25 * up(J, k // 4)
            for mu in (16, 32, 64):
                if A < k + 7 * mu + r:
                    continue
                H = k // mu
                l = lg(J)
                el = m + 2 * (23 + 2 * lg(m)) + 2 * l + 8 * (2 * l + 23) + 15 + 2 * (5 + lg(rows // 25) + lg(mu)) + H
                size = 16 * el + 2 * (2 * (k + r) + k + 7 * mu) + 2 * t * rows + 31 * sum(hs) + 41
                N = k + 2 * r
                steps = (
                    2**18
                    + J
                    + rows * (ell + 2 * r + 2)
                    + 2 * (k + r)
                    + (rows * N * (N + 4 * r) + 4 * N**2 + (2 * rows + 2) * 2**19 + rows * 2**17) / 16
                )
                if best is None or size < best[0]:
                    best = size, k, r, t, log2(steps), mu, A, hs
    size, k, r, t, steps, mu, A, hs = best
    b = max(0, lg(k // mu + r) - 8)  # grinding at zeta
    assert max(
        Fr(comb(ell, k + 2 * r + 1), comb(A - r - 1, k + r) * ell ** (2 * r + 2)) / 2**10,
        Fr(k // mu + r - 1, 2**128 - 2**64) / 2**b,
        Fr(A - 1, t) ** t / 2 ** (sum(hs) + 21),
    ) <= Fr(
        1, 2**120
    )  # the errors of Theorem S11 there
    return size, k, r, t, mu, A, b, steps


# the recursive design's body: 10 hash values, here of 56 bytes, and 32 other bytes
BODY, VALUE, TICK, EVAL, ALONE = 10 * 56 + 32, 56, 77, 32, 8 * 68 + 32
# a scanning wallet's memo there, with ML-KEM-1024
MEMO = 2272 - 352
top = check(27)[0] - PLACE + 1
print(
    'final proof: payments, signature bytes, sealed, sites, bytes, k, r, t, mu, A*, grinding at zeta, log2 steps of Unseal'
)
F = {}
for n in (910, 75):
    for sig, sealed in ((4627, 1), (4627, 0), (29000, 0)):
        sites = top + n * calls(sig) + sealed * (PLACE + 75 * 63)
        F[n, sig, sealed] = f = final(sites)
        print(' ', n, sig, sealed, sites, *f[:7], round(f[7], 1))
# steps per payment from models/traffic.out: one merger 2, three rival mergers 4; one less on the clock if the wallet
# proves alone
print(
    'on-chain kB per payment: low (one merger, ML-DSA-87, the better of sealed and clear), high (three mergers, clear, 29 kB signatures)'
)
for name, own, less in (('wallets on a clock', 0, 0), ('wallets in cohorts of one', ALONE, 1)):
    for n in (910, 75):
        base = BODY + own + 75 * TICK / n
        low = base + min(F[n, 4627, 1][0] / n, F[n, 4627, 0][0] / n + EVAL * (2 - less))
        high = base + F[n, 29000, 0][0] / n + EVAL * (4 - less)
        print(
            ' ',
            name,
            n,
            round(low / 1e3, 2),
            round(high / 1e3, 2),
            '; with a scanning memo',
            round((low + MEMO) / 1e3, 2),
            round((high + MEMO) / 1e3, 2),
        )
print('signatures of a full block, MB', round(910 * 4627 / 1e6, 1), round(910 * 29000 / 1e6, 1))
print(
    'a fact, with the step that proves it and one merge: on a clock',
    VALUE + 2 * EVAL,
    ', in a cohort of one',
    VALUE + ALONE + EVAL,
)
year = 365.25 * 86400 / 75
print(
    'log: idle kB per block',
    75 * 68 / 1e3,
    75 * TICK / 1e3,
    '; GB per year',
    [(s, round((75 * TICK + EVAL * s) * year / 1e9)) for s in (1800, 4800)],
)
