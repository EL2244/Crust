#!/usr/bin/env python3
"""Recomputes the counts of Appendix A and the depths, ranks and bits of Appendix B."""
from math import ceil, log, log2, pi, sqrt

p = 2**254 + 45560315531419706090280762371685220353
E, G, OMEGA, FIN, BLOCK = 4096, 128, 2048, 128, 75   # blocks, and seconds per block
YEAR = 365.25 * 86400 / BLOCK / E                    # epochs per year

print('== Appendix A')
print('payments in a stamp:', 8191 // 5)
print('bytes of one cell without delivery:', 1 + (8 + 1 + 4 * 32) + (3 * 64 + 8 + 32 + 4), ' slot without ct:', 8 + 8 + 60 + 528)
cells = lambda s, pay, own: max(pay, ceil((pay + own + 1) / 2), ceil((s + pay + own + 1) / 4))
print('cells for one payee and 1 to 7 inputs:', [cells(s, 1, 0) for s in range(1, 8)])
print('words hashed: key', ceil(8 * 256 / 25), ' epochs bound by NoteInit and Bind:', 4 * 16 - 3, 4 * 25 - 3)


def default(tip):
    """The default anchor height and expiry of a wallet whose tip is at this height."""
    h = 8 * ((tip - 10) // 8)
    return h, (h + G + 1) // 64 * 64 - 1


tips = range(10 * E, 12 * E)
left = [default(t)[1] - t for t in tips]
print('age of the anchor:', min(t - default(t)[0] for t in tips), 'to', max(t - default(t)[0] for t in tips))
print('blocks from release to the end of the one renewal:', min(left) + 64, 'to', max(left) + 64)
print('blocks from Build to the deadline, at most: default', max(left) + 128, ' shared', max(left) + 64 + 1152,
      ' raised', OMEGA - FIN)
j = 10                                               # Build waits for epoch j once x + 64 lies in epoch j + 2
first = next(t for t in range((j + 1) * E, (j + 3) * E) if (default(t)[1] + 64) // E >= j + 2)
print('blocks from the close of an epoch to the first Build that needs it:', first - ((j + 1) * E - 1))
steps = lambda k, M=1000, B=97: M * (ceil(k / 2) + ceil(k / B) + 2)
for nu in (.070,):                                   # seconds: the slowest sync step in times/tables.out, rounded up
    print(f'wait at M = 1,000 and {1000 * nu:.0f} ms a step: one epoch {steps(1)} steps, {steps(1) * nu / 60:.1f} min,',
          f'{2.2 * steps(1) * nu / 60:.1f} min at 2.2 tries a step; five years {steps(ceil(5 * YEAR)) * nu / 3600:.1f} h')
chunks = 4**11 // (E + 192)
print(f'profile N+: {chunks} chunks a block, {chunks * 1024 / 4 / BLOCK:.0f} payments a second')

print('== Appendix B, Section 2: 2^246 - 1 + p as a sum of powers 2^i with i < 248')
x = 2**246 - 1 + p
print('least number of powers:', (x >> 247) + bin(x % 2**247).count('1'))

print('== Section 4: levels that 2^128 runs reach')
print({runs: int(128 / log2(runs)) for runs in (33, 99)})

print('depth of a tree of steps under a final proof')
wallet, merges, release = 4, ceil(log2(1638)), 2     # two spends, closing step, masking step, slim form
print('  one payment, released again by the block prover:', wallet + release)
full = wallet + merges + 1 + release                 # balanced merges, a lift, a release
print('  a full stamp:', full, ' through a pulled aggregate (release, slim form, cut):', full + release + 2)
values = 4 * 100 * BLOCK * E
d = round(log2(2 * values / 7424))                   # levels of the builder's network at 100 payments a second
evidence = 2 + d + d + release + 1 + 1               # Ingest twice, Route, TJoin, release, slim form, Pair
print(f'  evidence of one epoch: {d} levels of routing, depth {evidence}')
year = ceil(YEAR)
print('  down to the oldest bucket of a note of age 2 epochs:', full + 1 + 1 + evidence,
      ' one year, synced at once:', full + 2 + ceil(year / 2) + evidence, ' epoch by epoch:', full + year + 1 + evidence)

print('final proof: queries, agreement and list size at each level')
for n, N in ((22528, 2**19), (1408, 2**18), (176, 2**18)):
    theta = 1.005 * sqrt(n / N)
    A = ceil(theta * N)
    print(' ', ceil(108 / log2(1 / theta)), A, N * (A - n + 1) // (A * A - N * (n - 1)))


def depth(top):
    """Theorem R(a): twice the sum of (m + 1)(c + 1) over STAMP, ACTS, NOTE, SEG, PAIR, TREE, PCL."""
    chain = [(0, top + 1), (0, 64), (2**20, 4), (2**20, 4), (0, 4), (32, 4), (32, 2**13)]
    return 2 * sum((m + 1) * (c + 1) for m, c in chain)


for g in (128, 144):
    top, single = (g // 8 + 1) * 2**17 + 48, (g + 1) * 2**17 + 48
    print(f'G = {g}: TOP = {top}, D = {depth(top)} = 2^{log2(depth(top)):.2f}; counting single blocks 2^{log2(depth(single)):.2f}')

print('== Section 5: the simulator')
N, s = 2**17, 5.88
mean = 64 * 17**2 * s * s / (2 * pi) * N             # bounds E|u|^2: 64 carries, each under a map of norm 17
ratio = 2**33.8 / mean                               # Chernoff bound for a subgaussian vector, over 17^64 strings
print(f'E|u|^2 <= 2^{log2(mean):.2f}; log2 Pr[some |u| > 2^16.9] <= {64 * log2(17) - N * (ratio - 1 - log(ratio)) / 2 / log(2):.0f}')
print(f'E|z|^2 <= {128 * (2**33.8 + 2.05 * 5461 * N) / 2**42:.3f} x 2^42')   # E|c|^2 = 128; the set within its cap of 2.05
print(f'4 eps_H = 2^{2 - 130.6:.1f}, or 2^{2 - 129.9:.1f} with the cap; one guess against 2^40 keys: {log2(p) - 40:.0f} classical, {(log2(p) - 40) / 2:.0f} quantum bits')

print('== Section 6: generic terms, log2 of the work at which each reaches 1 (classical, quantum)')


def solve(f, level):
    """log2 of the least work t with f(t) >= level."""
    lo, hi = 0., 300.
    for _ in range(100):
        mid = (lo + hi) / 2
        lo, hi = (lo, mid) if f(2**mid) >= level else (mid, hi)
    return hi


seal = lambda q: q * 2**-128 + q * q / 2**257
print(f'  challenges 134.6, {134.6 / 2:.0f}; sponge {solve(lambda q: 25 * q * q / p, 1):.1f};',
      f'collisions {log2(p) / 2:.0f}, {log2(p) / 3:.0f};',
      f'final proof {solve(seal, 1):.1f}, {solve(lambda q: 10 * q * q * (2**-128 + q / 2**256), 1):.1f}')

print('Theorem T in the ranked profile: bits at 1/2, and log2 of the bound at t = 0')
print('  columns: tau, D, sponge term charged at every step or not')
for name, walks, k in (('spend authority', 3, 3), ('supply, 2^30 roots', 2**31, 481), ('supply, 2^40 roots', 2**41, 481)):
    for tau, top, sponge in ((14, 17, 0), (14, 17, 1), (27, 17, 0), (14, 129, 0)):
        D = depth(top * 2**17 + 48)
        kappa = lambda t: t * 2**-134.6 + sponge * 25 * t * t / p

        def bound(t):
            u, v = t + k * D * 2**tau, t + walks * D * 2**tau     # time of one walk, and of the collision finder
            return walks * (D * kappa(u) + seal(u) + 65 * t / p) + 25 * v * v / p + v * v / 2**254
        print(f'  {name}, 2^{tau}, 2^{log2(D):.2f}, {"yes" if sponge else "no"}: {solve(bound, .5):.2f}, {log2(bound(0)):.1f}')
