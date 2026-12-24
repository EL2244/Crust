# Section G: shares of the block proof, the KEM term of Theorem 3, and the honest scans in Theorem 2
import re, sys
from math import log2, sqrt
from pathlib import Path

code = Path(__file__).resolve().parents[2]
sys.dont_write_bytecode = True
sys.path.insert(0, str(code / 'shared'))
from lattice_size import core_svp, lwe_block

table = (code / 'systems/cell-design/bench/table.out').read_text()
proof = int(re.search(r'block proof, bytes +[\d,]+ +([\d,]+)', table)[1].replace(',', ''))  # keyed-data mode
print('block proof %d bytes; with its share, a body of 1850 bytes takes' % proof)
for block in 910, 75:
    print('  %.0f bytes in a block of %d' % (1850 + proof / block, block))

g, nW, n = 8, 2**30, 2**40
nK = g * nW
print('queries (log2) at which the hash part of the KEM term reaches 1')
for name, factor in ("G' alone", 4 * nK * n), ('all expansions', 28 * nK * n), ("by Lemma M'", 13 * (nK + n)):
    print('  %s %.1f' % (name, 256 - log2(factor)))

loss = log2(24 * nK * n)
prices = (code / 'shared/lattice_prices.out').read_text()
print(
    'factor 2^%.1f on Module-LWE; log2 of the time at which the term reaches 1, for an advantage of time over cost'
    % loss
)
for s, k, rows, eta in (512, 2, 2, 3), (768, 3, 4, 2), (1024, 4, 5, 2):
    b = lwe_block(256 * k, 256 * rows, 3329, sqrt(eta / 2))
    line = '  %d: primal block %d, core-SVP %.1f, time %.1f' % (s, b, core_svp(b), core_svp(b) - loss)
    more = re.search(r'ML-KEM-%d +\d+ +[\d.]+ +([\d.]+)' % s, prices)
    if more:
        line += '; with dual and hybrid attacks %s, time %.1f' % (more[1], float(more[1]) - loss)
    print(line)

trials = 47 + 8 + 12 + 2  # 256-bit answers for In, Out, two Own trials and the two labels
Q = trials * nW * n
P, M = nW, 2**44
print('honest scans: %d queries a cell, 2^%.1f in all' % (trials, log2(Q)))
print('coin queries that name one pair: scans 2^%.0f, payments at most 2^%.0f' % (log2(g * n), log2(n)))
print('finer count: honest work adds 2^%.0f delta' % log2(g * P * M))
for s, d in (512, 138.8), (768, 164.8), (1024, 174.8):
    a, c = P + M, 2**d / g - P * M  # W solves W^2/2 + (P + M) W + P M = 1/(g delta)
    print(
        '  %d: all payees at the honest Q 2^%.1f; in W, one wallet %.1f, all fixed wallets %.1f, all payees %.1f'
        % (s, log2(g * Q * Q / 2) - d, log2(2**d / g - M), log2(2**d / nK - M), log2(sqrt(a * a + 2 * c) - a))
    )
