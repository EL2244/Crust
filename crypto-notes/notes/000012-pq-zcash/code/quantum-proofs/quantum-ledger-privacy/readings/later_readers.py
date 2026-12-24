#!/usr/bin/env python3
# The figures of Section 4. The prf* terms of Theorem B1 are evaluated with the bound of Lemma P1 for a random function,
# put into the hybrid argument over keys (a heuristic). T_q counts calls of the hash, and C_k = 2^lc.
import os, sys
from math import log2, floor

sys.path.insert(
    0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../systems/flat-ledger-theorems-details/sizing')
)
from payment_proof import six, eps0

# Proposition P5: keys in the six prf* games, per unit of C_k
keys = {'salts': 2**16, 'layer 1': 1, 'layer 2': 4, 'layer 3': 1, 'layer 4': 1, 'plants': 2**10 + 5}
print('keys per unit of C_k', keys, 'total', sum(keys.values()), 'log2', round(log2(sum(keys.values())), 3))
H = 16.1  # log2 of the count, rounded up
assert sum(keys.values()) < 2**H


def reach(lg_keys, a):
    "log2 T_q at which keys * 4 T_q^2 2^-256 equals 2^-a"
    return (256 - 2 - lg_keys - a) / 2


print('one key reaches 1/2 at', reach(0, 1))
for lc in (20, 35, 40):
    print(
        'C_k = 2^%d: reaches 1/2 and 2^-20 at' % lc,
        [floor(reach(H + lc, a)) for a in (1, 20)],
        '| the hybrid for spr* loses up to 2^%d' % (2 * lc),
    )
print('with a lookup costing 6 C_k calls, C_k = 2^35: reaches 1/2 at', floor(reach(H + 35, 1) - log2(6) - 35))

# A payment with two inputs adds to C_k two planned inputs, two planned outputs and two posted outputs, or only the last
lp = log2(40 * 365.25 * 86400 / 75 * 910)
print(
    'payments in forty years of full blocks, log2',
    round(lp, 1),
    '| counted six times',
    round(lp + log2(6), 1),
    '| twice',
    round(lp + 1, 1),
)

# The flat ledger's bound eps_0, which is part of eps, at the parameters of its Section 7 and Q = T = 2^73
x = six(29, 2, 8, 128)
x['eps'][3] = min(x['eps'][3], 128 - log2(5 * 127))
for lt in (73, 80):
    print(
        'eps_0 at T = 2^%d, log2' % lt,
        round(log2(eps0(x['eps'], [19, 18, 18, 18, 18, 20], [52] * 6, 57, x['l'], 116, 'L', 2.0**lt)), 1),
    )

# The other terms, in the columns C_k = 2^20, 2^35, 2^40
cols = (20, 35, 40)
print('B1, spr* by a search for the 32-byte key, C_k^2 hybrids: 1/2 at', [floor(reach(2 * lc, 1)) for lc in cols])
tag = log2(40) - 106  # one try at a Poly1305 tag, S8 of the flat ledger's supplement
print('B1, spr* by the tag: one try', round(tag, 1), '| C_k^3 tries', [round(3 * lc + tag, 1) for lc in cols])
print('B1, 4 D_q Q C_k p_0 at D_q = Q: 1/2 at', [floor(reach(lc, 1)) for lc in cols])
print('U euf, 16-byte seed, T = 2^73, U = C_k/2, log2', [lc - 1 + 73 - 128 for lc in cols])
print(
    'B2, prf terms with 1.5 C_k^2 + 2^16.1 C_k keys: 1/2 at',
    [floor(reach(log2(1.5 * 4**lc + 2 ** (H + lc)), 1)) for lc in cols],
)
# 2 sqrt(N_R delta_1) = 1/2 when N_R delta_1 = 2^-4
print('B2, 2 sqrt(N_R delta_1) at N_R = C_k: 1/2 at', [floor(reach(lc, 4)) for lc in cols])
