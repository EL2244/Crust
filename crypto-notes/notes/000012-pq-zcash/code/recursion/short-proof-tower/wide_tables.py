# Recording tables for the last row of Proposition 4: callers of the cipher, rho = 2^-(2 mu + 14), at most 2^(mu + 30) qubits.
import os, sys
from math import log2
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../short-proof-tower-recording'))
from table_search import design
g0 = {'G': 17.65, 'K': 17.22}
# steps at each level, from the budgets of ../tower-step-theorem/step_table.out: (log2 budget, prices over g0 of BLAKE2b and of Keccak-f)
for T, a, b in ((95.1, .75, .9), (93.6, .25, .25)):
    print('log2 steps: G %.1f, K %.1f' % (T, T + log2((1 + 1.6 / a) * a / b) + g0['G'] - g0['K']))
for name, mu, widths, index in (('G', 96, (1024, 1024), None), ('K', 98, (1336, 1600), (1600, 1336))):
    s, theta, B, K, theta1, A, mem = design(mu, *widths, 2 * mu + 14, index, memcap=30)
    print('%s: mu %d, theta %d, theta\' %d, A %d, K %d, B %d: s = %.2f g0, 2^%.1f qubits' % (name, mu, theta, theta1, A, K, B, s / 2 ** g0[name], mu + mem))
