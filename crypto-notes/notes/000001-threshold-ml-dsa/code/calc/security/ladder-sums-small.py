"""Small counts: two stock secrets with one t1, one secret under two keys, a typical conversion, levels of the forking route, many keys.
Run: python3 ladder-sums-small.py
"""
from math import log2, sqrt, e
q = 8380417
print('two draws of u give one t1, log2 <=', round(256 * log2(9.0**-5 + ((2**14 + 17) / q)**6), 1))
a = 7.5; U = 2; c = U * (U - 1) * 1536 * (20 / 3)**2 / (4 * a**4) * log2(e)
print('common u, two keys: bits lost', round(2 * sqrt(192 * c) - c, 1))
print('typical conversion', round(1200 * log2(5 / 6), 1))
print('largest B1, B2 with bounds under q/2:', (q // 2 - 1048182) // 98, (q // 2 - 1448962) // 98)
print('levels of the forking route, two and four runs:', (167.3 - 1) / 2, (150.7 - 2) / 4)  # prices of MSIS from margins/quoted.py
print('four runs, bounds:', 4 * 524091 + 98 * 8, 4 * 724481 + 98 * 8)
pc = 225.35
print('2^40 keys: MLWE level', 181.0 - 40, round(164.3 - 40, 1), '; search on challenges, classical', round(pc - 40, 1), ', log2 of quantum queries with and without the factor', round((pc - 2 - 40) / 2, 1), round((pc - 2) / 2, 1))
print('least width with a factor under 2 on 2,816 coefficients:', next(round(x / 100, 2) for x in range(500, 700) if 2816 * log2(1 + 2 * e**(-2 * 9.8696044 * (x / 100)**2 / 81)) < 1))
print('dropped sessions that spend a budget of 115,500 and of 13,600:', 115500 // 2402, 13600 // 2402)
