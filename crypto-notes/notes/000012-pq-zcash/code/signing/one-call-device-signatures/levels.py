"""The bound of Theorem 1 at an assumed PRF level c, the cost of a simulated session, the length of the
nonce searches and the cost of padding them, the price of a fault counter, and the identity a = b of
Lemma 8 on a toy."""
import random
from itertools import product
from math import ceil, log, log2

S = 2.0**94
bound = lambda q, c: q / 2**130 * (1 + 2**-49) + q * q / 2**257 + 6 * q * S / 2**256 + 5 * (q + 2**14 * S) / 2.0**c
for c in (128, 133, 145):
    lo, hi = 100.0, 140.0
    for _ in range(80):
        m = (lo + hi) / 2
        lo, hi = (m, hi) if bound(2**m, c) < 0.5 else (lo, m)
    ratio = lambda w: min(log2((2**e + w * S) / bound(2**e, c)) for e in range(129))
    print(f"c = {c}: 1/2 at 2^{lo:.2f}, at small q 2^{log2(bound(1, c)):.1f},"
          f" least (q + S) / bound 2^{ratio(1):.2f}, least T_D / bound 2^{ratio(2**14):.2f}")
print(f"a ratio of 2^128 needs c > {128 + 14 + log2(5):.1f}")

# A simulated session draws a value for each tree and chain call, each nonce try and every four words of
# the view. Its field work is the verifier's (928 products and 1,088 sums of eight, in tests.out), the
# coefficients c_k, the weights A and the opened columns. We price a product in K at 4,485 gates and a
# step at one BLAKE3 compression, 59,168 gates.
for t in (23, 26):
    k = t + 19
    draws = 228 * t + 100 + 1816 + (9 * k + 114 + 16 * t) // 4
    products = 3 * (928 + 8 * 1088) + 64 * 60 * 2 + 64 * 24 * 3 + t * (9 * k + 16 * 25)
    steps = draws + products * 4485 / 59168
    print(f"simulated session at t = {t}: {draws} draws, {products} products in K, 2^{log2(steps):.1f} steps")

# That count fills every sum to eight terms. The products that verify_in in one_call.rs makes at t = 23, without
# squarings and products by constants: 1,497 in E, then those with a factor in F, then those for each opened
# column. A product in E, or of K by F, is three products in K, and a product in F is six.
products = 3 * 1497 + (6 * (13 + 2 * 42) + 3 * (18 + 42)) + 23 * (6 + 3 * (36 + 24) + 6 * 2)
print(f"the verifier's arithmetic at t = 23: {products} products in K, worth {products * 4485 / 59168:.0f} calls")

R = random.Random(1)
tries = lambda g: ceil(log(1 - R.random()) / log(1 - 2.0**-g))
v = sorted(tries(9) + tries(5) + tries(10) + sum(tries(3) for _ in range(31)) for _ in range(100000))
print(f"nonce tries over two runs: the 99th percentile adds {2 * (v[99000] - 1816)} calls, the caps allow {2 * 127 * 1816}")

# The exact law of the total number of tries in a run: each search is a geometric variable, and adding
# one is the recurrence new[n] = p old[n - 1] + (1 - p) new[n - 1]. A try is priced from device/cycles.out,
# where the caps add 507 million cycles.
law = [1.0] + [0.0] * 20000
for g in [9, 5, 10] + [3] * 31:
    p, new = 2.0**-g, [0.0]
    for old in law[:-1]:
        new.append(p * old + (1 - p) * new[-1])
    law = new
cap, below = 0, 0.0
while 1 - below > 2**-20:
    cap += 1
    below += law[cap]
cycles = (cap - 1816) * 507 / (127 * 1816)
print(f"padding the total, refusing with probability 2^-20: {cap} tries in a run, {cycles:.1f} million more cycles")

for sessions, stops in ((2**10, 1), (2**10, 3), (2**16, 1)):
    print(f"fault counter, T_f = {sessions}, L = {stops}: {stops * log2(35 * sessions + 1):.1f} bits")

# 3-bit keys, two accounts, a random f and a random deterministic inverter
for seed in range(3):
    R = random.Random(seed)
    f = [R.randrange(8) for _ in range(8)]
    inverter = {o: (R.randrange(2), R.randrange(8)) for o in product(range(8), repeat=2)}
    a = b = 0
    for J in product((0, 1), repeat=2):
        for x in product(range(8), repeat=2):
            o = tuple(f[x[j]] if J[j] else x[j] for j in range(2))
            j, k = inverter[o]
            a += (not J[j]) and f[k] == o[j]
            b += J[j] and k == x[j]
    print("Lemma 8 on a toy: a, b =", a, b)
