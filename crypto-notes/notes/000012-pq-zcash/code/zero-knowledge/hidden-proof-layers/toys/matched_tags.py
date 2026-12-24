#!/usr/bin/env python3
# Simulates the counting in Lemma 3, with tags and targets drawn directly as uniform values (no hash, no encoding):
# the honest prover's tries, three cheaters that log too few symbols, and a cheater that guesses one symbol,
# which is possible only if the XOR of the digests is not absorbed.
import random
from math import exp

random.seed(4)
B, N, t, a, Q = 256, 96, 3, 24, 4000
tr = 0
for _ in range(300):
    occ = {random.randrange(B) for _ in range(N)}
    n = 1
    while not all(random.randrange(B) in occ for _ in range(t)):
        n += 1
    tr += n
print('honest tries %.1f, formula %.1f' % (tr / 300, (1 - exp(-N / B)) ** -t))
bd = Q * ((a - 1) / B) ** t


def tags_first():  # tags first, then nonces
    occ = {random.randrange(B) for _ in range(a - 1)}
    return sum(all(random.randrange(B) in occ for _ in range(t)) for _ in range(Q - a))


def nonces_first():  # nonces first, tags later
    ns = [[random.randrange(B) for _ in range(t)] for _ in range(Q - a)]
    occ = {random.randrange(B) for _ in range(a - 1)}
    return sum(all(x in occ for x in s) for s in ns)


def many_keys():  # many keys, keep the one with most distinct tags
    occ = max(({random.randrange(B) for _ in range(a - 1)} for _ in range(20)), key=len)
    return sum(all(random.randrange(B) in occ for _ in range(t)) for _ in range(Q - 20 * a))


for f in (tags_first, nonces_first, many_keys):
    print(f.__name__, 'wins a run %.2f <= %.2f' % (sum(f() for _ in range(300)) / 300, bd))
B, t, a, Q = 256, 4, 8, 3000
w = 0
for _ in range(300):  # control: three matched, the fourth guessed in many forks and looked up after
    occ = {random.randrange(B) for _ in range(a - 1)}
    ok = any(sum(random.randrange(B) in occ for _ in range(t)) >= t - 1 for _ in range(Q // 2))
    w += ok and any(random.randrange(B) == 0 for _ in range(Q // 4))
print('control (digests not absorbed) wins %.3f against %.4f' % (w / 300, Q * ((a - 1) / B) ** t))
