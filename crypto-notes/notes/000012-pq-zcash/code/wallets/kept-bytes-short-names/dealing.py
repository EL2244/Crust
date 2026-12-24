# Toy dealing of two 1-bit names by three servers (a shuffle on replicated shares; a vector of names is a 2-bit int).
# Prints the exact total variation distance between the corrupt servers' views when user 0 gets name 0 and name 1.
import itertools as it
from collections import Counter

sw = lambda x, p: ((x & 1) << 1 | x >> 1) if p else x


def tv(c):
    t = [sum(c[b].values()) for b in (0, 1)]
    return sum(abs(c[0][k] / t[0] - c[1][k] / t[1]) for k in set(c[0]) | set(c[1])) / 2


# server i holds shares i,i+1. pass a: pair (a,a+1), common share a+1, third server a+2 receives shares a, a+2
def shuffle(Z, mut):
    c = [Counter(), Counter()]
    for P in it.product((0, 1), repeat=3):
        for M in it.product(range(4), repeat=6):
            x = [0b10, 0, 0]
            v = []
            for a in range(3):
                p, R, Q = P[a], M[2 * a], M[2 * a + 1]
                if mut == 'noR':
                    R = 0
                if mut == 'noQ':
                    Q = 0
                if mut == 'skip' and a == 1:
                    p = 0
                i, j, k = a, (a + 1) % 3, (a + 2) % 3
                y = [0] * 3
                y[i] = sw(x[i] ^ x[j], p) ^ Q
                y[j] = R
                y[k] = sw(x[k], p) ^ Q ^ R
                x = y
                for z in Z:
                    v.append((y[i], y[k]) if z == k else (p, R, Q))
            row = x[0] ^ x[1] ^ x[2]
            assert row in (1, 2)
            for s in it.product((0, 1), repeat=3):
                # user 0's entry of each share is published under a one-time pad s[k]
                w = [(x[k] & 1) ^ s[k] for k in range(3)]
                # a server knows the pads of its own two shares
                w += [s[k] for z in Z for k in (z, (z + 1) % 3)]
                c[row & 1][(tuple(v), tuple(w))] += 1
    return tv(c)


for z in range(3):
    print('one corrupt', z, shuffle([z], None))
print('two corrupt', shuffle([0, 1], None))
for m in ['noR', 'noQ', 'skip']:
    print(m, max(shuffle([z], m) for z in range(3)))
# exact erasure step, OT from disjoint sets
from fractions import Fraction as F

for Mm, ka, kb in [(3, 1, 1), (5, 2, 2), (6, 2, 3), (4, 2, 2)]:
    bob = [Counter(), Counter()]
    al = {}
    for A in it.combinations(range(Mm), ka):
        for Bb in it.combinations([x for x in range(Mm) if x not in A], kb):
            for j in A:
                for jj in range(Mm):
                    if jj in A:
                        continue
                    e = al.setdefault((A, j, jj), [0, 0])
                    e[jj in Bb] += 1
                    if jj not in Bb:
                        bob[0][(Bb, j, jj)] += 1
                        bob[1][(Bb, jj, j)] += 1
    print(
        'OT',
        Mm,
        ka,
        kb,
        'beta',
        {F(e[1], sum(e)) for e in al.values()},
        'erased TV',
        tv(bob) if bob[0] else 'never erased',
    )
