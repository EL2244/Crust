# W0: (E_0..E_5) -> + sum, + sum x^(5-n) E_n has weight >= 3; density of the merge over GF(8); mutants
import itertools, math


def mul(a, b):
    r = 0
    for i in range(3):
        if b >> i & 1:
            r ^= a << i
    for i in (4, 3):
        if r >> i & 1:
            r ^= 0b1011 << (i - 3)
    return r


M = [[mul(a, b) for b in range(8)] for a in range(8)]
xp = [1]
for i in range(5):
    xp.append(M[xp[-1]][2])


def ext(E, mut):
    s = t = 0
    for n, e in enumerate(E):
        s ^= e
        t ^= M[xp[(5 - n) // 2 if mut == 'equal weights' else 5 - n]][e]
    return list(E) + [s * (mut != 'drop E6'), t * (mut != 'drop E7')]


MUT = ('-', 'drop E6', 'drop E7', 'equal weights')
for mut in MUT:
    print(
        mut,
        'least weight',
        min(sum(x != 0 for x in ext(E, mut)) for E in itertools.product(range(8), repeat=6) if any(E)),
    )
# one variable z: a nonzero table (E_n(0), E_n(1)) dies for at most 1 of 8 keys; worst chance that all eight die, over
# all pairs of words of weight <= 2, not both zero
W = [E for E in itertools.product(range(8), repeat=6) if sum(x != 0 for x in E) <= 2]
die = [[sum(M[1 ^ k][u] ^ M[k][v] == 0 for k in range(8)) / 8 for v in range(8)] for u in range(8)]
for mut in MUT:
    X = [ext(E, mut) for E in W]
    print(
        mut,
        'worst',
        max(math.prod(die[u][v] for u, v in zip(a, b)) for a in X for b in X if any(a + b)),
        'bound',
        (1 / 8) ** 3,
    )
