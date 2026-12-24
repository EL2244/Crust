# The wrap link (Lemmas 8 and 9) at toy sizes.
import itertools, random
from math import comb


# One row with a uniform key: the largest pass rate over all values and pads, with the lemma's conditions met and
# broken.
def run(q, M, n, quad):
    W = list(itertools.product(range(2), repeat=n))
    best = 0
    for w, w2, y, p in itertools.product(W, W, range(q), range(2)):
        if w == w2:
            continue
        c = 0
        for r in W:
            s = sum(a * b for a, b in zip(r, w))
            tb = (p + sum(a * b for a, b in zip(r, w2))) % 2
            c += any(
                (0 if quad else n) <= z < M and z % 2 == tb
                for z in [(y + s - k * M) % q + j * q for k in ((0, 1) if quad else (0,)) for j in (0, 1)]
            )
        best = max(best, c / len(W))
    return best


print('linear: conditions met', run(11, 10, 3, 0), 'M > q', run(7, 10, 3, 0))
print('quadratic: conditions met', run(11, 4, 3, 1), 'q too small', run(7, 4, 3, 1), 'M odd', run(11, 3, 3, 1))


# Skipped rows under Horner keys over GF(2^5), one block, sampled values and pads
def mul(a, b):
    r = 0
    for i in range(5):
        if b >> i & 1:
            r ^= a << i
    for i in range(9, 4, -1):
        if r >> i & 1:
            r ^= 0b100101 << (i - 5)
    return r


q, M, n = 11, 10, 5
R = [[[mul(a, 1 << j) >> r & 1 for j in range(5)] for r in range(5)] for a in range(32)]
dot = lambda u, v: sum(x * y for x, y in zip(u, v))


def skips(a, w, y, par):  # rows to skip so that the tag has the parities par
    return sum(not (n <= z < M and z % 2 == par[r]) for r in range(5) for z in [(y[r] + dot(R[a][r], w)) % q])


random.seed(1)
vec = lambda m: [random.randrange(m) for _ in range(5)]
for d in (0, 1):
    best = 0
    for _ in range(40000):
        w, w2, y, p = vec(2), vec(2), vec(q), vec(2)
        if w != w2:
            best = max(
                best, sum(skips(a, w, y, [(p[r] + dot(R[a][r], w2)) % 2 for r in range(5)]) <= d for a in range(32))
            )
    print('d', d, 'keys passed', best, 'of 32, bound', sum(comb(5, i) for i in range(d + 1)))
