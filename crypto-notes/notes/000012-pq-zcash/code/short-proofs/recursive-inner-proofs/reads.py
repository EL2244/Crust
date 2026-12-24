# chains of reads: all selector words by their parities, borrow and adder rows on 5 bits; on a toy field, summands may
# vary by line and forms may not
import itertools, random

random.seed(1)
bad = 0
for m in range(1 << 13):
    rho = [m >> i & 1 for i in range(13)] + [0]
    ex = [rho[l] ^ (rho[l - 1] if l else 1) for l in range(14)]
    f = rho.index(0)
    bad += not (ex[f] and all(rho[:f]))
n = 5
M = (1 << n) - 1
b2 = b3 = 0
for x, y in itertools.product(range(M + 1), repeat=2):
    S = [d for d in range(M + 1) if ((x ^ d << 1) & (y ^ d << 1) ^ y ^ d) & M == 0]
    b2 += len(S) != 1 or S[0] >> n - 1 != (x < y)
    S = [s for s in range(M + 1) if (((s ^ y) << 1 & (s ^ x) << 1) ^ (s ^ x ^ y) ^ (s ^ x ^ y) << 1) & M == 0]
    b3 += S != [x + y & M]
print('mismatches: reads', bad, 'borrows', b2, 'adders', b3)
assert bad == b2 == b3 == 0


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        b >>= 1
        a <<= 1
        if a >> 16:
            a ^= 0x1002D
    return r


eq = lambda r, i: __import__('functools').reduce(mul, [1 ^ x ^ (i >> k & 1) for k, x in enumerate(r)], 1)
X = lambda v: __import__('functools').reduce(int.__xor__, v, 0)
ok = [0, 0]
for _ in range(300):
    r = [random.getrandbits(16) for _ in range(2)]
    W = [[random.getrandbits(1) for _ in range(6)] for i in range(4)]
    Ms = [[random.getrandbits(16) for _ in range(6)] for i in range(4)]
    R = [random.getrandbits(16) for i in range(4)]
    Wt = [X(mul(eq(r, i), W[i][m]) for i in range(4)) for m in range(6)]
    for k in (0, 1):
        f = [X(mul(Ms[i * k][m], W[i][m]) for m in range(6)) ^ R[i] for i in range(4)]
        Mt = [X(mul(eq(r, i), Ms[i * k][m]) for i in range(4)) for m in range(6)]
        ok[k] += X(mul(eq(r, i), f[i]) for i in range(4)) == X(mul(a, b) for a, b in zip(Mt, Wt)) ^ X(
            mul(eq(r, i), R[i]) for i in range(4)
        )
print('pull-back is an identity, of 300: one form and summands by line', ok[0], '; forms by line', ok[1])
