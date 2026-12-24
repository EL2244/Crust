# The parameter sets. Run as a program, it prints sets.h for the prover.
from itertools import combinations
from math import comb
from fractions import Fraction as Fr

# name, statement (levels, preimage, exclusion) or a chain's length, calls, lambda, rounds per segment,
# L, D, k1, k2, r, n0, H, q, a, t, t0, -log2 mu
SETS = [
    ('main',         (16, 0, 0),  55, 132,  6, 16, 8, 24,  9, 113, 3, 14, 16, 326, 249,  93, 127),
    ('fast',         (16, 0, 0),  55, 132,  8, 16, 8, 24,  7, 112, 1, 15, 17, 279, 191,  70, 124),
    ('short',        (16, 0, 0),  55, 132,  6, 18, 7, 28,  7, 111, 1, 17, 13, 315, 233,  88, 127),
    ('main128',      (16, 0, 0),  55, 128,  6, 16, 8, 24,  8, 126, 3, 14, 15, 291, 227,  84, 119),
    ('fast128',      (16, 0, 0),  55, 128,  8, 16, 8, 24,  7, 112, 1, 15, 16, 259, 195,  72, 126),
    ('short128',     (16, 0, 0),  55, 128,  6, 17, 7, 21, 10, 109, 1, 17, 13, 336, 259,  99, 119),
    ('preimage',     (16, 1, 0),  56, 132,  6, 16, 8, 24,  9, 114, 3, 14, 16, 326, 249,  93, 127),
    ('deep',         (20, 0, 0),  63, 132,  6, 16, 8, 24,  9, 127, 3, 14, 16, 326, 249,  93, 127),
    ('exclusion',    (16, 0, 1), 337, 132, 12, 16, 8, 40, 10, 174, 1, 16, 17, 585, 411, 151, 127),
    ('exclusion128', (16, 0, 1), 337, 128, 12, 20, 6, 30, 15, 122, 3, 15, 16, 700, 377, 130, 119),
    ('chain',        873,        873, 132, 12, 18, 7, 49, 13, 232, 1, 16, 18, 852, 529, 183, 130),
]
PASS = Fr(2, 5)  # the position test admits at least this fraction of the sets of positions


def reduce(a, m):
    d = m.bit_length()
    while a.bit_length() >= d:
        a ^= m << (a.bit_length() - d)
    return a


def irreducible(n, taps):
    m = 1 << n | 1
    for x in taps:
        m |= 1 << x
    a = 2
    for _ in range(n // 2):
        a = reduce(int('0'.join(bin(a)[2:]), 2), m)
        x, y = m, a ^ 2
        while y:
            x, y = y, reduce(x, y)
        if x != 1:
            return False
    return True


def taps(n, top):
    """The first irreducible trinomial or pentanomial of degree n with middle exponents below top."""
    for a in range(1, top):
        if irreducible(n, [a]):
            return [a]
    for a in range(3, top):
        for b, c in combinations(range(1, a), 2):
            if irreducible(n, [a, c, b]):
                return [a, c, b]


def sibling_counts(n0, h, q):
    """Number of q-sets of leaves that need s digests, for each s: polynomials in (leaves, digests)."""
    def join(a, b):
        o = {}
        for (i, s), u in a.items():
            for (j, t), v in b.items():
                if i + j <= q:
                    o[i + j, s + t] = o.get((i + j, s + t), 0) + u * v
        return o
    tree = {(0, 1): 1, (1, 0): 1}  # a subtree without opened leaves costs one digest
    for _ in range(h):
        tree = join(tree, tree)
        del tree[0, 2]
        tree[0, 1] = 1
    top = {(0, 0): 1}
    for _ in range(n0):
        top = join(top, tree)
    return {s: v for (i, s), v in top.items() if i == q}


def cap(n0, h, q):
    """The cap on digests, the fraction of sets that it admits, and their mean number of digests."""
    c = sibling_counts(n0, h, q)
    total, run, mean = sum(c.values()), 0, 0
    for s in sorted(c):
        run, mean = run + c[s], mean + s * c[s]
        if Fr(run, total) >= PASS:
            return s, run / total, mean / run


def opening_threshold(lam, n, q, a):
    """The largest threshold that brings the opening round to 2^-(lambda + 0.1)."""
    x = Fr(comb(n, q) << 64, comb(a - 1, q) << lam)
    return int(x * Fr(933032991, 10**9))  # just below 2^-0.1


if __name__ == '__main__':
    from rounds import heavy_norm
    print('// sets.h: written by sets.py. Compile with -DSET_name.')
    for i, (name, st, calls, lam, nl, L, D, k1, k2, r, n0, h, q, a, t, t0, m) in enumerate(SETS):
        chain = isinstance(st, int)
        d = dict(NAME='"%s"' % name, SHAPE='{%d, %d, %d}' % ((0, 0, 0) if chain else st), CHAIN=st if chain else 0,
                 LAMBDA=lam, NL=nl, NU=(calls - 1).bit_length(), L=L, D=D, K1=k1, K2=k2, NR=r, N0=n0, TH=h, NQ=q, PT=t,
                 S0=heavy_norm(L, n0 << h, t0, m), KTAIL=hex(1 + sum(1 << x for x in taps(L * D, 32))),
                 TAPS='{%s}' % ', '.join(map(str, taps(t, 64))), THR_OPEN='%dull' % opening_threshold(lam, n0 << h, q, a),
                 SIBCAP=cap(n0, h, q)[0])
        print('#%s defined(SET_%s)' % ('elif' if i else 'if', name))
        for k, v in d.items():
            print('#define', k, v)
    print('#endif')
