# The first form on test M beside formats 86 and 85: bytes, round errors after grinding (bits, rounded down)
# and the expected number of nonces tried in the last round, from the exact distribution of the Merkle siblings.
from math import comb, perm, log2, ceil, floor


def siblings(N, ht, l):
    """count[s] = number of sets of l leaves that need s sibling digests (unopened tops included)."""
    def join(A, B, wa, wb):  # A[i][s]: i opened leaves, s siblings; wa, wb: cost of an unopened side
        out = [{} for _ in range(l + 1)]
        for i, a in enumerate(A):
            for j, b in enumerate(B[:l + 1 - i]):
                if i + j:
                    extra = wa * (i == 0) + wb * (j == 0)
                    for s, x in a.items():
                        for t, y in b.items():
                            out[i + j][s + t + extra] = out[i + j].get(s + t + extra, 0) + x * y
        out[0] = {0: 1}
        return out
    sub = [{0: 1}, {0: 1}] + [{} for _ in range(l - 1)]
    for _ in range(ht):
        sub = join(sub, sub, 1, 1)
    forest = sub
    for tops in range(1, N >> ht):
        forest = join(forest, sub, tops, 1)
    return forest[l]


def tries(N, ht, l, g, cap):
    good = sum(x for s, x in siblings(N, ht, l).items() if s <= cap)  # sets; each is read in l! orders
    return 2 ** (g + (N - 1).bit_length() * l) * comb(N, l) / (perm(N, l) * good)


down = lambda x: floor(100 * x) / 100
size = {}
k, r, wires, T, nz = 16, 3, 496, 4, 5
for N, l, g, ht, cap in (3584, 17, 8, 7, 122), (1024, 24, 10, 6, 111):
    kappa, pads, hb, d = 4, T + 9 + 2 * nz, (N - 1).bit_length(), k + l - 1
    wire_rows = ceil(wires / 8 / k)
    free = (wire_rows * k - wires // 8) // 2           # pads that fit behind the wires
    rows = 2 * max(2, ceil((pads - free + 2) / k)) + 2 + wire_rows   # pads with four spare symbols, pad row, wires
    test = (r + 1) * (128 - log2((r + 1) * (rows + 2))) - log2(comb(N, d + 2 + 2 * r))
    opening = hb * l + g - log2(perm(d + 1 + 2 * r, l))
    size[N] = 32 + 16 * (d + 1 + r) + 16 * (pads + 1 + 2 * kappa + d) + 7 + nz + kappa + 8 * rows * l + 32 * cap
    print('first form, test M: N', N, 'rows', rows, 'bytes', size[N], 'test', down(test), 'J', down(opening),
          'tries', round(tries(N, ht, l, g, cap)))
for line in open('../reference/formats.txt'):
    rel, f, N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz = map(int, line.split())
    if f in (85, 86):
        n = next(int(x.split(' len ')[1].split()[0]) for x in open('round_errors.out') if x.startswith('%d ' % f))
        print('format', f, 'N', N, 'bytes', n, 'tries', round(tries(N, ht, l, g, cap // 4)),
              'shorter by %.1f%%' % (100 - 100 * n / size[N]))
