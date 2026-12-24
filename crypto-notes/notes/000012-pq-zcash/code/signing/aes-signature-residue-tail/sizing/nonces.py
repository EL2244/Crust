# Exact counts for the formats of the second form (Section 3): expected tries, the bound n_S, the most queries
# that one signing can make, the chance of a refusal, the extractor's products, and the sums behind the
# constants a and l of Theorem 10Q with the bits of a column that hold no wire.
from fractions import Fraction as Fr
from math import ceil, comb, factorial, log, log1p, log2


def siblings(N, ht, l, sh):
    """Number of l-subsets of the N positions whose siblings take w words, for each w."""
    def join(A, B):
        out = {}
        for a, x in A.items():
            for b, y in B.items():
                if a + b <= l:
                    row = out.setdefault(a + b, {})
                    for s, c in x.items():
                        for t, e in y.items():
                            row[s + t] = row.get(s + t, 0) + c * e
        return out
    words = lambda height: 3 if height < sh else 4
    tree = {0: {words(0): 1}, 1: {0: 1}}     # a subtree with nothing opened is one sibling
    for height in range(1, ht + 1):
        tree = join(tree, tree)
        tree[0] = {words(height): 1}
    total = {0: {0: 1}}
    for _ in range(N >> ht):
        total = join(total, tree)
    return total[l]


more = lambda words: ceil(max(0, words - 6) / 8)     # further output blocks of a challenge
places = []
for line in list(open('../reference/formats.txt'))[:7]:
    rel, f, N, ht, k, j, tb, r, eta, sh, l, g1, g, cap, nz = map(int, line.split())
    elements, T, statement, claims = (31, 4, 4, 1) if rel == 1 else (100, 3, 18, 5)
    e, hb, mu = k // j - 1, (N - 1).bit_length(), nz + 2
    d, rows = k + l + e - 1 + tb, ceil((elements + T + 10 + 2 * nz) / (k // 8))
    nc, tops = rows + j, N >> ht
    law = siblings(N, ht, l, sh)
    assert sum(law.values()) == comb(N, l)
    pJ = Fr(sum(c for w, c in law.items() if w <= cap) * factorial(l), 2 ** (hb * l + g))
    # (words of message, challenge words, grinding bits, range of the nonce), for all rounds but the last
    rounds = [(8 + statement + (sh > 0), 4 * (r + 1) if r else ceil((nc + eta - 1) / 4), g1, 2 ** 24 if g1 else 1),
              (eta * (d + r + 1) // 4, 2 * mu, (mu - 1).bit_length(), 2 ** 16), (6, 2, 3, 2 ** 16)]
    rounds += [(4, 2, 1, 256)] * nz + [(2, 2, 0, 1), (2 * T + 2, 2, 0, 1), (2, 2, 0, 1), (2, 2 * (1 + T + claims), 0, 1)]
    rounds += [(2, 2, 0, 1)] * 4
    last = j * (k + l + e + 1) // 4
    absorb = sum(m > 116 for m, *_ in rounds) + (last > 116)
    tape = (d + r + 1) * ceil((nc + eta + 4 * (sh > 0)) / 32)
    fixed = 2 + tape + N + (N - tops) + 1 + absorb + sum(more(c) for _, c, *_ in rounds)   # key, sid, tape, tree, chain
    tries = sum(2 ** x[2] for x in rounds) + 1 / pJ
    miss = [n * log1p(-p) / log(2) for p, n in [(2.0 ** -x[2], x[3]) for x in rounds if x[2]] + [(float(pJ), 2 ** 24)]]
    refuse = max(miss) + log2(sum(2 ** (x - max(miss)) for x in miss))
    # the extractor, in products of a symbol and a symbol: find the passing positions, solve for the denominator, interpolate
    s = d + 2 + 2 * r
    extract = N * eta * (nc * (r + 1) + d + r + 1) + nc * s * (2 * r + 1) + nc * (r + 1) ** 3 + nc * s * s
    print('format %d: %d rounds, tries %.0f (last round %.0f), n_S %.0f = 2^%.2f, most queries 2^%.2f, refusal 2^%.1f, extractor 2^%.1f'
          % (f, len(rounds) + 1, tries, 1 / pJ, fixed + tries, log2(fixed + tries),
             log2(fixed + sum(x[3] for x in rounds) + 2 ** 24), refuse, log2(extract)))
    print('  tops %d, longest message %d words, longest challenge %d words' % (tops, max(last, *[x[0] for x in rounds]), max(x[1] for x in rounds)))
    if rel == 1 and not sh:
        terms = [1, absorb] + [2 ** (x[2] / 2) for x in rounds]
        places.append(terms)
        free = 16 * (rows - ceil(elements / (k // 8)) + j + eta)
        print('  sum for a %.1f, sum for l %d, bits without wires %d, entropy of an unopened column %d'
              % (sum(terms), l * (1 + ht) + cap // 4 + 2 + sum(2 ** x[2] for x in rounds), free, 16 * (rows - j * (1 - tb))))
print('formats with a shown key and no salt: sum for a, larger term at each place, %.1f' % sum(map(max, *places)))
