# Exact counts for the nonce searches (Sections 5, 9 and 10): tries, the bound n_S, the simulator's worst case,
# the chance of a refusal with full nonce ranges and with the device's limits, and the expected hash calls.
from fractions import Fraction as Fr
from math import ceil, comb, factorial, log2, log1p, log


def siblings(N, ht, l):
    """Number of l-subsets of the N positions that need s siblings, for each s."""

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

    tree = {0: {1: 1}, 1: {0: 1}}  # a subtree with nothing opened is one sibling
    for _ in range(ht):
        tree = join(tree, tree)
        tree[0] = {1: 1}
    total = {0: {0: 1}}
    for _ in range(N >> ht):
        total = join(total, tree)
    return total[l]


def miss(p, tries):
    """log2 of the probability that no try is good."""
    return tries * log1p(-float(p)) / log(2)


def add(logs):
    top = max(logs)
    return top + log2(sum(2 ** (x - top) for x in logs))


blocks = lambda words: ceil(words / 8)
more = lambda words: blocks(max(0, words - 6))  # further output blocks of a challenge

# relation: gates, rows, words of the statement and of the secret, linear constraints
SHOWN, HIDDEN = (480, 16, 4, 4, 1), (1536, 19, 18, 8, 5)
for name, rel, N, ht, k, l, eta, gG, gJ, cap, mu1, cutJ in (
    ('short set (format 81)', SHOWN, 3328, 7, 8, 15, 5, 10, 6, 107, 5, 135001),
    ('fast set (format 82)', SHOWN, 1024, 6, 8, 20, 5, 0, 9, 98, 5, 36001),
    ('short set with a hidden key (format 83)', HIDDEN, 3072, 7, 16, 17, 6, 10, 2, 113, 7, None),
    ('fast set with a hidden key (format 84)', HIDDEN, 1536, 6, 16, 20, 6, 0, 1, 110, 7, None),
):
    gates, rows, statement, secret, linear = rel
    d, nb, tops, cols, kappa = k + l - 1, (N - 1).bit_length(), N >> ht, rows + 2 + eta, k.bit_length() - 1
    products = ceil(gates / (4 << mu1))
    mu = mu1 + (products - 1).bit_length()
    law = siblings(N, ht, l)
    assert sum(law.values()) == comb(N, l)
    good = sum(c for s, c in law.items() if s <= cap)
    pJ = Fr(good * factorial(l), 2 ** (nb * l + gJ))
    # (words of message, challenge words, probability that a nonce is good, full range, device's limit)
    rounds = [
        (8 + statement, rows + 1 + eta, Fr(1, 2**gG), 2**24 if gG else 1, 28 << gG if gG else 1),
        (eta * (d + 1), 2 * mu, Fr(1, 2 ** (mu - 1).bit_length()), 2**16, 999),
        (6, 2, Fr(1, 8), 2**16, 999),
    ]
    rounds += [(4, 2, Fr(1, 2), 256, 256)] * mu1
    rounds += [
        (2, 2, 1, 1, 1),
        (2 * products + 2, 2, 1, 1, 1),
        (2, 2, 1, 1, 1),
        (2, 2 * (1 + products + linear), 1, 1, 1),
    ] + [(2, 2, 1, 1, 1)] * 3
    rounds += [(4, 2, Fr(1, 2) * (1 - Fr(1, 2**128)), 256, 256)] * kappa
    rounds += [(2 * d, 6, pJ, 2**24, cutJ)]
    tries = sum(1 / Fr(r[2]) for r in rounds)
    nodes, tape, extra = N - tops, cols * blocks(d + 1), sum(more(c) for _, c, *_ in rounds)
    # queries of one signing, apart from the tries of its nonces: key, sid, tape, leaves, nodes, root, chain
    P = 1 + 1 + tape + N + nodes + 1 + sum(m > 116 for m, *_ in rounds) + extra
    C = (
        1
        + blocks(statement + 4)
        + blocks(20 + statement + secret)
        + tape
        + blocks(cols) * N
        + nodes
        + blocks(4 * tops)
        + sum(blocks(m + 1) - 1 for m, *_ in rounds)
        + extra
    )
    # compressions in suite P with first blocks cached, as the reference code counts them (key generation left out)
    chain = sum(15 + blocks(m - 116 + 4) - 1 if m > 116 else blocks(m + 4) - 1 for m, *_ in rounds) + extra
    fixed = 3 + blocks(statement + 4) + blocks(4 * tops) + chain
    sign = fixed + blocks(20 + statement + secret) + tape + blocks(cols) * N + nodes + tries
    # the verifier hashes l + s - tops nodes when the opening has s siblings
    path = sum(Fr(c * (l + s - tops), good) for s, c in law.items() if s <= cap)
    verify = fixed + len(rounds) + blocks(cols) * l + path
    print(name)
    print(
        '  a nonce for J is good with probability 2^%.2f; all positions below N: 2^%.2f'
        % (log2(pJ), l * (log2(N) - nb))
    )
    print('  expected tries in all %d rounds: %.0f' % (len(rounds), tries))
    print(
        '  n_S: suite P %.0f = 2^%.2f, suite C %.0f = 2^%.2f' % (P + tries, log2(P + tries), C + tries, log2(C + tries))
    )
    print(
        '  queries of one signing with every search at the end of its range: 2^%.2f'
        % log2(C + sum(r[3] for r in rounds))
    )
    print('  refusal with full ranges: 2^%.1f' % add([miss(p, full) for _, _, p, full, _ in rounds if p != 1]))
    if cutJ:  # the device also refuses a zero rho
        print(
            '  refusal on the device: 2^%.1f'
            % add([miss(p, cut) for _, _, p, _, cut in rounds if p != 1] + [log2(kappa) - 128])
        )
    print('  expected hash calls in suite P: sign %.0f, verify %.2f' % (sign, verify))
