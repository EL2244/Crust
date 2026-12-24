# Round errors of the wallet and merge IOPs, by Theorem 11 of the page, and the shapes of the merge proofs.
# A shape has 2^nb blocks, a first matrix whose rows are indexed by k0 bits, the block index cut into pieces of ks bits,
# ln lanes and npub public equations.
# Each committed matrix is (k, d, t, mu): 2^k rows (k0 for the first), t strata of 2^d positions, multiplicity mu.
# Challenges take 2^191 values.
from math import log2, isqrt, ceil
from fractions import Fraction
from functools import lru_cache

C = 2**191


def threshold(n, D, mu):
    # least A with A >= (1 + 1/(2 mu)) sqrt(nD); mu = 'u' is unique decoding
    if mu == 'u':
        return (n + D) // 2 + 1
    x = (2 * mu + 1) ** 2 * n * D
    A = isqrt(x) // (2 * mu)
    while (2 * mu * A) ** 2 < x:
        A += 1
    return A


lst = lambda n, D, A: n * (A - D) // (A * A - n * D)


@lru_cache(None)
def bad(n, D, mu, l):
    # bound E on bad challenges for curves of degree l, from part 1 of
    # notes/short-proofs/johnson-correlated-agreement.md; the certificate is checked exactly
    A = threshold(n, D, mu)
    B = isqrt((2 * mu + 1) ** 2 * n // (4 * D))
    H = l * -(-((2 * mu + 1) ** 2) * n // (12 * D))
    assert sum(max(mu * A - D * j, 0) * max(H + 1 - l * j, 0) for j in range(B + 1)) > n * sum(
        (mu - k) * max(H + 1 - l * k, 0) for k in range(mu)
    )
    return (2 * B - 1) * H + Fraction(n - D, A - D) * (l * B + H * (1 + 4 * D * B)) + l * (n - D - 1) * B


def levels(s, mu0=None):
    # (n, D, A, L, E) of each matrix; a decoder at multiplicity mu0 raises the first threshold, and E at the design
    # threshold still bounds the bad challenges
    m = s['nb'] + 8
    o = []
    for i, (k, d, t, mu) in enumerate(s['lv']):
        m -= k
        n, D = t << d, 2**m - 1
        A = threshold(n, D, mu0 if i == 0 and mu0 else mu)
        assert A >= threshold(n, D, mu) and A <= n
        o.append((n, D, A, lst(n, D, A), bad(n, D, mu, 2**k - 1)))
    return o


def errors(s, mu0=None):
    lv = levels(s, mu0)
    L = lv[0][3]
    ks, ln = s['ks'], s['ln']
    assert sum(ks) == s['nb']
    e = [(ln + 1) * 2 ** (s['nb'] + 2), 127, 127, 2 ** (ks[0] + 1) + 3] + [2 ** (k + 1) - 1 for k in ks[1:-1]]
    e += [max(2 ** (ks[-1] + 1) - 1, 2 ** ks[-1] - 1 + s['npub'] + ln, len(ks) + 1), max(65, 2 + 2 * ln)]
    e = [x * L / C for x in e]
    for i, ((n, D, A, L, E), (k, d, t, mu)) in enumerate(zip(lv, s['lv'])):
        e += [
            float(E + (2 ** (k + 1) - 1) * L) / C,
            (lv[i + 1][3] if i + 1 < len(lv) else 1) * (((A - 1) / n) ** t + t / C),
        ]
    return e


def lengths(s):
    # log2 of the number of symbols of each message; 0 for a message that is read in full
    o = [log2(s['lv'][0][2] << s['lv'][0][1])] + [0] * (4 + len(s['ks']))
    for k, d, t, mu in s['lv'][1:]:
        o += [log2(t << d), 0]
    return o + [0]


def decoder_time(s, mu):
    # log2, estimated. List decoding: for each row, Koetter's interpolation with c = n mu (mu+1)/2 conditions and degree B in Y takes (B+1) c^2. Unique decoding: n log^2 n for each row.
    n, D, A = levels(s, mu)[0][:3]
    return (
        log2(s['rows'] * n * log2(n) ** 2)
        if mu == 'u'
        else log2(s['rows'] * ((mu * A - 1) // D + 1)) + 2 * log2(n * mu * (mu + 1) / 2)
    )


eps = lambda s, mu0=None: max(x * 2.0**-b for x, b in zip(errors(s, mu0), s['g']))


def calls(s):
    # hash calls of Check for a merge proof with 512-bit TurboSHAKE256 nodes, counted as in ten_message_shape.py (17
    # words a call, one for tweak and padding; 19,200 AND gates against 10,752)
    c = lambda x: ceil((x + 1) / 17)
    ks = s['ks']
    m = s['nb'] + 8 - sum(x[0] for x in s['lv'])
    ms = (
        [64, 128, 5 << (ks[0] + 1)]
        + [2 << k for k in ks[1:]]
        + [192 + 2 * s['ln'], s['rows'] + 2 ** s['lv'][0][0]]
        + [2 << x[0] for x in s['lv'][1:]]
        + [2**m]
    )
    u = sum(
        t * (c(s['rows'] if i == 0 else 3 << k) + d) + c(8 * t) + 1 for i, (k, d, t, mu) in enumerate(s['lv'])
    ) + sum(c(3 * x + 8) for x in ms)
    return u * 19200 / 10752


def size(s):
    # bytes of the body of such a proof: columns, paths of 64-byte nodes, the messages that are read in full, and the
    # copy of the last weight vector
    ks = s['ks']
    m = s['nb'] + 8 - sum(x[0] for x in s['lv'])
    ms = (
        [64, 128, 5 << (ks[0] + 1)]
        + [2 << k for k in ks[1:]]
        + [192 + 2 * s['ln'], s['rows'] + 2 ** s['lv'][0][0]]
        + [2 << x[0] for x in s['lv'][1:]]
        + [2**m]
    )
    return sum(t * (8 * (s['rows'] if i == 0 else 3 << k) + 64 * d) for i, (k, d, t, mu) in enumerate(s['lv'])) + 24 * (
        sum(ms) + 2**m
    )


g10 = [20, 0, 0, 0, 0, 0, 0, 20, 0, 20]
wallet = dict(nb=11, rows=53, ks=[4, 7], ln=1, npub=8, lv=[(6, 12, 50, 300), (4, 12, 30, 3)], g=g10)
wide = dict(wallet, lv=[(6, 12, 52, 300), (4, 12, 30, 5)])


def merge(nb, fan, target=130):
    # cheapest Check among shapes with 200 rows, a first rate near 1/4, three pieces of the block index, later codewords
    # at most half as long as the one before, 30 grinding bits in the first round and 20 in each round that draws
    # positions, and every round error at most 2^-target. Each child brings fewer than 2^13 public equations.
    @lru_cache(None)
    def fit(m, k, d, nxt):
        D = 2**m - 1
        for t in range(8, 200):
            n = t << d
            for mu in (3, 5, 10, 30, 100, 300):
                A = threshold(n, D, mu)
                if (
                    2 * D < n
                    and A < n
                    and log2(nxt) + t * log2((A - 1) / n) - 20 <= -target - 0.01
                    and log2(bad(n, D, mu, 2**k - 1)) - 191 <= -target - 0.01
                ):
                    return (k, d, t, mu), lst(n, D, A)

    @lru_cache(None)
    def rest(m):
        # (cost, matrices, list size of the first of them) for a folded row of 2^m entries: the row sent in full, and
        # the best choice for each size of the next matrix
        o = [(ceil((3 * 2**m + 9) / 17), (), 1)]
        for k in (3, 4, 5, 6):
            if m - k < 6:
                continue
            for d in range(m - k - 4, m - k + 3):
                p = []
                for c, lv, L in rest(m - k):
                    f = fit(m - k, k, d, L)
                    if not f:
                        continue
                    w = (f[0][2] << d) * (3 << k)
                    if lv and (lv[0][2] << lv[0][1]) * (3 << lv[0][0]) > w / 2:
                        continue
                    p.append(
                        (
                            c
                            + f[0][2] * (ceil(((3 << k) + 1) / 17) + d)
                            + ceil((8 * f[0][2] + 1) / 17)
                            + ceil((3 * (2 << k) + 9) / 17)
                            + 1,
                            (f[0],) + lv,
                            f[1],
                        )
                    )
                o += sorted(p)[:1]
        return o

    best = None
    a = (nb - 2) // 3
    ks = [nb - 2 * ((nb - a + 1) // 2), (nb - a + 1) // 2, (nb - a + 1) // 2]
    for c, lv, L in rest(nb):
        f = fit(nb, 8, nb - 5, L)
        if not lv or (lv[0][2] << lv[0][1]) * (3 << lv[0][0]) > (f[0][2] << f[0][1]) * 100:
            continue
        s = dict(
            nb=nb,
            rows=200,
            ks=ks,
            ln=1,
            npub=fan << 13,
            lv=[f[0]] + list(lv),
            g=[30] + [0] * 7 + [20, 0] * len(lv) + [20],
        )
        if not best or calls(s) < calls(best):
            best = s
    return best


big, mid, top = merge(23, 2**11), merge(18, 2**6), merge(20, 2**6)
if __name__ == '__main__':
    for name, s in (
        ('wallet, 256-bit nodes', wallet),
        ('wallet, wide nodes', wide),
        ('merge of 2^11 wallet proofs', big),
        ('merge of 2^6 wallet proofs', mid),
        ('merge of 2^6 merges', top),
    ):
        print(name, 'nb', s['nb'], 'pieces', s['ks'], 'matrices (k,d,t,mu)', s['lv'], 'messages', len(s['g']))
        for n, D, A, L, E in levels(s):
            print('  n %d D %d rate 1/%.1f A %d L %d log E %.1f' % (n, D, n / (D + 1), A, L, log2(E)))
        print('  log lengths', [round(x, 1) for x in lengths(s)])
        print('  bits of each round before grinding', [int(-10 * log2(x)) / 10 for x in errors(s)])
        print(
            '  after grinding',
            [int(10 * (b - log2(x))) / 10 for x, b in zip(errors(s), s['g'])],
            'weakest %.2f' % -log2(eps(s)),
        )
        print(
            '  decoders (mu, bits of eps, log time)',
            [
                (mu, int(-10 * log2(eps(s, mu))) / 10, round(decoder_time(s, mu), 1))
                for mu in (s['lv'][0][3], 30, 10, 3, 'u')
                if mu == 'u' or mu <= s['lv'][0][3]
            ],
        )
        if s['rows'] == 200:
            print(
                '  hash calls of Check with 512-bit nodes',
                round(calls(s)),
                'body kB',
                round(size(s) / 1000),
                'stub bytes with 64-byte digests',
                64 * len(s['g']) + sum((b + 13) // 8 for b in s['g'] if b),
            )
