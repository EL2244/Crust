# Finite checks and counts at d0=10, d1=11, q=43. Proof sizes, times per call and sort rates are inputs.
from math import log2, ceil, factorial


def iv(l, p, D):
    return (p << (D - l), (p + 1) << (D - l))  # node = (depth, prefix)


def cover(a, u, D):
    return [(l, (u >> (D - l)) ^ 1) for l in range(1, D + 1) if (u >> (D - l)) & 1 and ((u >> (D - l)) << (D - l)) > a]


def A(u, nu, D):
    return {(l, (u + j) >> (D - l)) for j in range(nu) for l in range(1, D)}


# 1. privacy: every node shown for a target avoids A and the challenge leaves, and lies under a left sibling of the path
D = 6
n = 0
for nu in (1, 2, 3):
    for us in range(0, 2**D - nu + 1):
        bad = A(us, nu, D) | {(D, us + j) for j in range(nu)}
        top = cover(-1, us, D)
        shown = [v for u in range(1, us + 1) for a in range(u) for v in cover(a, u, D)]
        shown += [(D, u + j) for u in range(0, us - nu + 1) for j in range(nu)]
        for l, p in set(shown):
            assert (l, p) not in bad and any(l >= m and p >> (l - m) == r for m, r in top)
            n += 1
print(
    '1 shown nodes avoid A, depth 6, checks',
    n,
    '; max |A| depth 13',
    [max(len(A(u, nu, 13)) for u in range(8192 - nu + 1)) for nu in (1, 2, 3)],
)
# 2. a cover of a range that includes epoch u yields its nullifier; how often a cover from u+2 also yields that of u+1
D = 13
assert all(
    any(iv(l, p, 6)[0] <= u < iv(l, p, 6)[1] for l, p in cover(a, v, 6))
    for u in range(63)
    for a in range(u + 1)
    for v in range(u + 1, 64)
)
for k in (1, 103):
    t = [min(iv(l, p, D)[0] for l, p in cover(u + 2, u + 2 + k, D)) <= u + 1 for u in range(1, 8192 - k - 3)]
    print('2 range', k, 'cover from u+2 reaches u+1:', round(sum(t) / len(t), 3))
# 3. costs of the wallet, the service, the chain and validators
# assumed inputs: ms of a hiding proof, its path steps and its fully wired calls; seconds per native call; keys sorted
# per core-second; GB of a proof
MS = 205
PS, CS = 1983, 1755
CALL = 13e-9
SORT = 2**26 / 6.34
GB = 1.08
# oracle queries of one wallet proof in the main shape: leaves of 60 and 48 words, ternary trees at 4/7 calls per leaf,
# two grinds
trees = lambda shape: sum(n * (1 + ceil((8 * w - 96) / 64) + 4 / 7) for n, w, g in shape)
grinds = lambda shape: sum(2**g for n, w, g in shape)
WALLET = ((48 * 2**12, 60, 18), (28 * 2**12, 48, 19))
QP = trees(WALLET) + grinds(WALLET)
# the same for an entry of 2^20 calls: the trees of the shape for 24,801 calls, scaled as its times are
ENTRY = ((106 * 2**12, 51, 18), (54 * 2**11, 48, 18), (35 * 2**10, 48, 15))
QE = trees(ENTRY) * 2**20 / 24801 + grinds(ENTRY)
B = 4096
ep = B * 75
q = 3**11 // B
print(
    '3 q',
    q,
    '3^10',
    3**10,
    'max claims',
    2**20 // 27,
    'list MB',
    q * B * 32 / 1e6,
    'wallet calls',
    13 + 7 + 21,
    13 + 12 + 7 + 21,
    'receipt bytes',
    64 * 21 + 32 + ceil(21 * log2(3) / 8) + 3,
    'tags',
    7 + 30 + 1 + 24,
)
ms = lambda n: (n * MS / PS, n * MS / CS)  # a share of the proof's time, at the best and the worst rate
for n in (28, 53, 81):
    print('  ms', n, [round(x, 1) for x in ms(n)])
print(
    '  ms saved against routed nullifiers, whose 221 calls add 9 to 13 ms:',
    [round(x * (221 - 81) / 221, 1) for x in (9, 13)],
)
REC = 154  # ms for the circuit that absorbs one proof by recursion
print(
    '  saved ms: recursion',
    round(REC - ms(28)[1]),
    round(REC - ms(28)[0]),
    'local proving',
    round(2092 * MS / PS - ms(53)[1]),
    round(2092 * MS / PS - ms(53)[0]),
    '; service ms for 2075 calls',
    round(2075 * 1190 / 24801),
)
for tps, d in ((100, 18), (50000, 24)):
    inp = tps * 150
    yr = 103 * (d + 1) + 110 + 8
    base = d + 1 + 8
    ext = (7 + 7 + 21 + d + 1 + 1, 7 + 7 + 21 + d + 1 + 1 + 12)
    N = 9 * tps * ep
    print(
        'tps',
        tps,
        'year',
        yr,
        'base',
        base,
        'ext',
        ext,
        'ready/yr',
        103 * ext[0],
        103 * ext[1],
        'cap/block',
        (3**d - 1) // B,
        'tx/s',
        round((3**d - 1) / B / 675),
        'local',
        103 * (d + 1) + 110 + 25,
        'KB',
        103 * (64 * d + 64) / 1e3,
        's',
        round((103 * (d + 1) + 135) * MS / 1e3 / PS, 3),
    )
    # batch proofs: calls, bytes, verifier s, prover s (inputs; the last row is scaled from the first)
    for size, by, v, pr in (
        (24801, (181912, 181912), (0.0154,), 1.19),
        (2**17, (2.10e6, 2.10e6), (0.011, 0.019), 0.6),
        (2**20, (2e5, 4e5), (0.0154 * 2**20 / 24801,), 1.19 * 2**20 / 24801),
    ):
        c = size // yr
        print(
            '  size',
            size,
            'claims',
            c,
            'B/claim',
            [round(x / c) for x in by],
            'verify ms/claim',
            [round(1e3 * x / c, 2) for x in v],
            'prove ms/claim',
            round(1e3 * pr / c),
            'share year/base/ext',
            [round(q * (size // y) / inp, 4) for y in (yr, base, ext[0])],
            'entries needed',
            round(inp / c, 1),
            'MB',
            [round(inp / c * x / 1e6, 1) for x in by],
            's',
            [round(inp / c * x, 1) for x in v],
            'full block MB',
            [round(q * x / 1e6, 1) for x in by],
            'ready B/yr',
            round(103 * ext[0] * by[0] / size),
            round(103 * ext[1] * by[1] / size),
            'ext/epoch',
            [q * B * (size // e) for e in ext],
        )
    print(
        '  burst calls %.2e sort GB %.1f hash core-s %.0f sort core-s %.0f calls per s over 64 blocks %.0f store TB %.1f %.1f releases MB/block %.0f years, wallets %.1f with entries %.1f'
        % (
            1.5 * N,
            32 * N / 1e9,
            1.5 * N * CALL,
            N / SORT,
            1.5 * N / (64 * 75),
            32 * N * 103 / 1e12,
            80 * N * 103 / 1e12,
            tps * 7.5,
            2**62.5 / QP / tps / 31557600,
            2**62.5 / (QP * tps + QE * min(q, ceil(inp / (2**20 // yr))) / 75) / 31557600,
        )
    )
print(
    'queries per proof',
    round(QP),
    'per entry of 2^20 calls %.2e' % QE,
    'log2 of proofs at 2^62.5',
    round(62.5 - log2(QP), 1),
    'at 2^42.5',
    round(42.5 - log2(QP), 1),
    'at 2^20 calls: GB',
    round(GB * 2**20 / 24801),
    'prover s',
    round(1.19 * 2**20 / 24801),
    'verifier s',
    round(0.0154 * 2**20 / 24801, 2),
    '; releases, core-s per block',
    7500 * 2.8e-3,
)
# 4. standard hash mode, 100 tx/s
dS = ceil(log2(9 * 100 * ep + 1))
yr = 103 * (dS + 1) + 110 + 9
print(
    '4 binary dS',
    dS,
    'year',
    yr,
    'claims',
    2**20 // yr,
    'entries',
    15000 / (2**20 // yr),
    'max claims',
    2**20 // (dS + 1 + 9),
    'wallet calls',
    13 + 12 + 8 + 15 + 18,
    'note path',
    dS + 1 + 13,
    'receipt bytes',
    32 * 33 + 32 + 5 + 3,
)
# 5. words of 48 bytes for profile P2: a leaf packs the salt, the word for (a,u) and 13 keys, 32 bytes each; input: 840
#    ms for 1,983 calls of BLAKE2b-384
words = ceil(15 * 32 / 48)
mu = ceil((words - 1) / 2)
w = 13 + 12 + mu + 21
print(
    '5 P2 words',
    words,
    'leaf calls',
    mu,
    'wallet calls',
    w,
    w + 28,
    'us per call',
    round(840e3 / PS),
    'ms',
    [round(x * 840 / PS) for x in (w, w + 28)],
    'receipt bytes',
    96 * 21 + 32 + ceil(21 * log2(3) / 8) + 3,
    'year',
    103 * 19 + 110 + mu + 1,
)
print('5 releases, GB per block, at the 287,968 bytes of a wallet proof for P2:', round(7500 * 287968 / 1e9, 2))
# 6. log2 of the terms of Lemma 7(b)
for lam, Q in ((256, 64), (384, 128)):
    print(
        '6 zk',
        lam,
        Q,
        'reprog',
        round(log2(1.5) + 46 + (Q - lam) / 2, 1),
        'o2h',
        1 + Q + (40 - lam) / 2,
        'reaches 1 at',
        (lam - 40) / 2 - 1,
        'salt',
        80 + 30 - lam,
    )
# the price of seeded randomness for 2^40 proofs at the generic quantum value t^2 / 2^bits, and the error of one view
for bits, t in ((256, 64), (384, 128)):
    print('6 seed', bits, t, 'term', 40 + 2 * t - bits, 'reaches 1 at', (bits - 40) / 2)
print('6 view error for a term of 2^-43:', -43 - 40)
# 7. bits lost in Theorem 4: fixed targets, adaptive targets, and 2^40 keys and occurrences with any number of
#    challenges
for lab, L in (('fixed', log2(100)), ('adaptive', log2(100 * 2**27)), ('many', log2(2 * 2**40 + 96 * 2**13 * 2**40))):
    print(
        '7 loss', lab, round(L, 2), 'reaches 1 at', round(256 - L, 2), 'classical,', round((256 - L) / 2, 2), 'quantum'
    )
assert 2 * (2 + 48 * 2**27) <= 100 * 2**27


# 8. simulating the oracle with quantum random-access memory, by Lemma 6 of tower-quantum-theorem.md: log2 of gates per
#    query, of qubits and of the error, for 2^lq queries, points of a bits and answers of n bits; a call costs 2^15
#    gates
def sim(lq, a, n, more=0):
    mu = ceil(lq)
    r = 3 * mu + 28 + 2 * more
    B = next(b for b in range(2, 999) if factorial(b) >= 2 ** (2 * mu + 27 + 2 * more))
    k = r - mu
    We = k + a + n + 1
    s = 2 * a * r + 2 * B * (r * r + 4 * r) + B * (20 * k + 8 * We + 40) + 3 * mu + 2 * a + 11 * n + k + 64
    err = log2(6) + lq + log2(1 / factorial(B) + 2.5 * 2.0 ** (mu - r)) / 2
    return log2(s), mu + log2(B * We), err


for lab, a, more in (('826 bits', 826, 0), ('826 bits, smaller error', 826, 54), ('2^21 bits', 2**21, 0)):
    s, t, e = sim(62.5, a, 384, more)
    print('8 P1', lab, 'gates %.1f calls %.1f qubits %.1f error %.1f' % (s, 62.5 + s - 15, t, e))
print('8 gates for the smaller error, factor %.1f' % 2 ** (sim(62.5, 826, 384, 54)[0] - sim(62.5, 826, 384)[0]))
print('8 roots of all epochs, log2 of bits', log2(2**13 * 256))
lq = max(x / 10 for x in range(640, 1280) if x / 10 + sim(x / 10, 1338, 640)[0] - 15 <= 128)
print('8 P2 1338 bits: simulation within 2^128 calls up to', lq, 'gates %.1f' % sim(lq, 1338, 640)[0])
