# On-chain bytes and the block prover's work with piles, from the measured lengths of the logged design's block proofs
# (SEALS).
# Times are a model on the measured times of the design's prototype: s1 interpolates the core-seconds of a block proof by its hash calls, D is the
# block prover's other work for a payment (taken at the validator's rate), and F4, F1 are the seconds for merge proofs
# of four slots and one.
# B holds, for each size of pile proof, the hash calls that check it: the prototype's (pile-proof/) at 128 and 512, and
# estimates at 32 and 256.
# Output: P in a free slot ('free'), under one more four-slot merge proof ('four') or as a full item ('item');
# 'head' is the hash calls per line that open P's port, and dB the change in bytes per payment.
import os, re, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/logged-design'))
from block_bytes import *

rnd_ = round
round = lambda x, k=None: rnd_(float(x), k)
M = {}
for k, q, n, tops, p, by in SEALS:
    if k != 'pair':
        M.setdefault(ent(kind(k, q, n, tops, p)[0])[0], []).append(by)
K = sorted(M)
V = [np.mean(M[k]) for k in K]
sb = lambda s: float(np.interp(np.log(ent(s)[0]), np.log(K), V))
CHAIN = os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../systems/logged-design/chain/')
TM = [
    tuple(map(float, x))
    for x in re.findall(
        r'TIME M +(\d+) payments: proving ([0-9.]+).*validation ([0-9.]+)', open(CHAIN + 'run_times.out').read()
    )
]
D = (TM[-1][0] * TM[-1][2] - TM[-2][0] * TM[-2][2]) / (TM[-1][0] - TM[-2][0]) / 1e3
s1 = lambda s: float(np.interp(ent(s)[0], [ent(953 + 11 * n)[0] for n, t, v in TM], [t - D * n for n, t, v in TM]))
B = {
    32: (1055, 0.17, 0.19, 0.065),
    128: (1069, 0.17, 0.19, 0.065),
    256: (1194, 0.21, 0.27, 0.115),
    512: (1442, 0.30, 0.37, 0.222),
    # by class: calls, prover seconds (low, high, less grinding). The ranges at 128 and 512 hold the medians of
    # times.out
}
F4, F1 = (
    float(re.search(k + r'-slot merge proof.*proving s [0-9.]+ / ([0-9.]+)', open(CHAIN + 'times.out').read())[1])
    for k in ('four', 'one')
)
# encrypted bytes a line at size 512: sa, Y1, out, cr, three siblings, the nonce and 27.5 switch bits; at the seam also
# s' and 19 more bits
SW = (32 + 3 * 64 + 3 * 64 + 4 + ceil(27.5 / 8), 32 + 3 * 64 + 3 * 64 + 4 + 32 + ceil(46.5 / 8))
print('encrypted bytes a line', SW)
for n, cl in ((910, (512, 512)), (300, (512,)), (75, (128,)), (17, (32,))):
    t = 953 + 11 * n
    print(n, cl, 'base', ent(t)[0], round(sb(t)), round(F1 + s1(t) + D * n, 2))
    for hd in (1.42, 2):
        a = 953 + sum(ceil(hd * c) + 8 for c in cl)
        b = 953 + sum(ceil(hd * c) + B[c][0] for c in cl)
        for nm, x, nd in (('free', a, 0), ('four', a, 1), ('item', b, 0)):
            work = [
                round(sum(B[c][i] for c in cl) + 0.02 * len(cl) * (i == 3) + nd * F4 + F1 + s1(x) + D * n, 2)
                for i in (3, 1, 2)
            ]
            print(
                '  head',
                hd,
                nm,
                'sites',
                x,
                'entry',
                ent(x)[0],
                ent(x)[0] in M,
                'dB',
                round((sb(x) - sb(t) + 428 * len(cl) + 543 * nd) / n + 2, 1),
                'modelled s: 3 bits fewer, low, high',
                work,
                [round(u / (F1 + s1(t) + D * n), 2) for u in work],
            )
# First stage: each P is a thin full item, which hashes its plain ports and its encrypted witness. As for the lift proof
# (Section 7 of the page on lifting anchors), we charge 328 bytes for its entries in step 2 of S4. A group's item stays
# within its 1,856 calls.
# Block proofs grow in steps, so the change is averaged over neighboring block sizes.
sites = lambda c: B[c][0] + c * 13.5 / 6528 * 80 + c * (1.42 + SW[1] / 136)


def first(m):
    cl = [512] * (m // 512) + ([min(c for c in B if c >= m % 512)] if m % 512 else [])
    u = [0, 0, 1, lg(m), 0, 0, 0, 1]
    return (size(m * 1856 + sum(map(sites, cl)), u) - size(m * 1856, u) + (428 + 328) * len(cl)) / m + 2


print('stage 1 sites of P by size', {c: round(sites(c)) for c in B})
print(
    'stage 1 dB',
    [
        (n, round(np.mean([first(m) for m in range(n - w, n + w + 1)]), 1))
        for n, w in ((910, 90), (300, 40), (75, 12), (17, 3))
    ],
)
# Rows by size: 61.5 per group and 4/3 per switch. The seam adds a network and about 5.3 hash calls of 4 rows per group.
# The encrypted witness adds a row for every 34 bytes.
Bn = lambda N: N // 2 * (2 * int(log2(N)) - 1)
for N in (512, 1024):
    r = 61.5 * N + 4 / 3 * (Bn(2 * N) + Bn(N))
    print(
        N,
        round(r),
        'with encrypted witness',
        round(r + N * SW[0] / 34),
        'and at the seam',
        round(r + N * (21 + SW[1] / 34) + 4 / 3 * Bn(2 * N)),
    )
