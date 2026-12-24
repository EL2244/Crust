# Times for the wallet, for admission and for validators, and the other figures of Sections F to H that follow from a
# formula.
# Inputs: sets.json, rates.out, the base page's timings.out for the prototype's block proof and for plain recursion, and
# the times of the wide prover.
from math import *
import re
import parameters as par

R = par.RATE
S = par.sets()
lo = lambda x: round(min(x), 1)
hi = lambda x: round(max(x), 1)
T = open(par.HERE + '/../registered-escrow-leaves/timings.out').read()
P1 = T[T.index('key per proof') :]
num = lambda p, t: float(re.search(p, t).group(1))
PROTO = dict(block=num(r'per wallet proof ([\d.]+) ms', P1), verify=num(r'verified in ([\d.]+) ms', P1))
PLAIN = dict(
    upload=num(r'calls, (\d+) kB', T),
    merge=num(r'tree of 1,024: ([\d.]+)', T),
    wide=[
        float(x)
        for x in re.search(
            r'final proof ([\d.]+) to ([\d.]+)',
            open(par.HERE + '/../../short-proofs/wide-aggregation-level/estimates.out').read(),
        ).groups()
    ],
)
s100 = S[:3]
print(
    'extractor steps 2^%d' % log2(par.TE),
    '; columns of a cover of 2^22 calls 2^%.1f' % log2(2**22 * 144 * 16 / 64),
    '; largest run of Check',
    round(max(par.leaf(s, n)['check'] for s in S for n in (128, 1024, 4096, 8192))),
    '; own Check of such a cover',
    round(max(par.cover(s, dict(check=2**22 / 64), 63)['check'] for s in S)),
)
big = [par.cover(s, dict(check=2**22 / 64), 63) for s in S]
print(
    'most rounds, listed and wide: cover of 2^22 calls',
    max(c['rl'][1] for c in big),
    max(c['rw'] for c in big),
    '; leaf node of 8,192',
    max(par.leaf(s, 8192)['rl'][1] for s in S),
    max(par.leaf(s, 8192)['rw'] for s in S),
)
print(
    'log2 of interpolation steps per symbol at rates 1/4 and 1/16',
    [round(log2(16 * 17 / 2 * (16 * r * 33 // 32 + 1) ** 2), 1) for r in (2, 4)],
)
te = par.TE
b0 = [par.bits(**{k: s[k] for k in par.KW}) for s in S]
par.TE = 16 * te
print(
    'bits lost to a decoder 16 times as slow',
    [round(b - par.bits(**{k: s[k] for k in par.KW}), 2) for b, s in zip(b0, S)],
)
par.TE = te
print(
    'disclosed MB per slot',
    [round(s['B'] / 1e6, 2) for s in s100],
    'per node of 1,024',
    [round(s['B'] * 1024 / 1e6) for s in s100],
)
# kept for every node: digests and keel
kept = [par.leaf(s, n)['keel'][2] + d for s in s100 for n in (128, 1024, 4096, 8192) for d in par.leaf(s, n)['dig']] + [
    c['keel'][2] + d
    for s in s100
    for n in (128, 8192)
    for ch in (1, 8)
    for c in [par.cover(s, par.leaf(s, n), ch)]
    for d in c['dig']
]
print('kB kept per node, least and most', lo(kept) / 1e3, hi(kept) / 1e3)
print('map and label bytes', par.MAP)
# wallet
grind = 2**22 * R['wallet_try_ns'] * 1e-6
w = R['wallet_proof_ms'] + 2 * grind + R['tags_ms'] + R['tag_tree_ms'] + R['enc2_ms'] + R['tree2_ms']
print(
    'wallet ms: proof',
    R['wallet_proof_ms'],
    'one grind',
    round(grind),
    'tags and their tree',
    round(R['tags_ms'] + R['tag_tree_ms']),
    'tree 2',
    round(R['enc2_ms'] + R['tree2_ms']),
    'total',
    round(w),
    '; 99th percentile of a grind, in means',
    round(log(100), 1),
)
print('encodings MB', S[0]['MB'], round(S[0]['n2'] * 128 / 1e6))
# admission: the wallet proof's check, and two samples of t2 subtrees
print(
    'admission ms: check',
    R['upload_check_ms'],
    'subtrees',
    round(2 * S[1]['t2'] * R['subtree_us'] / 1e3, 1),
    'total',
    [round(R['upload_check_ms'] + 2 * s['t2'] * R['subtree_us'] / 1e3, 1) for s in s100],
)
# validator: per part, the prototype's record, then dx, q2 (two blocks of output), five tags, and four more blocks of
# the longer record
print('validator us per part', round(R['record_us'] + (8 * 2 + 4) * R['scalar_H_ns'] / 1e3, 1))
# per node: its keel and chain; for each unit of its Check, 52 products in F (a quarter of one in E) and two in E for
# each of 8.5 symbols, which give its weights in its cover
for i, s in enumerate(s100, 1):
    lf = par.leaf(s, 1024)
    cv = par.cover(s, lf, 8)
    for name, x in (('leaf node', lf), ('cover', cv)):
        t, lv = x['keel'][:2]
        a = (t * (lv + 1) + x['rl'][1] + x['rw']) * 2 * R['scalar_H_ns'] / 1e6
        c = x['check'] * (52 / 4 + 17) * R['E_mul_ns'] / 1e6
        print(
            'validator ms, set',
            i,
            name,
            ': keel and chain',
            round(a, 2),
            'weights in its cover',
            round(c, 1),
            'with the time to verify the prototype',
            round(PROTO['verify'] + a + c),
        )
# comparisons
tot = [par.total(s, 1024)[0] for s in s100]
up = [s['upKB'] for s in s100]
print(
    'aggregator ms',
    lo(tot),
    hi(tot),
    'over the wide prover',
    round(min(tot) / PLAIN['wide'][1]),
    round(max(tot) / PLAIN['wide'][0]),
    'over the prototype',
    round(min(tot) / PROTO['block'], 1),
    round(max(tot) / PROTO['block'], 1),
    '; upload over plain recursion',
    round(min(up) / PLAIN['upload']),
    round(max(up) / PLAIN['upload']),
    '; time over plain recursion',
    round(min(tot) / PLAIN['merge'], 1),
    round(max(tot) / PLAIN['merge'], 1),
)
print(
    'aggregator ms beside the proved calls, keel and cover',
    [round(s['ms'] - s['calls'] * par.CALL, 1) for s in S],
    'segment',
    round(4 * (S[0]['msg'] + par.EXTRA) * par.ENCODED_BYTE / 1e6),
    'checks',
    round(par.NATIVE / 1e6),
    '; us per call',
    round(par.CALL * 1e3, 1),
)
print('floor of B(p) under the work-factor bound 2^%.1f' % log2(par.adv('W', 256, par.TE)))
print('transactions per second for one and eight nodes per block', round(1024 / 75), round(8192 / 75))
# Section F, at 2^37 proofs
print('log2 eps_wi', [round(0.5 * (1 + 37 + log2(s['n']) - 256), 1) for s in s100[1:]])
print(
    'equal nonces 2^%d' % (37 - 121),
    '; kdf term reaches 1 at 2^%d, or 2^%d with single-use keys' % (128 - 37, 160 - 37),
)
print('at 2^43 proofs: equal nonces 2^%d' % (43 - 121), '; kdf term reaches 1 at 2^%d' % (128 - 43))
# without the hybrid: 2 eps_kdf at t = (k + 1) T calls, for k proofs with one dx


def kdf_bits(k, N=2.0**37):
    a, b = 0.0, 128.0
    for _ in range(60):
        x = (a + b) / 2
        t = (k + 1) * 2.0**x + N
        a, b = (x, b) if 2 * (k * t / 2.0**128 + (t / 2.0**256) ** 2) < 1 else (a, x)
    return round(a, 1)


print('whole game: twice the kdf term reaches 1 at log2 T', {k: kdf_bits(k) for k in (1, 16)})
print('generic key search, classical and quantum bits', [(x, x // 2) for x in (160, 128)])
print('admission lemma', [round(((k - 1) / k) ** (k - 1) / k, 3) for k in (2, 3, 4)])
# Section G
print(
    'Theorem 3 constants',
    round(log2(1.6) + 1 / log(2), 2),
    round(2.2 + log2(e), 2),
    '; wallet time in tries 2^%.1f' % log2(w * 1e6 / R['wallet_try_ns']),
)
print('Theorem 4 digest bytes', [ceil((x - 22) / 8) for x in (198, 200)])
print(
    'least keel points, full entropy and ciphertext only',
    [ceil((83 - 2) / log2(2 * 8 * x)) for x in (1, S[1]['B'] / par.SHAPE[3])],
    '; points checked',
    87 * 11,
)
# proof-of-work tags
print(
    'proof-of-work tags: bits',
    5 * 20,
    'queries',
    5 * 2**20,
    'index bytes',
    ceil(5 * log2(5 * 2**20) / 8),
    'calls saved',
    [s['tagcalls'] for s in s100],
    'ms',
    [round(s['tagcalls'] * par.CALL, 1) for s in s100],
)
