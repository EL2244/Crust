# The figures of Section E: covers of 2, 8 and 64 covers like themselves, each meeting Theorem 1 at its own budget.
from model import *


def field(path, key, i=1):
    return next(float(x.split()[i]) for x in open(path) if x.split()[0] == key)


RATES, LADDER = '../../recursion/keeled-escrow-nodes/rates.out', '../three-hash-ladder/'
block = field(LADDER + 'proof_times.out', 'PK', 2) * 1e-3 / field(LADDER + 'sizes.out', 'PK', 2)
attempt, byte, node = (field(RATES, x) * 1e-9 for x in ('wallet_try_ns', 'keel_enc_ns_per_byte', 'keel_hash_ns'))
lg2 = lambda w, *keys: ' '.join('%s 2^%.1f' % (x, log2(w[x])) for x in keys)

print(
    'unit costs: %.0f us a block, %.0f ns a try, %.2f ns a coded byte, %.0f ns a node'
    % (block * 1e6, attempt * 1e9, byte * 1e9, node * 1e9)
)
print(
    'gates: a call computed and uncomputed %d, 16 products with two additions each %d'
    % (2 * 12 * 6400, 16 * (64 * 64 + 63 * 63 + 4 * 63 + 9 + 128))
)
for f, nb in ((2, 14), (8, 16), (64, 19), (8, 17), (64, 20)):
    v, w, n, digest = design(f, nb, 64, 7)
    s = v['shape']
    parts = (block * 2**nb, attempt * w['tries'], byte * 32 * v['length'] + node * 2 * v['length'])
    rate = w['covers'] / 31557600
    print(f'\nfan-in {f}, 2^{nb} blocks, keel of rate 1/64 and degree 7')
    print(
        f"  proof: rows {s['rows']} pieces {s['pieces']} rounds {s['r']} last row 2^{s['last']} e 2^{log2(s['error']):.1f} matrices (rows bits, depth, openings, multiplicity, 1/rate, list)",
        [(x['k'], x['d'], x['t'], x['mu'], round(x['n'] / 2 ** x['m'], 1), x['L']) for x in s['lv']],
        f"first matrix {8e-9*s['rows']*s['lv'][0]['n']:.1f} GB",
    )
    print(
        f"  child: calls {v['child']} (proof {s['calls']}) products {v['products']} share of spare words {v['spare']:.2f}; all children {f*v['child']} calls"
    )
    print(
        f"  keel: witness {v['B']/1e6:.2f} MB k {v['k']} leaves 2^{log2(v['length']):.1f} cap {v['cap']} siblings {v['depth']} positions {v['t']} agreement {v['alpha']:.4f} list {v['list']}",
        f"decoder {v['decode']/4/v['length']:.0f} products a leaf and row, 2^{log2(v['decode']/PER_STEP/v['B']):.1f} steps a byte",
    )
    print(
        f"  on chain {v['public']} B, {v['public']/(f - 1):.0f} a base proof, {v['public']/(f - 1)/1024:.1f} a transaction; body {v['body']/1e6:.2f} MB record {v['record']/1e3:.0f} kB"
    )
    print('  seconds: %.1f = proof %.1f + grinding %.1f + keel %.1f' % (sum(parts), *parts))
    print(
        '  budget:',
        lg2(w, 'covers', 'q', 'T', 'ver', 'top', 'decode', 'view', 'T1'),
        f'covers a second {rate:.1f}, single transactions {rate*(f - 1):.0f}',
    )
    print(
        '  Theorem 1:',
        lg2(w, 'Phi', 'L', 'tL', 'K', 'loss', 'errors'),
        f"J {w['J']} K*tL 2^{log2(w['K']*w['tL']):.1f} node {w['node']} digest {w['digest']} ({digest}) n {w['n']} ({n})",
        f"first term {w['loss']*v['sum']:.2f}",
    )


def row(name, d):
    v, w, n, digest = d
    print(
        f"  {name}: t {v['t']} siblings {v['depth']} on chain {v['public']} body {v['body']/1e6:.2f} node {w['node']} digest {w['digest']} n {w['n']}",
        lg2(w, 'decode', 'q', 'T1', 'errors'),
    )


print('\nother keels at fan-in 2')
for rate, l in ((16, 2), (16, 4), (32, 5), (64, 5), (64, 7), (64, 10), (128, 10), (256, 15)):
    row(f'rate 1/{rate} degree {l}', design(2, 14, rate, l))
print('other budgets at fan-in 2, rate 1/64, degree 7')
for name, kw in (
    ('ours', {}),
    ('ten years', dict(years=10)),
    ('one product a step', dict(per_step=1)),
    ('c = 8', dict(c=8)),
    ('a cover for each transaction', dict(covers=2**40.5)),
    ('b = 2^-20', dict(b=2.0**-20)),
):
    row(name, design(2, 14, 64, 7, **kw))

tau = 2.0**150
worst = lambda bits: max(max(sponge(tau * i / 1000, tau * (1 - i / 1000), 2.0**-bits)) for i in range(1001))
print(
    '\nsponge of capacity 512, time 2^150 split in any way: below the cubic value up to',
    max(x for x in range(200, 513) if worst(x) <= cubic(tau)(2.0**-x)),
    'bits; 512 bits are worth %.1f' % log2(2 * tau**3 / worst(512)),
)
print(
    'digest of 224 bits, stages 2^69 and 2^96: %.2f of the two-stage value'
    % (sponge(2.0**69, 2.0**96, 2.0**-224)[1] / staged(2.0**69, 2.0**96)(2.0**-224))
)
