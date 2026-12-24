#!/usr/bin/env python3
# The tables and figures of Section S9: classical bits and bytes of the six-round sets, under hash bounds L, P and C.
# Bits and logarithms of work are rounded down.
import os, sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/ledger-readings'))
from math import floor, log2
from classical import DIGEST_BYTES_C, L0, MEAS, SETS, bits, claim, form, leaf, pick, seal, terms

NAMES = ('112', '120', '128')
CODING_TIME = {'112': 1, '120': 1, '128': 2.5}   # the block prover's coding time per lane, against the 112-bit set's

def down(x):
    return '%.1f' % (floor(10 * x + 1e-9) / 10)

def under_c(name):
    return dict(SETS[name], d=DIGEST_BYTES_C[name])

def block_proofs(name, coding_time):
    S = SETS[name]
    return [seal('U', leaf(S['t'], S['s'])['lanes'], slots, S['lam'], S['nb'], 16, coding_time)[0] for slots in (1024, 128)]

def on_chain(S, proof, payments):
    return round(form(S) + 6 * S['d'] + proof / payments)

def row(label, f):
    print('%-44s' % label + ''.join('%-18s' % f(n) for n in NAMES).rstrip())

print('The claim at the birthday level, as bits, log of work, probability:',
      ', '.join('(%d, %.2f, %.2f)' % (n, w, claim(w, n)) for n, w in ((509, 254.5), (510, 255), (511, 255.25))))
print('Model over measured bytes of the block proof, at 1,024 and 128 slots:',
      ', '.join('%.3f' % (pick('U', L0, n, 116, 32, 16, 1)[0] / MEAS[n, 'U']) for n in (1024, 128)))

print()
wallet = {n: leaf(SETS[n]['t'], SETS[n]['s']) for n in NAMES}
block = {n: block_proofs(n, CODING_TIME[n]) for n in NAMES}
row('Set', lambda n: n)
row('Columns opened', lambda n: SETS[n]['t'])
row('Columns committed', lambda n: wallet[n]['l'])
row('Columns in a stratum', lambda n: wallet[n]['w'])
row("Degree of the first challenge's field", lambda n: SETS[n]['s'])
row('Grinding bits by round', lambda n: ' '.join(map(str, SETS[n]['b'])))
row('-log of the errors of rounds 1 and 6', lambda n: '%.1f, %.1f' % (wallet[n]['e'][0], wallet[n]['e'][5]))
row('-log of the error of block proofs', lambda n: SETS[n]['lam'])
row("Bytes in a stub's digest (under C)", lambda n: '%d (%d)' % (SETS[n]['d'], DIGEST_BYTES_C[n]))
row('Bits of cm', lambda n: SETS[n]['om'])
row('Bits under L', lambda n: down(bits(SETS[n], 'L')))
row('Bits under P; under C', lambda n: '%s; %s' % (down(bits(SETS[n], 'P')), down(bits(under_c(n), 'C'))))
row('log T at which the bound is 2^-20, under L', lambda n: down(bits(SETS[n], 'L', 2**-20)))
row('log of the bound at T = 2^73, under L', lambda n: '%.1f' % log2(sum(terms(73, SETS[n], 'L')[0].values())))
row('Proof body, bytes', lambda n: wallet[n]['body'])
row('Block proof for 910; for 75, kB', lambda n: '%d; %d' % tuple(round(x / 1e3) for x in block[n]))
row('On-chain bytes at 910 per block (under C)', lambda n: '%d (%d)' % tuple(on_chain(S, block[n][0], 910) for S in (SETS[n], under_c(n))))
row('The same at 75 per block, under L', lambda n: on_chain(SETS[n], block[n][1], 75))
slow = block_proofs('128', 1)
print("128-bit set at the 112-bit set's coding time: on-chain bytes at 910 and 75:", on_chain(SETS['128'], slow[0], 910), on_chain(SETS['128'], slow[1], 75))
print('128-bit set over 112-bit set: body %.3f, on-chain bytes at 910 %.3f'
      % (wallet['128']['body'] / wallet['112']['body'], on_chain(SETS['128'], block['128'][0], 910) / on_chain(SETS['112'], block['112'][0], 910)))

print('\nThe 128-bit set with one value left at 32 bytes: bits under L')
for label, change in (('nullifiers, plan identifiers, ids', dict(nm=254)), ('digests under G', dict(gw=32)),
                      ("nodes, states and records under G'", dict(nb=32)), ('the txid inside id', dict(id=256))):
    print('%-44s%s' % (label, down(bits(dict(SETS['128'], **change), 'L'))))
print('%-44s%s' % ('120-bit set, with the txid counted', down(bits(dict(SETS['120'], id=256), 'L'))))

print('\nThe 128-bit set with one parameter changed: bits under L')
for label, change in (('cm of 57, 62, 63 bytes', [dict(om=8 * b) for b in (57, 62, 63)]),
                      ('digests of 52, 59, 60 bytes', [dict(d=b) for b in (52, 59, 60)]),
                      ('128, 150, 154 columns', [dict(t=t) for t in (128, 150, 154)]),
                      ('block error 2^-116, 2^-128, 2^-131', [dict(lam=x) for x in (116, 128, 131)])):
    print('%-44s%s' % (label, ', '.join(down(bits(dict(SETS['128'], **c), 'L')) for c in change)))
