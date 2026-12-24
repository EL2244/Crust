#!/usr/bin/env python3
# collect.py > means.out : writes ../flat-oracles/block_proof_sizes.json from sizes.out, times.out and their counterparts for the chained oracles
# A proof's length moves with its query points. The mean is the measured bytes of steps 1 to 6 plus the computed mean of the opening. It prints both.
import json, os, re
import entries
here = os.path.dirname(os.path.abspath(__file__))
MEAN = {}
for s in open(here + '/entries.txt'):
    x = s.split()
    if x[0][0] != '#': MEAN[x[0]] = entries.check(x[1], int(x[2]), [tuple(map(int, y.split(','))) for y in x[7:]])[2]
for a, b, c, d in re.findall(r'\{(\d+), (\d+), ([\d.]+), (\d+), \{ONE_ROW', open(here + '/row_entries.h').read()):
    for name in ('R-%s-%s' % (a, b), 'R-%s-%s-%s' % (a, b, c)): MEAN.setdefault(name, int(d))
NAME = {'base': 'base', 'middle': 'middle', 'w': 'W', 'pins': 'pins', 'a': 'A', 'a-s0': 'A-S0'}
def variant(s, e):
    if e.startswith('R-'): return 'one-row' if s == 'w' else ''
    for head, v in (('cube', 'cube-root'), ('mult', 'multipliers'), ('w-half', 'half-distance'), ('w-80', 'groups'), ('w-912', 'groups')):
        if e.startswith(head): return v + ''.join('-' + x + '-code' for x in ('short', 'long') if e.endswith(x))
    return ''.join(x + '-code' for x in ('short', 'long') if e.endswith(x))
out = {'about': 'Block proofs of the flat design, written by keccak-block-proof/collect.py. A key is set/oracles/K/payments, or set/oracles/K/payments/variant. '
       'Oracles: keyed (keyed BLAKE3 and BLAKE2b) or chain (the BLAKE2b chain). slots: the entry that holds the list; bytes: the mean length of the proof; run: its length in our run; '
       'prover_ms and validator_ms: time per payment on one core.'}
for oracles, tail in (('keyed', ''), ('chain', '-chain')):
    for a, b in zip(open(here + '/sizes%s.out' % tail), [l for l in open(here + '/times%s.out' % tail) if l[0] != '#'], strict=True):
        assert a.split(':')[0] == b.split(':')[0], (a, b)
        s, K, n, e, size, front = re.match(r'(\S+), K = (\d+), (\d+) payments, entry (\S+): (\d+) bytes, (\d+) .* accepted', a).groups()
        mean = round(MEAN[e] + int(front)); print('%s, %s, K = %s, %s payments, entry %s: mean %d, run %s' % (s, oracles, K, n, e, mean, size))
        p, v = re.search(r'([\d.]+) ms a payment;.*together ([\d.]+)', b).groups()
        if n == '1': continue
        slots = int(e.split('-')[2]) if e[0] == 'R' else int([x for x in e.split('-') if x.isdigit()][-1])
        out['/'.join([NAME.get(s, s), oracles, K, n] + [variant(s, e)] * bool(variant(s, e)))] = dict(slots=slots, bytes=mean, run=int(size), prover_ms=float(p), validator_ms=float(v), how='measured')
open(here + '/../flat-oracles/block_proof_sizes.json', 'w').write('{\n' + ',\n'.join(' %s: %s' % (json.dumps(k), json.dumps(v)) for k, v in out.items()) + '\n}\n')
