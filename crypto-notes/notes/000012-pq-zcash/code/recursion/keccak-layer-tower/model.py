#!/usr/bin/env python3
# model.py [files]: expected bytes of each tower in tower/params, by layer and kind, with the hash calls spent on nonces and slow nodes, and a time from unit costs (shape.UNIT).
import glob, os, sys
from shape import *
for f in sys.argv[1:] or sorted(glob.glob(os.path.dirname(os.path.abspath(__file__)) + '/tower/params/*.txt')):
    tw, ls = parse(open(f).read()); T = tower(tw, ls)
    print(os.path.basename(f)[:-4], 'bytes %.0f, model seconds %.0f, log2 of the prover searches %.1f, of the verifier searches %.1f' % (
        sum(x['bytes'] for x in T), sum(x['seconds'] for x in T), log2(sum(x['sha'] + x['keccak'] for x in T)), log2(sum(x['search'] for x in T))))
    for i, x in enumerate(T): print(' layer %d proves %d calls, sends %.0f:' % (i, x['calls'], x['bytes']), ', '.join('%s %.0f' % (k, v / 8) for k, v in x['sent'].items() if v), '; seconds %.1f' % x['seconds'])
