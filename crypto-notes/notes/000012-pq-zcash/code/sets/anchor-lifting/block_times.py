"""block_times.py : one-core seconds for the logged design's second-stage block proof alone, over a one-slot top and a list of heads.
Run `KS=256 bash build.sh` in ../../systems/logged-design/chain first. Each line: heads, hash calls, the shape's sites, mean seconds of twelve proofs."""
import os, statistics, sys
CHAIN = os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-design/chain'
os.chdir(CHAIN); sys.path.insert(0, CHAIN); os.environ.update(REAL='lans', BR='0:M:256', THR='1')
from blocks import *

notes = fund(64); payee = [d.addr(0, 5) for d in D_]
R = [rrel(H[i % 8].pay(W.F, [(payee[(i + 1) % 8], 1000 + i, b'x')], fr(i), ins=notes[i % 8][i // 8 * 2:i // 8 * 2 + 2])[0].wire()) for i in range(16)]
heads = list(join(R).ct(W.F).values()); [c.ok() for c in heads]
one = merge(W.F, merge(W.F, join(R)), ty=3); t = one.tops[0]; top = (2, derive(P, t, one.ct(W.F), set())[0], t.body)
print('processor', [l.split(':')[1].strip() for l in open('/proc/cpuinfo') if 'model name' in l][0])
for k in (1, 8, 16, 30, 50, 75, 110, 150, 200, 250, 300, 330, 360, 400, 450, 500, 600, 700, 800, 910, 1000, 1100, 1250):
    seconds = []
    for shift in range(13):  # the first proof of a shape also builds its tables. Heads repeat, as in seal_lengths.py
        items = [top] + [(1, heads[(i + shift) % 16]) for i in range(k)]
        a = time.process_time(); proof = P.close(items, b'\0'); seconds.append(time.process_time() - a)
        assert P.verify(items, b'\0', proof)
    print('heads %d calls %d sites %d seconds %.3f' % (k, 953 + 11 * k, P.sites(items), statistics.mean(seconds[1:])), flush=True)
