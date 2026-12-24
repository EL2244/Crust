# What the price scripts share: the byte model, the prototypes' figures from times.out, and the measured times of merge
# proofs and block proofs.
import os, re, sys

OWN = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, OWN + '/../../shared/logged-design')
from block_bytes import *

# by (lines, encrypted witness) and by lines: rows, calls of Check, bytes, seconds, seconds without grinding
LIFT, HEAD = {}, {}
for three in zip(*[iter(open(OWN + '/times.out').read().split('\n')[1:-1])] * 3):
    text = ' '.join(three)
    num = lambda pattern: int(re.search(pattern, text).group(1))
    v = dict(
        rows=num(r'rows (\d+)'),
        calls=num(r'= (\d+) hash'),
        bytes=num(r'body (\d+)'),
        s=num(r'mean (\d+)') / 1e3,
        bare=num(r'grinding median (\d+)') / 1e3,
    )
    if 'lift proof' in text:
        LIFT[num(r'lines (\d+)'), num(r'witness (\d)')] = v
    else:
        HEAD[num(r'lines (\d+)')] = v
# median seconds for a merge proof with four slots and with one
MERGE4, MERGE1 = (
    float(
        re.search(
            k + r'-slot merge proof.* proving s \S+ / (\S+)',
            open(OWN + '/../../systems/logged-design/chain/times.out').read(),
        ).group(1)
    )
    for k in ('four', 'one')
)
# seconds for a second-stage block proof over a number of hash calls: measured by shape, and interpolated between the
# shapes measured
BLOCK = sorted(
    (ent(int(c))[0], float(t))
    for c, t in re.findall(r'sites (\d+) seconds (\S+)', open(OWN + '/block_times.out').read())
)
block_s = lambda calls: float(np.interp(ent(calls)[0], *zip(*BLOCK)))
TOP1, TOP4, HEAD_ITEM = 953, 1901, 11  # hash calls of a top item over one slot and four, and of a head item
# Block proofs grow in steps, so a change is averaged over the block sizes n - w .. n + w
mean = lambda f, n, w: float(np.mean([f(m) / m for m in range(max(1, n - w), n + w + 1)]))
