# Upload KB of payments with 4, 8, 16 inputs (estimates): whole signer blocks, 3.5 strips and 484 port bytes an input.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *

for nm, st, ct, po in (('S0', 114, 18384, 200), ('128f', 811, 17088, 184)):
    for K in (256, 512):
        r = []
        for n in (4, 8, 16):
            opt.grid = lambda K, pr, sig, cell=0: whole(K, pr, sig, n=n)
            r.append(
                round(
                    lv(K, 23, ceil((st + 3.5 * n) / 64), ct, 111.5, E1=119.5, po=po + 484 * n, nx=32)['body'] / 1e3, 1
                )
            )
        print('A', nm, 'K', K, r)
opt.K0 = opt.WM = 0
r = []
for n in (4, 8, 16):
    opt.grid = lambda K, pr, sig, cell=0: grid(K, pr, sig, 112 * n, n)
    r.append(round(lv(256, 16, 1787, 19246, 111.5, po=200 + 484 * n, nb=62, mus=(4, 8, 16))['body'] / 1e3, 1))
print('U keyed, 18-byte pooled signer', r)
opt.K0 = {4: 1624, 8: 1620}
opt.WM = 256  # keyed files from era f on: 23 places a read below f, 16 above
for K in (256, 512):
    r = []
    for f in (0, 128, 256):
        opt.grid = lambda K, pr, sig, cell=0: whole(f, 23, 0) + whole(K - f, 16, sig)
        r.append(round(lv(K, 0, 13, 17088, 111.5, E1=119.5, po=1152, nx=32)['body'] / 1e3, 1))
    print('keyed from era 0, 128, 256; K', K, r)
