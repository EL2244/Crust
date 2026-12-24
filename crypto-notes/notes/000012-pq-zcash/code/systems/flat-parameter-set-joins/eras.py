# Epochs ("eras" in the output) of 2^16 blocks: K = 64, 128, 256 in years 10, 20, 40, and one more level in the trees of
# A and U. Also steps of K by 32.
# pr: hash calls per epoch read; po: bytes of ports; nb: bytes per proof node; b: witness blocks of the signature; ct:
# its bytes.
# The ports count the signature's public key, which has 48 bytes for S0 and 32 for SLH-DSA-128f, hence the 16.
import sys

sys.path[:0] = ['../../shared/flat-counts', '../../shared/ledger-readings']
from joint_set import *


def strips(K, pr, sig, cell=0, n=2):
    per = 32 // pr
    r = n * K
    o = []
    while r > 0:
        m = min(per, ceil(r / 64))
        o.append(m * pr)
        r -= 64 * m
    return o + [32] * sig


opt.grid = strips
for nm, pr, po, nb in (('A', 24, 1168, 64), ('U', 17, 1168, 64), ('C', 14, 416, 62)):
    for g, b, ct in (('128f', 13, 17088), ('S0', 2, 18384)):
        o = [
            lv(K, pr, b, ct, 111.5, E1=119.5, po=po - 16 * (g == '128f' and po > 1000), nb=nb, nx=32)
            for K in (64, 128, 256)
        ]
        print(
            'eras 2^16',
            nm,
            g,
            [(round(x['body'] / 1e3, 1), x['mu'], x['calls'] + ceil(x['t'] / 8), x['places']) for x in o],
        )
for nm, pr, po, nb in (('A', 23, 1168, 64), ('U', 16, 1168, 64), ('C', 14, 416, 62)):
    print(
        'step',
        nm,
        [
            (K, round(lv(K, pr, 2, 18384, 111.5, E1=119.5, po=po, nb=nb, nx=32)['body'] / 1e3, 1))
            for K in (32, 64, 96, 128, 224, 256, 480, 512)
        ],
    )
print(
    'step A 128f',
    [(K, round(lv(K, 23, 13, 17088, 111.5, E1=119.5, po=1152, nx=32)['body'] / 1e3, 1)) for K in (224, 256, 480, 512)],
)
# a switch to 2^16 in year 10: 128 short epochs, then 64 or 192 long ones
opt.grid = lambda K, pr, sig, cell=0: strips(128, 23, 0) + strips(K, 24, sig)
print(
    'switch in year 10, A 128f, years 20 and 40',
    [round(lv(K, 24, 13, 17088, 111.5, E1=119.5, po=1152, nx=32)['body'] / 1e3, 1) for K in (64, 192)],
)
for E in (2**15, 2**16):  # lag and life 4,607 blocks of 75 s, 910 payments a block, room 2^14 names a block
    print(
        'era',
        E,
        'days mean, max',
        round((E / 2 + 4607) * 75 / 86400, 1),
        round((E + 4607) * 75 / 86400, 1),
        'window GB peak, mean',
        round((E + 4607) * 910 * 64 / 1e9, 2),
        round((E / 2 + 4607) * 910 * 64 / 1e9, 2),
        'flood GB',
        round(2**19 * (E + 4607) / 1e9, 1),
        'form B',
        round(168 + 64 * (1 + 4607 / E), 1),
        'tops a file',
        [ceil(E * 1820 / 3 / a ** (L + (E > 2**15 and a < 4))) for a, L in ((2, 19), (3, 12), (4, 10))],
    )
