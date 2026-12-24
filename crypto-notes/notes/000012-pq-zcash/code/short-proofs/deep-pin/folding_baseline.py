# Sizes of the multi-round fold at the Johnson radius; an estimate.
# usage: folding_baseline.py [B lam dig nu...]
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/polynomial-test'))
from fold_model import best

J = [(*map(int, sys.argv[1:4]), int(nu)) for nu in sys.argv[4:]] or [
    (32, 128, 256, nu) for nu in (17, 20, 21, 22, 23, 24, 25, 26, 27)
] + [(32, 256, 384, nu) for nu in (20, 22, 24, 25, 26, 27, 28)] + [(38, 128, 256, 25)]
print('log budget, error bits, log witness bits, bytes, shape')
for B, lam, dig, nu in J:
    r = best(nu, B, lam, dig)
    print(B, lam, nu, round(r[0] / 8), r[1:], flush=True)
if len(sys.argv) < 5:
    r = best(25, 32, 128, 256, share=0.9)
    print('nine tenths of the grinding for the queries:', 32, 128, 25, round(r[0] / 8), r[1:])
