# Sizes of the multi-round fold: log budget, error bits, log witness bits, bytes, shape.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/polynomial-test'))
from fold_model import best

for B, lam, dig, nus in (
    (26, 128, 256, (20, 22, 24, 25, 26)),
    (32, 128, 256, (17, 20, 22, 23, 24, 25, 26, 27)),
    (38, 128, 256, (20, 22, 23, 24, 25, 26)),
    (32, 256, 384, (20, 22, 24, 25, 26, 27, 28)),
):
    for nu in nus:
        r = best(nu, B, lam, dig)
        print(B, lam, nu, round(r[0] / 8), r[1:], flush=True)
