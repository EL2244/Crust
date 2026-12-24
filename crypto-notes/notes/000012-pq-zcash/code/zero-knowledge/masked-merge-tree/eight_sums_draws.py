# Mean draws that Read makes for one slot, with one sum (k1 = 64) and with eight (k1 = 8), at k2 = 13 * 36, T = 2^111, collisions at 2^240
# and alpha_0 = 2^-6: for a slot over a content and for slots over nodes of three sizes.
import math
from cap_bits import readv, So
T, W, a0 = 2.0**111, 2.0**240, 2.0**-6
for pi in (8, 33, 566, 8192):
    Ps = a0 * So(pi) if pi > 8 else 0
    al = (1 + a0 * pi) / (1 + Ps) - 1
    n = [readv(al, k1, 13 * 36, 1 + Ps, T * (4 + Ps) * 44 / W, ret=True)[1][0] for k1 in (64, 8)]
    print('size', pi, 'log2 draws', [round(math.log2(x), 1) for x in n], 'ratio', round(n[0] / n[1], 1))
