# A longer lag can lower the anchor index in a header. Count the schedules in which it falls below the index of every
# state that a validator with undo depth dl still holds, so that the header needs a dropped link of zid's chain.
import random, bisect
from schedules import *

for dl in (0, 1, 3):
    rng = random.Random(5)
    w = n = 0
    for _ in range(20000):
        hs, R, H = mk(rng)
        br = lambda h: bisect.bisect_right(hs, h) - 1
        e = [idx(R[br(l)], l) for l in range(H)]
        n += 1
        # states held at length l-1: those of lengths l-1-dl .. l-1; a link is lost if e(l) is under all of them
        w += any(e[l] < min(e[max(0, l - 1 - dl) : l]) for l in range(1, H))
    print('undo depth', dl, 'schedules', n, 'a header needs a dropped link of zid in', w)
