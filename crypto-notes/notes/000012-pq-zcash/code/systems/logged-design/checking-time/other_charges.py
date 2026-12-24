# other_charges.py: the time of one SLH-DSA verification, which the rules charge at 1,600 microseconds. The close of an epoch is timed by ../chain/era_close.py.
import os, sys, statistics, time
sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)) + '/../chain')
from wallet import *
seed = G('seed', n=48)
key = slk(seed)[1] + Z32
times = []
for i in range(200):
    m = G('m', i)
    s = slsign(seed, m + tq(1, b'\1' + key))
    t = time.perf_counter()
    assert sver(key, m, s)
    times.append(time.perf_counter() - t)
print('SLH-DSA-SHA2-128f, one verification: median %.0f us' % (1e6 * statistics.median(times)))
