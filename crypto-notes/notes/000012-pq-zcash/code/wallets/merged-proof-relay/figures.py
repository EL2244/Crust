# The page's small calculations. The loads on miners are read from quiet.out.
import re
from math import comb, log2

vouch = open('quiet.out').read().split('== vouch\n')[1].split('==')[0]


def miner_bytes(case):
    return int(re.search(re.escape(case) + r'  +F.*\n.*\n +miner bytes (\d+)/', vouch).group(1))


for rate in ('3/s', '7/s'):
    a, b = miner_bytes(rate), miner_bytes(rate + ', NoMerger')
    print(f'miner bytes at {rate}: {a} with mergers, {b} without, ratio {b / a:.1f}')
units = 1 * 0.95 + 2 * 0.035 + 4 * 0.012 + 16 * 0.002 + 64 * 0.001
bodies = 225 * units * 2272 / 128e3
a, b = miner_bytes('3/s'), miner_bytes('3/s, NoMerger')
print(f'bodies of 225 payments: {bodies:.1f} points, ratio with them {(b + bodies) / (a + bodies):.1f}')

# Hiding for g steps of at most 8 attempts, each with n0 salted digests of 256 bits.
n0 = 1032192
hiding = lambda g: (log2(2 * 8 * g * (n0 + 1)) - 256) / 2
g = 2000000 // 107480
print(f'B1: lg epsilon {hiding(1):.1f} for one stamp, {hiding(g):.1f} for the {g} final proofs in 2 MB')
print(f'B4: share of the busiest of four miners at s = 0.42, t = 1: {0.42 / 4:.3f} n')

print(f'gather of 910 wallet proofs: {7.5 + 0.082 * 910:.0f} core-seconds')
print(f'Lemma T: {2 * 2.3 + 0.37:.1f} core-seconds, {2 * 2.8 + 0.4:.1f} at the measured times')

for name, bits in (('id', 128), ('tag', 64)):
    print(f'{name}: lg calls for a collision {bits / 2:.0f} classical, {bits / 3:.0f} quantum')
pool, shelf = 2 * 2000, 2 * 1000  # two keys per unit
hit = 64 - log2(pool)
print(f'tag among {pool}: lg calls {hit:.0f} classical, {hit / 2:.0f} quantum')
print(f'two of {pool + shelf} keys share a tag: lg probability {log2(comb(pool + shelf, 2)) - 64:.1f}')
