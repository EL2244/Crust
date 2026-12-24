"""What the reads of past epochs cost a host, on full blocks.  Usage: python3 past_reads.py > past_reads.out"""

import os, re

HERE = os.path.dirname(os.path.abspath(__file__))
line = open(HERE + '/../checking-time/other_charges.out').read()
per_name = float(re.search(r'close M (\d+) ns', line).group(1)) * 1e-9  # closing an epoch, second stage

NAME, NODE, SUBROOT, EPOCH, BLOCK = 32, 64, 19, 2**15, 75  # bytes, bytes, height, blocks, seconds
names = 2 * 910 * EPOCH
epochs = 365.25 * 86400 / BLOCK / EPOCH
nodes = 2 * names / 3  # a leaf for three names, and as many nodes above the leaves
print('an epoch: %.1f million nullifiers, %.1f million leaves and nodes' % (names / 1e6, nodes / 1e6))
print('GB a year: nullifiers %.1f, leaves and nodes %.1f' % (names * NAME * epochs / 1e9, nodes * NODE * epochs / 1e9))
print('one read: %d bytes' % (4 * NAME + SUBROOT * NODE))

reads = 2 * 256  # two inputs, at capacity 256
rebuild = 3 * 2**SUBROOT * per_name
print('no node kept: %.2f s a read, %.0f s for %d reads' % (rebuild, reads * rebuild, reads))
height = 8
per_call = per_name * names / nodes
print(
    'nodes kept from height %d: %.2f GB a year, %.2f s for %d reads'
    % (height, nodes * NODE * epochs / 2**height / 1e9, reads * 2 ** (height + 1) * per_call, reads)
)
