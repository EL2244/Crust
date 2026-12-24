# The bound for merging with no cap on depth, at 62- and 64-byte digests: two slots, 20 grinding bits, a cap of 2^46
# slots.
import os, sys

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', 'uncapped-merge-ladder'))
from ladder_bits import bits, six

for digest in (62, 64):
    print(digest, 'bytes:', bits(six(20), digest, 46))
