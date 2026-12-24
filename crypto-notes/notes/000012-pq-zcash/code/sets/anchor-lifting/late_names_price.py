# Change in on-chain bytes per payment, at 910, 75 and 16 payments per block, when second nullifiers are shown only at
# the seam (Section 8).
from inputs import *

# share of payments mined at the seam: anchors 11 blocks old, and a lag of 512. PI is the share with p = 1
q = 523 / 32768
late = (
    lambda m: (1 - q) * merged(m, S['N'], 'all', 'min', 0)
    + q * merged(m, S['N'], 'all', 'min', 1)
    - merged(m, S['N'], 'all')
    - 64 * (PI - q) * m
)
print(
    'share with p = 1: %.3f; late nullifiers:' % PI,
    [round(mean(late, n, w), 1) for n, w in ((910, 90), (75, 12), (16, 3))],
)
