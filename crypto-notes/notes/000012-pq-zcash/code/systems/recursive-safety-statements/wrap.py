# Least number of actions in a transaction at which the 64-bit running sum wraps, for MAX = 2.1*10^15: the inequality
# (n_max+2)MAX < 2^64 is not implied by the other caps.
M = 21 * 10**14
W = 2**64
n = next(n for n in range(1, 70000) if (n + 2) * M >= W)
c = -(-n // 4)
print(
    'least n_max that wraps',
    n,
    '(specified 4095) groups',
    c,
    '(cap per stamp 4095) leaves',
    n + 1,
    '(cap 65536) body bytes',
    60 + 32 + 32 + 32 * c + 64 * n,
    '(cap',
    2**21,
    ')',
)
# one transaction with a transparent input and no spend: outputs + w + vb = 2^64
vb = M
w = M
rest = W - vb - w
outs = [M] * (n - 1) + [rest - (n - 1) * M]
assert all(0 <= v <= M for v in outs) and (0 - sum(outs) - w - vb) % W == 0
print(
    'with vb=0: least n',
    next(n for n in range(1, 70000) if (n + 1) * M >= W),
    '; made value',
    W,
    '= %.0f MAX' % (W / M),
)
