# The figures for shared digests: size of the merge proof, the bound, columns opened by clones, size of an echo,
# on-chain bytes.
import os, sys
from math import ceil, log2

sys.dont_write_bytecode = True
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../shared/merge-bound'))
from merge_bound import PAY, best, node, six

print('Section 2: the merge of two merges, with six paths to check')
two = lambda blocks: node('two nodes', 2, blocks, 2, 40, 9, 32, 136, 15)
for cap in (0, 8, 16):
    blocks = next(j for j in range(1, 64) if two(j)['calls'] + 6 * cap <= two(j)['room'])
    n = two(blocks)
    body = n['body'] + 6 * cap * 64
    print(
        f"  depth {cap:2}: {blocks} blocks, {n['calls'] + 6 * cap} calls in room for {n['room']},"
        f" body {body} bytes (+{body - two(24)['body']})"
    )

print('Section 2: all types with paths of up to 16 steps; final proofs from the table in Part 9 of the instance page')
# calls, vectors, bytes; every line has error 2^-120
FINAL = [(896, 1, 23739), (1536, 2, 28013), (1792, 2, 29587)]
types = six()
types[1] = two(26)
for n, old in zip(types, six()):
    J = n['calls'] + 6 * 16
    line = lambda calls: min(size for room, m, size in FINAL if calls <= room and n['cb'] <= m)
    print(
        f"  {n['nm']}: Check takes {J} calls, room for a child's Check {n['room']}; final proof at most {line(J)} bytes (base {line(old['calls'])})"
    )
print(f"  four slots: 1736 calls and room 1776 leave paths of up to {(1776 - 1736) // 8} steps")
for label, nodes in (('base', six()), ('shared digests', types)):
    print(
        f"  bits in setting 4, {label}: {best(nodes, 62, use=62, seal=1)[0]:.2f};"
        f" at error 2^-20: {best(nodes, 62, use=62, seal=1, goal=2.**-20)[0]:.2f}"
    )

print('Section 2: wallets that use a clock; twelve paths in a slot of the merge of two payments')
SLOT = 1443  # calls to check a payment's three proofs (Part 8 of the instance page)
pay = lambda blocks: node('two payments', 2, blocks, 1, 40, 9, 32, 136, 15)
width = lambda bits: 3 if bits >= 16 else 2  # bytes of a nonce in a clear part, as for a merge's 14
nonces = sum(L['cnt'] * sum(map(width, L['b'])) for L in PAY)
print(f'  on chain: {3 * 16} bytes of salts and {nonces} of nonces, {3 * 16 + nonces} in all')
print(f"  23 blocks, room {pay(23)['room']}: paths of up to {(pay(23)['room'] - SLOT) // 12} step")
blocks = next(j for j in range(1, 64) if SLOT + 12 * 16 <= pay(j)['room'])
print(
    f"  cap 16: {SLOT + 12 * 16} calls, {blocks} blocks; that merge's Check takes {pay(blocks)['calls'] + 6 * 16} calls,"
    f" in room for {two(26)['room']}"
)
both = [pay(blocks)] + types[1:]
print(
    f"  bits: {best(both, 62, use=62, seal=1)[0]:.2f};"
    f" at error 2^-20: {best(both, 62, use=62, seal=1, goal=2.**-20)[0]:.2f}"
)
print(f'  Proposition 3 at Q = T = 2^114: m 2^{114 - 128} and 2^{log2(1.5) + 2 * 114 - 256:.1f}')

S = PAY[0]
# a last challenge is invalid if a point has degree below 16 (256 of the 4,096 in a stratum at most), or two are
# conjugate
beta = 1 - 256 / 4096 - 16 * 15 / 2 / 4096
print(
    f"Section 3: valid last challenges have density above {beta:.3f};"
    f" v eps_r / 0.9 = 2^{log2(S['v'] / 0.9) - S['e'][3]:.1f}"
)
print(
    f"Section 3: mean number of distinct columns opened by copies of a spend proof (v = {S['v']}; interpolation needs 512)"
)
for copies in (32, 33):
    print(f"  {copies} copies: {S['l'] * (1 - (1 - S['t'] / S['l'])**copies):.1f}")
# An echo as an LMS signature of RFC 8554, with n = 32: (p + 1) n + 4 bytes for LM-OTS, 8 + h n more for the tree.
print(
    '  LMS signatures:',
    ', '.join(
        f'{8 + 4 + 32 * (p + 1) + 32 * h} bytes for w = {w}, h = {h}'
        for w, p, h in ((8, 34, 20), (8, 34, 25), (4, 67, 20))
    ),
)

print('Section 4: bytes per payment; 910 payments in 75 ticks, depth 8')
TX, WALLET, MERGE, DIGEST = 525, 744, 421, 62
old, new = round(28013 / 910), round(29587 / 910)  # shares of the final proof
# one position throughout; 12 bits for each later round
address = lambda rounds: (3, ceil(3 + 1.5 * (rounds - 1)))
print(
    '  roots, with a byte for the depth: ' + ', '.join(f'{k * (DIGEST + 1) / 910:.1f} for {k}' for k in (75, 75 + 60))
)
merge = [MERGE - 6 * DIGEST + a for a in address(6)]
merged = [TX + WALLET + new + m + roots for m, roots in zip(merge, (5, 10))]
print(f'  base: {round(TX + WALLET + (909 * MERGE + 28013) / 910)}, of which {old} for the final proof')
print(f'  one merge: {merge}; a payment, with 5 and 10 for roots: {merged}')
low = [75 * (DIGEST + 1) / 75, (75 + 6 * 7) * (DIGEST + 1) / 75]  # seven levels
light = [round(TX + WALLET + (29587 + 74 * m) / 75 + roots) for m, roots in zip(merge, low)]
print(
    f'  75 payments: roots {low[0]:.0f} and {low[1]:.0f}; a payment {light},'
    f' base {round(TX + WALLET + (74 * MERGE + 29587) / 75)}'
)
rows = lambda blocks: 64 * (4 * blocks + 2 * 2)
print(
    f'  bit rows per slot of the merge of two merges: {rows(26)} against {rows(24)}, {rows(26) / rows(24) - 1:.0%} more'
)
