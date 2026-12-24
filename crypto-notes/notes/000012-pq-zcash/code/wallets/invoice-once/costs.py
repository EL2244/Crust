# The counts of Section 5. A hash of k words takes ceil(k/2) calls, since the block with the tag is a constant.
calls = lambda *ks: sum((k + 1) // 2 for k in ks)
path = 25 + 32  # depths of the note tree, within a block and across blocks
nf = 3  # two nullifiers share their first call
group = calls(4) + calls(2, 3) + calls(5, 5, 3, 2) + calls(2) + calls(2) + calls(3)
#       anchor     last descriptor  own descriptor   rho        fee note   fee change
slot = {
    'spend': calls(1, 2, 2, 3, 4, 2) + nf + path,  # nk, pk, k, cm, mk, alpha
    'output': calls(2, 3, 2),  # pad, cm, alpha
    # nk, pk, j, k, cm, mk (v and win share a word), alpha
    'claim': calls(1, 2, 2, 3, 3, 4, 2) + nf + path,
    'refund': calls(1, 2, 2, 3, 3, 4, 2) + nf + path,  # nk, pk0, s, k, cm, mk, alpha
    # also the refund's pad, and the cited k and cm
    'output that lends': calls(2, 3, 2) + calls(2, 3, 3) + path,
}
for k, n in slot.items():
    print(f'calls in a slot, {k}: {n}')
print('calls outside the slots:', group)
print('calls per group, base:', group + 4 * max(slot['spend'], slot['output']))
print('calls per group, with the option:', group + 4 * max(slot.values()))

print(
    'request, bytes:',
    3 * 32 + 1568,
    '(address) +',
    32,
    '(id) +',
    8,
    '(value) +',
    64,
    '(text) =',
    3 * 32 + 1568 + 32 + 8 + 64,
)

block, pays, E = 75, 500, 4096  # seconds, payments per block, blocks per epoch
day = 86400 // block
print(f'payments per second: {pays / block:.2f}')
print(f'values in epoch trees, GB per year: {pays * 4 * 32 * day * 365.25 / 1e9:.1f}')
leaves, level = pays * 4 * E // 3, 0
while leaves >= 4 ** (level + 1):
    level += 1
print(f'one read: {level + 2} blocks of four words, the previous record and 7 bytes = {(level + 2) * 128 + 39} bytes')
read = (level + 2) * 128 + 39
print(f'paths for one request: {read * day * 365.25 / E / 1e3:.0f} kB per year')
print(f'open scan: {5 * 64} bytes per payment, {5 * 64 * pays * day / 1e6:.0f} MB per day')

anchor = lambda l: 8 * ((l - 10) // 8)  # inputs lie below it, and the expiry is 56 above it
wait = [next(l for l in range(h, h + 200) if h + 92 < anchor(l)) - h for h in range(1000, 1008)]
print(
    f'refund usable after {min(wait)} to {max(wait)} blocks, {min(wait) * block / 3600:.1f} to {max(wait) * block / 3600:.1f} hours'
)
print(f'later than a plain note by 92 blocks, {92 * block / 3600:.1f} hours')
dead = [anchor(l) + 56 + 101 - l for l in range(1000, 1008)]
print(
    f'plain approval dead after {min(dead)} to {max(dead)} blocks, {min(dead) * block / 3600:.1f} to {max(dead) * block / 3600:.1f} hours'
)
print(f'age cap for four inputs: {16384 / 4 * E * block / 86400 / 365.25:.1f} years')
print(f'age cap for one input: {16384 * E * block / 86400 / 365.25:.1f} years')
