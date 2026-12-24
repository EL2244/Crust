# Cycles of the device's operations on an emulated Cortex-M4, checked against Python, times the counts that warden.c
# reports for one signature.
import re, sys, hashlib, random, blake3

sys.path.insert(0, '../../shared/cortex-emulator')
import emulator as em


def clmul(a, b, k, low):
    r = 0
    for i in range(k):
        if b >> i & 1:
            r ^= a << i
    for i in range(2 * k - 2, k - 1, -1):
        if r >> i & 1:
            r ^= (1 << k | low) << (i - k)
    return r


random.seed(1)
inp = random.randbytes(8192)
w = lambda b, i, n: int.from_bytes(b[n * i : n * i + n], 'little')
r = em.run(
    em.build(
        'build/m4.elf',
        ['m4_kernels.c', 'm4_clmul.s', '../../shared/aes-signer/device/kernels32.s'],
        '-O2 -I. -Wa,-defsym,WHOLE=1',
    ),
    inp,
)
o = r['out']
a, b = w(inp, 0, 32), w(inp, 1, 32)
assert [w(o, i, 32) for i in range(4)] == [
    clmul(a, b, 256, 0x425),
    clmul(a, a, 256, 0x425),
    clmul(a, 2, 256, 0x425),
    a ^ b,
]
for i in range(4):
    y = 0
    for l in range(9):
        y ^= clmul(w(inp, i + l, 8), w(inp, 12 + l, 8), 64, 0x1B)
    assert w(o, 16 + i, 8) == y
assert o[160:192] == blake3.blake3(inp[:64]).digest() and o[192:256] == hashlib.blake2b(inp[:128]).digest()
assert all(w(o, 8 + i, 32) >> j & 1 == w(inp, j, 32) >> i & 1 for i in range(256) for j in range(256))
c = [y[1] - x[1] for x, y in zip(r['marks'], r['marks'][1:])]
unit = {
    'products': c[0],
    'squarings': c[1],
    'products by x': c[2],
    'additions': c[3],
    '64-bit products': c[4] / 36,
    'BLAKE3': c[5],
    'BLAKE2b': c[6],
    'transpositions': c[7],
}
print('cycles:', ', '.join('%s %.0f' % x for x in unit.items()))
print('a product in BLAKE3 compressions: %.2f' % (c[0] / c[5]))
for name, line in zip(
    ('with a cache', 'without'), re.findall(r'^8 messages.*\n.*\n  maker: (.*)', open('warden_times.out').read(), re.M)
):
    n = {k: int(v) for k, v in (x.rsplit(' ', 1) for x in line.split(', '))}
    t = {k: n[k] * unit[k] for k in n}
    s = sum(t.values())
    print(
        '%s: %.0f million cycles, %.1f s at 64 MHz;' % (name, s / 1e6, s / 64e6),
        ', '.join('%s %.0f%%' % (k, 100 * v / s) for k, v in t.items()),
    )
