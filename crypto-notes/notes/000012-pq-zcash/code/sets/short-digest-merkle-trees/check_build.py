# Recomputes a small tree with library hashes (blake3, pycryptodome) and compares its cap with that of build_tree.
# Then runs the three cheating provers, with all checks and without the one that refuses each.
import os, subprocess
from blake3 import blake3
from Crypto.Hash import TurboSHAKE256


def run(n0, h, w, levels):
    lv = [tuple(map(int, x.split('/'))) for x in levels.split()]
    key = [b''.join(((0x74726565 * (i + 1) + j) % 2**32).to_bytes(4, 'little') for i in range(8)) for j in range(h + 1)]
    size = (w + 7) // 8

    def point(x):
        turned = (x << 29 | x >> 35) % 2**64
        words = [x] + [turned ^ (0x9E3779B97F4A7C15 * i % 2**64) for i in range(1, size // 8 + 1)]
        return b''.join(v.to_bytes(8, 'little') for v in words)[:size]

    def node(j, left, right):
        bits, calls, zeros = lv[j]
        for nonce in range(2 ** (zeros + 7)):
            out = 0
            for i in range(1, calls + 1):
                block = (
                    left.to_bytes(30, 'little')
                    + right.to_bytes(30, 'little')
                    + i.to_bytes(2, 'little')
                    + nonce.to_bytes(2, 'little')
                )
                out ^= int.from_bytes(blake3(block, key=key[j]).digest(), 'little')
            if out >> bits & (2**zeros - 1) == 0:
                return out % 2**bits

    cur = [
        int.from_bytes(TurboSHAKE256.new(data=key[h] + point(x)).read(32), 'little') % 2 ** lv[h][0]
        for x in range(n0 << h)
    ]
    for j in range(h - 1, -1, -1):
        cur.sort()
        cur = [node(j, a, b) for a, b in zip(cur[::2], cur[1::2])]
    out = subprocess.run(
        ['./build_tree', str(n0), str(h), '4', str(w), '50', levels], capture_output=True, text=True, check=True
    ).stdout
    cap = [int(l.split()[-1], 16) for l in out.splitlines() if l.startswith('cap')]
    first = next(int(l.split()[-1], 16) for l in out.splitlines() if l.startswith('first'))
    print(
        n0,
        h,
        w,
        'cap agrees:',
        cap == sorted(cur),
        '256-bit leaf agrees:',
        first == int.from_bytes(blake3(point(0), key=key[h]).digest(), 'little'),
    )
    assert cap == sorted(cur) and first == int.from_bytes(blake3(point(0), key=key[h]).digest(), 'little')


levels = '227/40/0 224/33/2 211/17/3 212/16/1 213/9/0 216/5/0 219/3/0 222/2/0 225/2/0 228/1/0 231/1/0 232/1/0'
for n0, w in ((7, 2565), (5, 5184), (4, 22536), (6, 832)):
    run(n0, 11, w, levels)
for k, name in enumerate(('no search for nonces', 'a sibling out of range', 'a bit past the end'), 1):
    print(
        name + ':',
        *(
            subprocess.run(
                ['./build_tree', '7', '11', '4', '2565', '50', levels],
                capture_output=True,
                text=True,
                check=True,
                env=dict(os.environ, FORGE=str(k), SKIP=str(s)),
            ).stdout.splitlines()[-1]
            for s in (0, k)
        ),
        sep=' | ',
    )
