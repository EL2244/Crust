# generate.py N live seed out : a window, and synthetic digests and slips made with true TurboSHAKE256 calls; shares
# nothing with the circuit
import os, sys, random, struct

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/group-proof'))
from symmetric import turboshake256

N, live, seed = map(int, sys.argv[1:4])
R = random.Random(seed)
Z = bytes(64)
call = lambda a, b, tag, num, out=64: turboshake256(a + b + (num | tag << 51).to_bytes(7, 'little'), out)
H = lambda a, b, k, num=0: call(a, b, 31, k << 40 | num)  # k: 15 pp, 16 ac, 17 wn, 18 af
Q = lambda x: struct.pack('<Q', x)
lo = 16 * R.randrange(1 << 20)
hi = lo + 4000
levels = [[R.randbytes(64) if lo + j <= hi else H(Z, Z, 15) for j in range(4096)]]
for h in range(4):
    v = levels[h]
    levels.append([H(v[2 * j], v[2 * j + 1], 17, h + 1) for j in range(len(v) // 2)])


def line(sl, ot, l, nonce):
    rt = levels[0][l - lo]
    d1 = H(ot, H(sl + Z[:32], rt, 16, l), 18, nonce)[:62]
    return dict(sl=sl, ot=ot, l=l, nonce=nonce, rt=rt, d1=d1, up=[levels[h][(l - lo) >> h ^ 1] for h in range(4)])


lines = [line(R.randbytes(32), R.randbytes(64), R.randrange(lo, hi + 1), R.getrandbits(29)) for _ in range(live)]
# a spare line holds the digest of zeros at the anchor lo
lines += [line(Z[:32], Z, lo, 0) for _ in range(N - live)]
# tg and pad are one output of the tag st. After the first block of 136 bytes, each line uses 104 bytes of a block of
# its own
ke, nu = R.randbytes(32), R.randbytes(32)
stream = call(ke + nu, Z, 22, 1, 136 * (N + 1))
for i, t in enumerate(lines):
    k = 1 + (i // 256 * 64 + i % 64) * 4 + i // 64 % 4
    plain = t['ot'] + t['sl'] + struct.pack('<II', t['l'], t['nonce'])
    t['ce'] = bytes(a ^ b for a, b in zip(plain, stream[136 * k :]))
x = b''.join(t['d1'] + bytes(2) for t in lines) + b''.join(t['ce'] + bytes(8) for t in lines) + nu + stream[:64]
x += b''.join(levels[4]) + Q(lo) + Q(hi)
w = b''.join(t['sl'] + t['ot'] + t['rt'] + b''.join(t['up']) + Q(t['l']) + Q(t['nonce']) for t in lines) + ke
open(sys.argv[4], 'wb').write(x + w + Q(live))
print('live lines', live, 'of', N)
