# generate.py N live seed out : synthetic slips with true TurboSHAKE256 calls; shares nothing with the circuit
import os, sys, random, struct

sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '../../../shared/group-proof'))
from symmetric import turboshake256

N, live, seed = map(int, sys.argv[1:4])
R = random.Random(seed)
rb = lambda n=64: R.randbytes(n)
Z = bytes(64)


# words in pairs, 8 zero bytes after each pair but the last, number and tag in the last 7 bytes
def H(ws, tag, num):
    m = bytes(8).join(ws[i] + ws[i + 1] for i in range(0, len(ws), 2)) + (num | tag << 51).to_bytes(7, 'little')
    return turboshake256(m, 64)


T = lambda ws, k, w=0: H(ws, 31, k << 40 | w)


def name(y, w=0):
    x = bytearray(H([y, Z], 12, w)[:32])
    x[0] = x[0] & 254 | (~x[0] >> 1 & 1)
    return bytes(x)


pad = T([Z, Z], 15)
lo = 16 * R.randrange(1 << 20)
hi = lo + 4000
lv = [[rb() if lo + j <= hi else pad for j in range(4096)]]
for h in range(4):
    lv.append([T(lv[h][2 * j : 2 * j + 2], 17, h + 1) for j in range(len(lv[h]) // 2)])


def anc(t, l, sl):
    t.update(l=l, sl=sl, rt=lv[0][l - lo], up=[lv[h][(l - lo) >> h ^ 1] for h in range(4)])
    t['ca'] = T([sl, t['rt']], 16, l)


dh = lambda t: T([t['key'] + t['nx'], t['y'][0], t['y'][1], t['yc'], t['B'], t['Bp'], t['ca'], t['cr']], 10)


def tree(o, no):
    v = [dh(t) for t in o]
    m = len(v)
    v += [Z] * (8 - m)
    for t in o:
        t['sib'] = []
        t['no'] = no
    for h in range(3):
        for j, t in enumerate(o):
            t['sib'].append(v[j >> h ^ 1])
        v = [
            T(v[2 * j : 2 * j + 2], 11, h + 1 << 32 | (no if h > 1 else 0)) if 2 * j < m else Z
            for j in range(len(v) // 2)
        ]
        m = (m + 1) // 2
    for t in o:
        t['d1'] = v[0][:62] + bytes(2)


G = []
while len(G) < live:
    n = R.choice((2, 2, 2, 2, 3, 4, 5, 8, 17))
    C = (n + 1) // 2
    if len(G) + C > live:
        n, C = 2, 1
    B = [rb() for _ in range(C)]
    nx = rb(32)
    l = R.randrange(lo, hi + 1)
    ring = [
        dict(key=rb(32), nx=nx, y=[rb(), rb()], yc=rb(), B=B[g], Bp=B[g - 1], cr=rb(), num=n | g << 12, first=g == 0)
        for g in range(C)
    ]
    for o in range(0, C, 8):
        sl = rb(32) + bytes(32)
        for t in ring[o : o + 8]:
            anc(t, l, sl)
        tree(ring[o : o + 8], R.getrandbits(29))
    G += ring
idle = dict(key=Z[:32], nx=Z[:32], y=[pad, pad], yc=Z, B=pad, Bp=pad, cr=Z, num=0, first=1)
anc(idle, lo, Z)
tree([idle], 0)
G = [idle] * (N - live) + G
c = Z
for t in G:
    c = T([c, t['y'][0], t['y'][1], t['B']], 13)
Q = lambda x: struct.pack('<Q', x)
w = b''.join(
    t['key']
    + t['y'][0]
    + t['y'][1]
    + t['yc']
    + t['B']
    + t['Bp']
    + t['cr']
    + b''.join(t['sib'])
    + Q(t['no'])
    + t['sl']
    + t['rt']
    + b''.join(t['up'])
    + Q(t['l'])
    for t in G
)
x = (
    b''.join(t['d1'] for t in G)
    + b''.join(Q(t['num'] | t['first'] << 33) + Q(0) for t in G)
    + b''.join(t['nx'] for t in G)
    + b''.join(name(t['y'][0]) + name(t['y'][1]) + name(t['B']) for t in G)
    + b''.join(lv[4])
    + Q(lo)
    + Q(0)
)
open(sys.argv[4], 'wb').write(x + w + c + pad)
print('live lines', live, 'of', N, 'in', sum(t['first'] for t in G[N - live :]), 'rings')
