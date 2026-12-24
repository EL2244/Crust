# generate.py N live seed out : synthetic tickets with true TurboSHAKE256 calls; shares nothing with the rows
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
e = R.randrange(1023)
G = []
while len(G) < live:
    n = R.choice((2, 2, 2, 2, 3, 4, 5, 8, 17))
    C = (n + 1) // 2
    if len(G) + C > live:
        n, C = 2, 1
    out = [rb() for _ in range(C)]
    ring = []
    for g in range(C):
        Psi, oc = rb(), rb()
        t = dict(
            sa=rb(32) + bytes(32),
            y=[rb(), pad if n & 1 and g == C - 1 else rb()],
            Psi=Psi,
            oc=oc,
            k=T([Psi, oc], 12),
            i=out[g - 1],
            o=out[g],
            Y1=rb(),
            rt=rb(),
            cr=rb(),
            num=n | g << 12 | e << 23,
            first=g == 0,
        )
        ring.append(t)
    for o in range(0, C, 8):  # an octet shares one tree and nonce
        lv = [
            T([t['cr'], T([t['sa'], t['y'][0], t['y'][1], t['k'], t['i'], t['o'], t['Y1'], t['rt']], 9, t['num'])], 10)
            for t in ring[o : o + 8]
        ]
        m = len(lv)
        lv += [Z] * (8 - m)
        no = R.getrandbits(29)
        for t in ring[o : o + 8]:
            t['sib'] = []
            t['no'] = no
        for h in range(3):
            for j, t in enumerate(ring[o : o + 8]):
                t['sib'].append(lv[j >> h ^ 1])
            lv = [
                T(lv[2 * j : 2 * j + 2], 11, h + 1 << 32 | (no if h > 1 else 0)) if 2 * j < m else Z
                for j in range(len(lv) // 2)
            ]
            m = (m + 1) // 2
        for t in ring[o : o + 8]:
            t['d1'] = lv[0][:62] + bytes(2)
    G += ring
idle = dict(
    sa=Z, y=[pad, pad], Psi=pad, oc=Z, k=T([pad, Z], 12), i=Z, o=Z, Y1=Z, rt=Z, cr=Z, num=0, first=1, sib=[Z] * 3, no=0
)
x = T([Z, T([Z, pad, pad, idle['k'], Z, Z, Z, Z], 9)], 10)
for h in range(3):
    x = T([x, Z], 11, h + 1 << 32)
idle['d1'] = x[:62] + bytes(2)
G += [idle] * (N - live)
ys = [t['y'][j] for t in G for j in (0, 1)]
on = sorted(range(2 * N), key=lambda i: (ys[i] == pad, name(ys[i])[::-1]))
ok = sorted(range(N), key=lambda i: (G[i]['Psi'] == pad, name(G[i]['Psi'], 1)[::-1]))
pn = [0] * 2 * N
pk = [0] * N
for p, i in enumerate(on):
    pn[i] = p
for p, i in enumerate(ok):
    pk[i] = p
c = Z
for t in range(0, N, 2):
    c = T(
        [
            c,
            T(
                [
                    ys[on[2 * t]],
                    ys[on[2 * t + 1]],
                    G[ok[t]]['Psi'],
                    ys[on[2 * t + 2]],
                    ys[on[2 * t + 3]],
                    G[ok[t + 1]]['Psi'],
                ],
                13,
            ),
        ],
        14,
    )
w = (
    b''.join(
        t['sa']
        + t['y'][0]
        + t['y'][1]
        + t['k']
        + t['i']
        + t['o']
        + t['Y1']
        + t['rt']
        + t['cr']
        + b''.join(t['sib'])
        + struct.pack('<Q', t['no'])
        for t in G
    )
    + b''.join(G[i]['Psi'] for i in ok)
    + struct.pack('<%dI' % (3 * N), *pn, *pk)
)
x = (
    b''.join(t['d1'] for t in G)
    + b''.join(struct.pack('<QQ', t['num'] | t['first'] << 33, 0) for t in G)
    + b''.join(name(ys[i]) for i in on)
    + b''.join(name(G[i]['Psi'], 1) for i in ok)
    + b''.join(G[i]['oc'] for i in ok)
)
open(sys.argv[4], 'wb').write(x + w + c + pad)
print('groups', live, 'of', N, 'rings', sum(t['first'] for t in G[:live]), 'names', sum(y != pad for y in ys))
