# python3 run.py > run.out : the tests on the host, the prover on the emulated device, and the recovery of sk from two answers on one tape
import os, sys, random, subprocess as sp
import numpy as np
from blake3 import blake3
from Crypto.Hash import TurboSHAKE256
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, '../../../shared/cortex-emulator')
import emulator as em
os.makedirs('build', exist_ok=True); em.sh('gcc -O2 -fno-strict-aliasing -w test.c -o build/test'); print(sp.check_output('build/test', text=True), end='')
BODY, OPEN, AT = 121384, 668, 25192
def host(req, f=0): open('build/req', 'wb').write(req); return sp.check_output(['build/test', 'build/req', str(f)])
G = lambda role, *a, n: blake3(b''.join(len(x).to_bytes(4, 'little') + x for x in a), key=('pq ledger G ' + role).ljust(32).encode()).digest(n)
h = lambda tag, d: TurboSHAKE256.new(data=d + (tag << 51).to_bytes(7, 'little'), domain=0x1f).read(64)
random.seed(1); reqs = [random.randbytes(200) for _ in range(4)]; secret = lambda r: G('sk', r[:32], r[32:63], r[64:72], n=128)
print('rk as libraries compute it:', sum(host(r)[32:96] == h(31, r[168:] + bytes(32) + h(30, secret(r))) for r in reqs), 'of 4')
elf = em.build('build/prover.elf', ['prover.c'], '-O2 -I' + em.HERE); R = [em.run(elf, r) for r in reqs]; c = [x['marks'][-1][1] / 1e6 for x in R]
print('device: equal to the host', sum(x['out'][:BODY + 112] == host(r) for x, r in zip(R, reqs)), 'of 4; million cycles, least %.0f, mean %.0f, most %.0f;' % (min(c), sum(c) / 4, max(c)), 'flash', R[0]['flash'], 'RAM', R[0]['ram'], '+ stack', R[0]['stack'])
print(' million cycles by function', R[0]['top'][:9])
# Two answers on one tape. A row is sum_o b_o L_o + s r with 256 bits b and deg r < 144, so 160 columns give 16 equations over GF(2^16) on b.
E = np.zeros(131070, np.int64); Lg = np.zeros(65536, np.int64); x = 1
for i in range(65535): E[i] = E[i + 65535] = x; Lg[x] = i; x = x << 1 ^ (x >> 15) * 0x1002d
mul = lambda a, b: np.where((a == 0) | (b == 0), 0, E[Lg[a] + Lg[b]])
CB = [0x1, 0xacca, 0x3c0e, 0x163e, 0xc582, 0xed2e, 0x914c, 0x4012, 0x6c98, 0x10d8, 0x6a72, 0xb900]
pt = np.array([np.bitwise_xor.reduce([b for i, b in enumerate(CB) if n >> i & 1] + [0]) for n in range(2560)])
r = reqs[0]; a, b = host(r), host(r, 1); d1, d2 = a[BODY:BODY + 56], a[BODY + 56:]; ty = G('type', r[32:63], b'approval, two rounds: 150 5 256 400 1168 2304 144 56 6 8', n=32)
lk = G('round', ty, (1).to_bytes(4, 'little'), r[136:168], d1, bytes(32), n=32); pos = G('round', ty, (2).to_bytes(4, 'little'), r[136:168], d1, d2, lk, n=136)[64:]
j = [pos[s // 2] >> 4 * (s % 2) & 15 for s in range(144)]; col = lambda p, s: np.frombuffer(p[AT + OPEN * s + 32:AT + OPEN * s + 332], '<u2').astype(np.int64)
more = random.sample(range(144), 20)
def recover(extra):
    z = np.array([pt[256 + 16 * s + j[s]] for s in range(144)] + [pt[256 + 16 * s + (j[s] ^ 1)] for s in more[:extra]]); F = np.array([col(a, s) for s in range(144)] + [col(b, s) for s in more[:extra]])
    d = z[:, None] ^ z[None, :]; np.fill_diagonal(d, 1); w = -Lg[d].sum(1); H = E[(w[None, :] + np.arange(extra)[:, None] * Lg[z][None, :]) % 65535]   # parity checks of the code of degree below 144
    ls = Lg[z[:, None] ^ pt[None, :256]]; A = np.bitwise_xor.reduce(mul(H[:, :, None], E[-ls % 65535][None]), 1); y = np.bitwise_xor.reduce(mul(H[:, :, None], mul(F, E[-ls.sum(1) % 65535][:, None])[None]), 1)
    M = np.concatenate([np.concatenate([A >> t & 1, y >> t & 1], 1) for t in range(16)]).astype(np.uint8); k = 0; piv = []
    for c in range(256):
        p = np.nonzero(M[k:, c])[0]
        if len(p): M[[k, k + p[0]]] = M[[k + p[0], k]]; m = M[:, c] == 1; m[k] = False; M[m] ^= M[k]; piv.append(c); k += 1
    return k, M[:256, 256:]
for extra in (8, 16, 20): print('columns beyond 144:', extra, 'rank on the 256 bits of a row', recover(extra)[0])
# The first 25 rows hold s_0 = L(input) of call 1 at points 0 to 63. We compare them with L of the true input.
s0 = [int.from_bytes(np.packbits(recover(20)[1][:64, l], bitorder='little').tobytes(), 'little') for l in range(25)]
A = [int.from_bytes(secret(r)[8 * i:8 * i + 8], 'little') for i in range(16)] + [30 << 51 | 0x9f << 56] + [0] * 8; rol = lambda v, n: (v << n | v >> 64 - n) & 2 ** 64 - 1
RHO = [0, 1, 62, 28, 27, 36, 44, 6, 55, 20, 3, 10, 43, 25, 39, 41, 45, 15, 21, 8, 18, 2, 61, 56, 14]; C = [A[x] ^ A[x + 5] ^ A[x + 10] ^ A[x + 15] ^ A[x + 20] for x in range(5)]
print('first state of call 1 recovered:', all(s0[i // 5 + 5 * ((2 * (i % 5) + 3 * (i // 5)) % 5)] == rol(A[i] ^ C[(i + 4) % 5] ^ rol(C[(i + 1) % 5], 1), RHO[i]) for i in range(25)))
