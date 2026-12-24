# Tests shake.c and ntt_asm.s on the emulator against hashlib, pycryptodome and the definitions of FIPS 204, and prints their cycles.
import sys, os, struct, hashlib, random
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0, '../cortex-emulator')
from emulator import build, run
from Crypto.Hash import cSHAKE256, KMAC256
Q = 8380417; brv = lambda i: int(format(i, '08b')[::-1], 2)
def ntt(a): return [sum(c * pow(1753, (2 * brv(i) + 1) * j, Q) for j, c in enumerate(a)) % Q for i in range(256)]
def kmac(k, m, n, s):  # SP 800-185, without pycryptodome's floor on key length
  e = lambda x: bytes([1, x]) if x < 256 else bytes([2, x >> 8, x & 255])
  h = cSHAKE256._new((b'\1\x88' + e(8 * len(k)) + k).ljust(136, b'\0') + m + e(8 * n)[1:] + e(8 * n)[:1], s, b'KMAC'); return h.read(n)
assert kmac(bytes(32), b'abc', 64, b'x') == KMAC256.new(key=bytes(32), data=b'abc', mac_len=64, custom=b'x').digest()
e = build('build/shake_ntt.elf', ['test_shake_ntt.c', 'shake.c', 'ntt_asm.s'], '-O2'); r = random.Random(1)
for t in range(4):
  a = [r.randrange(1 - Q, Q) for _ in range(256)] if t < 2 else [(Q - 1) * (5 - 2 * t)] * 256
  i = struct.pack('<256i', *a); u = run(e, i); o = u['out']; f = struct.unpack('<256i', o[:1024]); g = struct.unpack('<256i', o[1024:2048])
  w = hashlib.shake_128(i[:32] + b'\2\1').digest(168)
  for n in range(0, 300, 23):
    w += hashlib.shake_256(i[n % 5:n % 5 + n]).digest(37 + n % 8) + cSHAKE256.new(i[1:1 + n], b'pq ml s').read(32) + kmac(i[:32], i[3:3 + n], 64, b'pq eo') + kmac(i[:16], i[:n], 20, b'')
  print(['random', 'random', 'all q - 1', 'all 1 - q'][t] + ' input: ntt', [x % Q for x in f] == ntt(a) and max(map(abs, f)) < 9 * Q, 'intt', ntt(g) == [x * 2**32 % Q for x in a] and max(map(abs, g)) < Q, 'hashes', o[2048:2048 + len(w)] == w)
m = dict(u['marks']); print('cycles: ntt', m[2] - m[1], 'intt', m[4] - m[3], 'one block of SHAKE128', m[6] - m[5])
