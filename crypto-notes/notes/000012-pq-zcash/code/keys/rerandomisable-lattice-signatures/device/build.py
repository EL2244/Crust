# Builds the signer. image(out, runs) links it with a frame and returns the path of the image.
import os, sys, re, struct, hashlib
HERE = os.path.dirname(os.path.abspath(__file__)); SH = HERE + '/../../../shared'; sys.path[:0] = [SH + '/device-kit', SH + '/shifted-key-device']
from kit import *
import host, numpy as np
T = open(HERE + '/../table_full.h').read(); Q, P2 = host.Q, 8383489
num = lambda n: int(re.search(r'#define %s (\d+)' % n, T)[1])
tab = lambda n: [int(x) for x in re.findall(r'-?\d+', re.search(r'\b%s(?:\[\d+\])+=(\{.*?\}\}?)[,;]' % n, T.replace('},{', ','))[1])]
RHO = host.shake(b'shifted-keys/matrix 6x11', 32)
def entry(i, j): v = host.unpack(hashlib.shake_128(RHO + bytes([j, i])).digest(840), 24) & 0x7fffff; return v[v < Q][:256]
A = np.array([[entry(i, j) for j in range(11)] for i in range(6)])
tables = b''.join(struct.pack('<q', x) for x in [num(n) for n in 'Q KK LL NR DEL DHH WW GAM WT WZ KB KC T1C R1L R1H R2L R2H LC DK DH KE SH B2S C2C CEC'.split()] + [512, 1464])
tables += b''.join(struct.pack('<I', x % 2**32) for n in 'EC MX M0 KM FZ F0 FH CS'.split() for x in tab(n))
PID = host.F('pid', b'\4' + RHO + host.F('tables', tables, 32) + host.NET + host.CHAIN, 32)
words = lambda b: ','.join(map(hex, struct.unpack('<%dI' % (len(b) // 4), b))); ints = lambda v: ','.join(map(str, v))
def sources(dir, kat=0):
  os.makedirs(dir, exist_ok=True); c = pow(Q, -1, P2) * 2**32 % P2
  open(dir + '/constants.h', 'w').write('static const i32 MATRIX[] = {%s};\nstatic const u32 PID[8] = {%s}, LEDGER[10] = {%s}, Y0_ENDS[20] = {%s};\n' % (
    ints(host.cen(A).transpose(0, 2, 1).reshape(-1)), words(PID), words(host.NET + host.CHAIN), ','.join('%du' % x for x in np.cumsum(tab('M0'))[22:42])) +
    'static const short COS[512] = {%s};\nstatic const u16 HINT[16][9] = {%s}, HIGH[33] = {%s}, SMALL[17] = {%s};\n' % tuple(ints(tab(n)) for n in ('CS', 'FH', 'FZ', 'F0')) +
    '#define CRT %d\n#define P2_INV %du\n#define KAT %du\n' % (c - P2 * (c > P2 // 2), -pow(P2, -1, 2**32) % 2**32, kat))
  return [HERE + '/signer.c', HERE + '/kernels.s', HERE + '/second.s', KIT + '/shake.c', KIT + '/ntt_asm.s']
FRAME = SH + '/shifted-key-device/frame.c'
def image(out, runs=2, flags='', frame=[FRAME]):
  d = out + '.d'; f = '-I%s -I%s -I%s/shifted-key-device -DRUNS=%d %s' % (d, HERE, SH, runs, flags)
  link(out, sources(d) + [FRAME], f + ' -DREPORT'); kat = em.run(out, request(2, bytes(32)))['cnt'][0]
  return link(out, sources(d, kat) + list(frame), f)
