"""junk.py IN OUT KIND MB : the genesis record of IN and one oversized junk block. KIND: zeros (all columns zero bytes), mints (a column that counts many mints), forms (many transactions that parse)."""
import sys, random
n = int(float(sys.argv[4]) * 10**6)
def leb(x): return bytes([x & 127 | 128]) + leb(x >> 7) if x > 127 else bytes([x])
c = [b''] * 12
if sys.argv[3] == 'zeros': c = [bytes(n // 12)] * 12
elif sys.argv[3] == 'mints': c[0] = b'\0' + leb(n // 83) + bytes(n // 83 * 83)
else: k = n // 831; c[:5] = b'\0\0', (bytes([0, 128]) + bytes(9)) * k, bytes(32 * k), bytes(124 * k), random.Random(1).randbytes(64 * k); c[8] = bytes(600 * k)
b = (1).to_bytes(4, 'little') + bytes(192) + b''.join(leb(len(x)) + x for x in c)
open(sys.argv[2], 'wb').write(open(sys.argv[1], 'rb').readline() + len(b).to_bytes(4, 'little') + b + b'\5bytes')
