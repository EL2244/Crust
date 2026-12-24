"""cut.py TRACE OUT [K]: the calls of a trace up to round 1, or each K-th call of hear."""
import sys, struct
d, k, o, n = open(sys.argv[1], 'rb').read(), 0, open(sys.argv[2], 'wb'), 0
while k < len(d):
    a = k; k += 5; n += 1
    for _ in range(6): k += 4 + struct.unpack_from('<I', d, k)[0]
    if (d[a] == 13 and n % int(sys.argv[3]) == 0) if len(sys.argv) > 3 else d[a] <= 5 - (d[a] == 5 and 'keygen' not in sys.argv[1] and 'reshare' not in sys.argv[1]): o.write(d[a:k])
