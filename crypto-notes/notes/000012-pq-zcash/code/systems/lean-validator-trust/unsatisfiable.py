"""unsatisfiable.py PROGRAM.. : adds to each program file a fixed row with no lanes and the constant 1, which no table meets."""
import sys, struct
for p in sys.argv[1:]:
    b = open(p, 'rb').read(); o = 24
    for size in (24, 56, 4, 4, 8, 8, 16, 16): o += 8 + size * struct.unpack_from('<Q', b, o)[0]
    n = struct.unpack_from('<Q', b, o)[0]; open(p, 'wb').write(b[:o] + struct.pack('<Q', n + 1) + b[o + 8:] + b'\xff' * 24 + bytes(8) + b'\1' + bytes(15))
