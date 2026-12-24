"""torec.py RECORD OUT: the calls of record.py as a trace for run.c."""
import sys, pickle, struct
N = 'make keygen batch leave join first step begin phase close handed free'.split(); o = open(sys.argv[2], 'wb'); ids = {}
for part, who, e, _, *x in pickle.load(open(sys.argv[1], 'rb'))['calls']:
    o.write(bytes([N.index(e)]) + struct.pack('<I', ids.setdefault(({'online': 'batch'}.get(part, part), who), len(ids))) + b''.join(struct.pack('<I', len(y)) + bytes(y) for y in x))
