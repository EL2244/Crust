"""diffmut.py OUT TRACE PER [SEED] [py | ref=DIR]: before each call of a trace, PER changed inputs go to clones of the process. Checks: one reply, reveals of the
form in Wire.shown, a call of phase that is no answered reply leaves the public part and the state in the secret part as they are; with py, the replies equal those of ref/moulin.py, also at the next true call.
A trace NAME@X.bin goes on from the stores that replay.py and selftest.py have kept. MOST bounds the number of changed calls."""
import sys, struct, os, random, hashlib, pickle
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H, H + '/../ref']; from world import *
B = CBack(sys.argv[1], inplace=True); per = int(sys.argv[3]); R = random.Random(sys.argv[4] if len(sys.argv) > 4 else 0); ref = [a[4:] for a in sys.argv if a.startswith('ref=')]; py = 'py' in sys.argv or ref
if ref: PB = CBack(ref[0], inplace=True)
elif py: import moulin; PB = moulin.Backend()
ON = os.environ.get('ONLINE')
def mutate(e, x, m):
    k = R.randrange(9); x = bytearray(x)
    if k == 0 and x: x[R.randrange(len(x))] ^= 1 << R.randrange(8)
    elif k == 1 and x: x[max(0, len(x) - 1 - R.randrange(min(len(x), 700)))] ^= 1 << R.randrange(8)
    elif k == 2 and x: x[R.randrange(min(len(x), 40))] ^= 1 << R.randrange(8)
    elif k == 3: x = x[:R.randrange(len(x) + 1)]
    elif k == 4: x += bytes(R.randrange(1, 70))
    elif k == 5: e = R.choice(NAMES[5:13])
    elif k == 6: e, x = 'close', b''
    elif k == 7: e = 'handed'; x = R.randbytes(64 * R.randrange(8))
    elif x: i = R.randrange(len(x)); x[i:i + 5] = b'\xff' * len(x[i:i + 5])
    return e, bytes(x), m
C0 = hashlib.new('KECCAK-KMAC-256'); C0.update((bytes([1, 136, 1, 0, 1, 136]) + b'pair ML-DSA-65 v1').ljust(136, b'\0'))
def private(x, pub):
    """a change in the private part, with the own hash of the list formed again"""
    u = lambda o, n: int.from_bytes(x[o:o + n], 'little'); lp = lambda n: 9 * (n // 2) + 5 * (n % 2); o = 8 + lp(u(0, 4)) + 3 * u(4, 4); c = u(o, 2); o += 2
    for _ in range(c): o += 9 + lp(u(o + 1, 4)) + 3 * u(o + 5, 4)
    o += {0: 1, 1: 65, 2: 5 + 3 * u(o + 1, 4), 3: 5 + lp(u(o + 1, 4))}[x[o]]
    n = int(pub[6567]) + (0 if pub[6561] == 4 and pub[6569] > 18 else int(pub[6568])); e = len(x) - 64 * n; k = 0 if pub[6569] == 2 else 64
    x = bytearray(x); x[R.choice([R.randrange(o, e), e - k - 1 - R.randrange(30), e - 1])] ^= 1 << R.randrange(8)
    h = C0.copy(); h.update(bytes([85, 0, 0, k]) + x[e - k:e] + x[o:e - k]); p = e + 64 * int(pub[6570]); x[p:p + 64] = h.digest(64); return bytes(x)
def shown(e, inp, out, sec, rev):
    body = out[6637:] if sec else out
    if e in ('first', 'close'): return rev in ([], [body])
    if not rev: return out == b''
    if e == 'phase' and inp[1:2] in (b'\0', b'\3'): return b''.join(rev) == out and (len(rev) == 1 or [len(r) for r in rev] == [16, 64])
    v = int.from_bytes(rev[0], 'little')
    return len(rev[0]) == 8 and (rev[1:] == [body] and v == 1 or len(rev) == 1 and (v == 0 and out == b'' or v >= 2 and out == bytes([v - 2]) or v == 1 and len(out) == (64 if e == 'step' else 0)))
def online(e, x):
    """changes of masks, items, phase number, step, choice of encrypted responses, challenge, bit, and slots set to zero"""
    x = bytearray(x); k = R.randrange(3)
    if e in ('begin', 'assist'): x[R.choice([0, 0, 16, 16, 15, 31, 32, len(x) - 2])] ^= 1 << R.randrange(8); e = R.choice([e, 'begin', 'assist'])
    elif k < 2 or len(x) < 99: x[R.randrange(3)] = R.choice([0, 1, 2, 3, 5, 6, 23, 24, 63, 64])
    else: o = len(x) - (64 if x[1] == 1 else 0) - (33, 64)[x[1] == 0] * R.randrange(3); x[o - 32:o] = bytes(32)
    return e, bytes(x)
def kept(a, b):
    """the public part up to the room for messages, and the secret part up to the scratch"""
    o, z = (int(a[0][t:t + 8].view(np.uint64)[0]) for t in (6832, 6848)); return (a[0][:104704 + o] == b[0][:104704 + o]).all() and (a[1][:75048 + z] == b[1][:75048 + z]).all()
d, k, procs, n, bad, st = open(sys.argv[2], 'rb').read(), 0, {}, 0, 0, {}
g = os.path.basename(sys.argv[2]).split('@')
if g[1:]:
    ps = pickle.load(open('%s/pre-%s.pickle' % (os.path.dirname(sys.argv[2]), g[0]), 'rb'))[0] if py and not ref else {}; ps = {p.number: p for p in ps.values()}
    for h, s in pickle.load(open('%s/pre-%s.stores' % (sys.argv[1], g[0]), 'rb')).items():
        procs[h] = [B.proc()] + ([PB.proc()] if ref else [ps[h]] if py else []); procs[h][0].store = s
        if ref: procs[h][1].store = [a.copy() for a in s]
last, j = {h: -1 for h in procs}, 0                                             # a process is dropped after the last record that names it
while j < len(d):
    last[struct.unpack_from('<I', d, j + 1)[0]] = j
    if d[j] == 255: last[struct.unpack_from('<I', d, j + 9)[0]] = j
    j += 5
    for _ in range(6): j += 4 + struct.unpack_from('<I', d, j)[0]
while k < len(d) and n < int(os.environ.get('MOST', 10**9)):
    for h in [h for h in procs if last[h] < k]: del procs[h]
    e, h = (NAMES + ['copy'])[min(d[k], 14)], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
    for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
    if e == 'copy': procs[h] = [p.copy() for p in procs[struct.unpack('<I', x[0])[0]]]; continue
    if e == 'hear': continue      # heard.py
    if e in NAMES[:5]:
        for _ in range(0 if e == 'make' else 4 * per):
            y = list(x[:4]); j = R.choice([0, 0, 3]); y[j] = mutate(e, y[j], b'')[1] if j or e != 'batch' or R.random() < 0.5 else y[0][:64] + bytes(v ^ (R.random() < 0.1) << R.randrange(3) for v in y[0][64:]); p = B.proc(); o = p.start(e, *y); n += 1
            if py and o != PB.proc().start(e, *y): print('differs at start', e, j, len(y[j]), len(o[0])); bad += 1
        procs[h] = [B.proc()] + ([PB.proc()] if py else []); [p.start(e, *x[:4]) for p in procs[h]]; continue
    for _ in range(per if not ON or e in ('begin', 'assist', 'phase', 'free') or procs[h][0].store[0][0] == 3 else 0):
        c = [p.copy() for p in procs[h]]; me, mi, mm = (e, private(x[0], c[0].store[0]), b'') if e == 'step' and c[0].store[0][0] in (2, 3) and R.random() < 0.3 else (*online(e, x[0]), x[1]) if e in ('begin', 'assist', 'phase', 'free') and len(x[0]) > 33 and R.random() < 0.5 else mutate(e, x[0], x[1]); old = [a.copy() for a in c[0].store]
        o = c[0].call(me, mi, mm); rev = B.L.reveals; n += 1; same = all((a == b).all() for a, b in zip(old, c[0].store)); key = (me, 'kept' if same else 'ended' if c[0].store[0][0] == 6 else 'moved', len(o[0]) > 1)
        st[key] = st.get(key, 0) + 1
        if not shown(me, mi, o[0], o[1], rev): print('reveals', me, len(o[0]), [r[:8].hex() for r in rev]); bad += 1
        if me == 'phase' and not (o[0] and mi[1] in (1, 2)) and not same and not kept(old, c[0].store): print('an idle call changes the store', mi[:3].hex()); bad += 1
        if py:
            if o != c[1].call(me, mi, mm): print('differs', e, me, 'process', h, len(mi), len(x[0]), len(o[0])); bad += 1
            elif c[0].call(e, x[0], x[1]) != c[1].call(e, x[0], x[1]): print('differs after', e, me, 'process', h); bad += 1
    o = [p.call(e, x[0], x[1]) for p in procs[h][::-1]][::-1]; assert shown(e, x[0], o[0][0], o[0][1], B.L.reveals), (e, h)
    if o[0] != (x[4], x[5]): sys.exit('honest call differs: %s of process %d' % (e, h))
print(os.path.basename(sys.argv[2]), n, 'changed calls,', bad, 'findings;', sorted(st.items())); sys.exit(bad > 0)
