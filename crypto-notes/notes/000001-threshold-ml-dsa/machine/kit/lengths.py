"""lengths.py MOULIN OUT: messages of wrong lengths in each round of a key generation, a resharing and a batch (for chained Moulin also a phase), each in a copy of the process.
The coordinator refuses the round, and what it finds names the sender only. Also a false share, odd disclosures, and pairs that leave no set. Messages have their exact lengths on the heap, for the address sanitizer."""
import collections, os, sys
sys.path.insert(0, sys.argv[1] + '/tests'); from world import *
if os.path.exists(sys.argv[1] + '/tests/disputecoord.py'): from disputecoord import DisputeCoord
W = World(CBack(sys.argv[2], inplace=True), Coord(sys.argv[2] + '/coord.so'), seed=b'lengths'); quorum = hasattr(W.r.l, 'coord_quorum'); L = W.r.l; N = collections.Counter(); V = os.environ.get('V')
libc.malloc.restype = C.c_void_p
def exact(msgs):
    a = (Buf * 256)()
    for j, x in enumerate(msgs): a[j].p = libc.malloc(len(x or b'')); a[j].n = len(x or b''); C.memmove(a[j].p, x or b'', a[j].n)
    return a
def flip(x, *at): x = bytearray(x); [x.__setitem__(a, x[a] ^ 1) for a in at]; return bytes(x)
def cases(name, n, msgs, test, changes=None, places=None):
    for i in places or (0, len(msgs) - 1):
        x = msgs[i]
        for y in changes(x) if changes else {b'', b'\2', x[:2], x[:20], x[:48 * len(msgs) - 1], x[:64 * len(msgs) - 1], x[:len(x) // 2], x[:-1], x + b'\0'} - {x} if x else ():
            sys.stdout.flush()
            if os.fork() == 0: os._exit(not test(i, y, exact(msgs[:i] + [y] + msgs[i + 1:])))
            bad = os.wait()[1] != 0; N[name] += 1; N['failed'] += bad
            if bad: print('FAIL', name, 'round', n, 'position', i, 'length', len(y), 'of', len(x))
def run(name, batch):
    def tamper(n, msgs, rep):
        def test(i, y, a):
            r, b, F = (Buf * 256)(), C.c_int(), Findings(); c = L.coord_round(W.h, a, r, C.byref(b)); who = W.procs[i].who[1] + 128 * (W.procs[i].who[0] == 2)
            F.nc = F.np = F.ns = F.open = 1      # findings of an earlier round
            how = L.coord_failed(W.h, a, r, C.byref(F)); f = F.show()
            if V: print(name, n, i, len(y), c, b.value, how, {k: v for k, v in f.items() if v}); sys.stdout.flush()
            if not batch: return c == -1 and b.value == who and not how and not any(f.values())
            if len(y) == 1: return (n == 1 or (c, b.value) == (-2, 258)) and c < 0 and not f['silent'] and (f['cheat'], f['pairs'] + [x[:2] for x in f.get('claims', [])]) in (([who], []), ([], [tuple(sorted((who, 2)))]))
            return c < 0 and not f['pairs'] and (f['silent'], f['cheat']) == (([who], []) if not y else ([], [who]))
        def many(i, y, a):      # more than f false forms show a false task
            r, b, F = (Buf * 256)(), C.c_int(), Findings(); a[1].n = 2; L.coord_round(W.h, a, r, C.byref(b)); L.coord_failed(W.h, a, r, C.byref(F)); f = F.show(); return len(y) < 2 or (f['open'], f['cheat']) == (1, [])
        def off(i, y, a):      # decoding finds a false share
            r, b, F = (Buf * 256)(), C.c_int(), Findings(); c = L.coord_round(W.h, a, r, C.byref(b)); return c == -8 and L.coord_failed(W.h, a, r, C.byref(F)) == 0 and (F.show()['cheat'], F.open) == ([0], 0)
        def longer(i, y, a): r, b, F = (Buf * 256)(), C.c_int(), Findings(); a[1].n -= 1; L.coord_round(W.h, a, r, C.byref(b)); return L.coord_failed(W.h, a, r, C.byref(F)) == 0 and (F.open, F.nc) == (1, 0)
        if rep is None and n == 5 and batch and W.judge and not quorum: cases('two senders', n, msgs, longer, lambda x: {x[:-1]}, [0])
        if rep is None and n < 90: cases(name, n, msgs, test)
        def found(i, y, a): r, b, F = (Buf * 256)(), C.c_int(), Findings(); L.coord_round(W.h, a, r, C.byref(b)); L.coord_failed(W.h, a, r, C.byref(F)); return (F.show()['cheat'], F.open) == want
        if rep is None and n == 20 and batch and quorum: want = ([0], 0) if W.judge else ([], 1); cases('false symbol', n, msgs, found, lambda x: {flip(x, 64 * sum(map(bool, msgs)) + 5)}, [0])      # no name without a record
        if rep is None and n in (4, 19) and batch and quorum: want = [], 0; cases('complaint of a party that holds nothing', n, msgs, found, lambda x: {b'\4'}, [0])
        if rep is None and n == 19 and W.judge: cases('false share', n, msgs, off, lambda x: {flip(x, (48 + 16 * quorum) * 4 + 5)}, [0])
        if rep is None and n == 5 and batch and quorum: cases('two senders', n, msgs, many)
    return tamper
W.committee(1, 3, 1, 5, *[3] * quorum); W.committee(2, 3, 1, 5, *[3] * quorum); fp = ()
while isinstance(fp, tuple): fp = W.keygen(1, run('key generation', False))
S = list(range(5)); K = [] if quorum else [32]
W.batch(1, fp, *K, S, 2, 3 + quorum, run('batch', True)); W.judge = True; B = W.batch(1, fp, *K, S, 2, 4, run('batch with a record', True)); W.judge = False
if quorum:
    F = Findings(); F.nc = F.ns = 1; N['failed'] += L.coord_ready(B['h'], exact([b''] * 5), C.byref(F)) != 0
    new, free, got, seen = L.phase_new, L.phase_free, C.create_string_buffer(128), []; L.phase_new = lambda *a: setattr(W, 'p', new(*a)) or W.p; L.phase_free = lambda p: seen.append(L.phase_keyed(p, got) - sum(got.raw)) or free(p)
    W.sign(B, b'\0\0m', 3, tamper=lambda n, calls, ans: n == 2 and ans is None and seen.append(L.phase_chal(W.p) + 1)); N['failed'] += seen != [0, 0]      # no challenge yet; the number of keys
    K = DisputeCoord(L, fp, None); t = C.create_string_buffer(b'\1' * len(K.t), len(K.t)); L.disputecoord_free(L.disputecoord_rows(fp, t, C.byref(Findings()))); N['failed'] += any(t.raw)
    if hasattr(L, 'coord_room'): L.coord_room.argtypes = [C.c_void_p]; N['failed'] += L.coord_room(B['h']) != 1
    W.committee(3, 2, 1, 3, 3); W.judge = True; W.batch(3, W.keygen(3), [0, 1, 2], 1, 3, lambda n, m, rep: rep is None and n == 5 and m.__setitem__(1, flip(m[1], 64 * 3))); W.judge = False
    N['failed'] += W.found.show()['cheat'] != [1]      # a replay among three
else:
    new = L.phase_new; L.phase_new = lambda *a: setattr(W, 'p', new(*a)) or W.p; sig, k = C.create_string_buffer(3309 * 32), C.c_int()
    W.sign(B, b'\0\0m', 3, lambda n, msgs, rep: rep is None and cases('phase', n, msgs, lambda i, y, a: L.phase_round(W.p, a, (Buf * 256)(), sig, C.byref(k)) == -1))
    W.sign(B, b'\0\0m', 3, lambda n, msgs, rep: rep is None and n == 3 and cases('value out of range', n, msgs, lambda i, y, a: L.phase_round(W.p, a, (Buf * 256)(), sig, C.byref(k)) == -1, lambda x: {b'\xff' * 5 + x[5:]}))
    W.judge = True
    for change, want in (lambda x: b'', dict(silent=[1])), (lambda x: flip(x, -1, -65), dict(cheat=[1])), (lambda x: flip(x, 48), dict(pairs=[(1, 2)])):      # after a false piece in the deal
        W.batch(1, fp, 32, S, 2, 4, lambda n, m, rep: rep is None and n in (2, 99) and m.__setitem__(1, flip(m[1], -12000) if n == 2 else change(m[1])))
        N['disclosure'] += 1; N['failed'] += {k: v for k, v in W.found.show().items() if v} != want
c = Chooser(5, 3, 1); c.nd = 4; c.disp[:8] = 0, 1, 1, 2, 0, 2, 3, 4; N['failed'] += L.choose(C.byref(c), 3, C.create_string_buffer(128)) != 0
c.nd = 3; c.disp[:6] = 1, 0, 2, 0, 3, 0; s = C.create_string_buffer(128); N['failed'] += L.choose(C.byref(c), 3, s) != 3 or 0 in s.raw[:3]      # the least cover
c.T = 4; c.nd = 2; N['failed'] += L.choose(C.byref(c), 4, s) != 4 or 0 in s.raw[:4]
c = Chooser(128, 65, 63); E = [(a, b) for a in range(63) for b in range(63, 128)] + [(a, b) for a in range(9) for b in range(a)]; L.note.argtypes = None; end = C.sizeof(c); c = Chooser.from_buffer(z := bytearray(bytes(c) + bytes(8)))
for k in range(5): F = Findings(); F.np = 1024; F.pair[:2048] = sum(E[min(1024 * k, len(E) - 1024):][:1024], ()); L.note(C.byref(c), C.byref(F), 0)
N['failed'] += c.nd != 4096 or any(z[Chooser.disp.offset + 8192:])      # room for 4,096 pairs
W.reshare(1, 2, fp, [0, 2, 3, 4], run('resharing', False))
print(dict(N)); sys.exit(N['failed'] > 0)
