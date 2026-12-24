"""heads.py OUT READY: each value of the byte of f, first bytes of claims, stored shares of other lengths and the empty M' at the starts of the coordinator's code for phases, disputes and batches (thaw.so)."""
from stage import *
out = sys.argv[1]; W = World(CBack(out, inplace=True), None); B = load(W, sys.argv[2]); L = C.CDLL(out + '/thaw.so'); fp, S, f, res = B.fp, B.H, B.f, []
def opens(fn, e, pn, sn, *a):
    z = [np.zeros(pn, np.uint8), np.zeros(sn + 1, np.uint8)]; fn.restype = C.c_void_p; n = C.c_uint64(); U = C.c_uint64; a += (b'',) * (4 - len(a))
    libc.free(fn(e, U(z[0].ctypes.data), U(pn), U(z[1].ctypes.data), U(sn), *[y for x in a for y in (x, U(len(x)))], C.byref(n))); assert z[0][0] or not z[0].any(); return bool(z[0][0])
put = lambda x, o, y: x[:o] + bytes([y]) + x[o + 1:]
seen = sheet(B.P[S[0]].store[0], fp[8800:8812], [0]) + bytes(S); st = b'\5' + fp[:64] + b'\0\1' + bytes(64) + b'\2' + bytes(256)
phase_ = lambda s, M=b'\0\0m': opens(L.core, 0, 1 << 20, 1 << 25, mask(S) * 2 + hand.code(0, 1024), M, s, bytes(16128))
disputecoord = lambda x, i=b'\0': opens(L.core, 5, 1 << 20, 0, i, x); ledger = lambda x: opens(L.batchcoord, 0, 1 << 19, 0, fp[:64] + bytes([32, 1, B.w, B.w] + S), x)
def say(n, got, want): res.append(got == want); print('ok  ' if got == want else 'FAIL', n, got if len(got) < 9 else (got[0], got[-1], len(got)))
say('phases', [y for y in range(256) if phase_(put(seen, 2601, y))], list(range(193, 193 + (B.w - 1) // 2)))
for i in (b'\0', st): say('judge', [y for y in range(256) if disputecoord(put(fp, 8809, y), i)], list(range(192, 256)))
say('batches', [y for y in range(256) if ledger(put(fp, 8809, y))], [192 + g for g in range(1, min(B.T, B.b)) if 2 * g < B.w and B.b <= max(B.T, 2 * g + 1)])
say('first byte of a claim', [y for y in range(256) if disputecoord(fp, put(st, 0, y))], [5])
say('lengths', [n for n in (6636, 6637, 8812, 8813, 8814) for g in (disputecoord, ledger) if g((fp[:n - 13] + bytes(9))[:n - 13] + fp[8800:])], [8813, 8813])
say("the empty M'", [phase_(seen, M) for M in (b'', b'\0')], [False, True])
sys.exit(not all(res))
