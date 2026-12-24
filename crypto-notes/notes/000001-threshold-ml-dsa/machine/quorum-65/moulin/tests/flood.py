"""flood.py COORD_SO N f: (N - 1)^2 claims that are not made; time and memory of the coordinator in a dispute."""
import sys, os, time, resource, struct
sys.dont_write_bytecode = True; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from disputecoord import *
so, N, f = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]); l = C.CDLL(so); T = max(2 * f + 1, N - f)
fp = os.urandom(64) + bytes(6560) + struct.pack('<Q', 1) + bytes([T, 192 + f, N, T, 0]); K = DisputeCoord(l, fp, None)
t = bytearray(128 * 128 * 65 + 1); t[:16384] = b'\1' * 16384; t[-1] = 1; K.t = C.create_string_buffer(bytes(t), len(t))
# party 1 has sent false view tags to all: each other seal stays shut, claims on all tags (coord_failed, code -3)
L = [(i, j) for i in range(N) if i != 1 for j in range(N) if j != i]; A = (Claim * len(L))(); keep = []
for k, (i, j) in enumerate(L): x = C.create_string_buffer(b'\0' + bytes(64) + b'\0' + os.urandom(64), 130); keep.append(x); A[k] = Claim(i, j, (C.c_uint8 * 32)(), k - k % (N - 1), N - 2, Buf(C.cast(x, C.c_void_p), 130))
F = Findings(); F.nk = len(L); F.k = C.cast(A, C.POINTER(Claim))
def vm(): s = open('/proc/self/status').read(); return [int(s.split(k)[1].split()[0]) >> 10 for k in ('VmPeak:', 'VmHWM:')]
v0 = vm(); t0 = time.process_time(); c = l.disputecoord_new(fp, K.t, C.byref(F), bytes(128)); t1 = time.process_time() - t0; q = C.POINTER(Plea)(); ans = []; tt = []
while True:
    a, k = bufs(ans); t0 = time.process_time(); n = l.disputecoord_next(c, a, C.byref(q)); tt.append(round(time.process_time() - t0, 2))
    if not n: break
    ans = [b''] * n
print(so[-30:], 'N', N, 'claims', len(L), 'new %.2f s, waves' % t1, tt, 'VmPeak, HWM MB before', v0, 'after', vm(), 'late', F.ns)
