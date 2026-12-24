"""pycheck.py DUMP...: the calls that run.c dumped, on ref/moulin.py; replies must be equal. Changed calls run in a fork of the process. Starts on a stored share with a value out of range are counted apart:
the Python refuses them, the code does not test its own stored share (SPEC.md, Section 2)."""
import sys, os, struct
H = os.path.dirname(os.path.abspath(__file__)); sys.path[:0] = [H + '/../../ref']; import moulin
C = 2**32 - 1
def spoilt(msg, priv):
    try: moulin.Reader(msg[4224:10368]).body((0, 2048)); moulin.Reader(priv[1632:24864]).body((3968, 1792))
    except (moulin.Bad, moulin.Fail): return len(msg) >= 10381 and len(priv) == 33056
fail = len(sys.argv) < 2
for f in sys.argv[1:]:
    d, k, P, n, bad, kid, skip = open(f, 'rb').read(), 0, {}, 0, 0, None, False; own = 0
    while k <= len(d):
        e, h = (d[k], struct.unpack_from('<I', d, k + 1)[0]) if k < len(d) else (100, None); k += 5; x = []
        if kid is not None and (h != C or e < 5 or e == 13): os._exit(min(kid, 255))
        if h is None: break
        for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
        if e == 100:
            p = os.fork()
            if p: bad += abs(os.waitstatus_to_exitcode(os.waitpid(p, 0)[1])); skip = True
            else: kid, skip = 0, False; P[C] = P[h]
            continue
        n += h == C
        if h == C and 5 <= e < 13 and skip: continue
        if e == 255: P[h] = P[struct.unpack('<I', x[0])[0]].copy(); continue
        if e < 5: P[h] = moulin.Proc(); o = P[h].start(moulin.ENTRY[e], *x[:4])
        elif e == 13: o = moulin.hear(*x[:3])
        else: o = P[h].call(moulin.ENTRY[e], x[0], x[1])
        if tuple(o) != (x[4], x[5]) and e in (2, 3) and spoilt(x[1], x[2]): own += 1
        elif tuple(o) != (x[4], x[5]):
            print('differs', os.path.basename(f), n, moulin.ENTRY[e], len(o[0]), len(x[4]), flush=True)
            if kid is None: bad += 1
            else: kid += 1
    print(os.path.basename(f), n, 'changed calls,', bad, 'differ,', own, 'on spoilt stored shares', flush=True); fail |= bad > 0 or not n
sys.exit(fail)
