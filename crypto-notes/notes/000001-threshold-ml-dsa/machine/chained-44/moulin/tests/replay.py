"""replay.py OUT TRACE...: the calls of traces of ref/moulin.py on the printed entries; prints the first differences."""
import sys, struct, os
sys.path.insert(0, os.path.dirname(__file__)); from world import *
B = CBack(sys.argv[1], inplace=os.path.exists(sys.argv[1] + '/inplace'))
worst = 0
for f in sys.argv[2:]:
    d, k, procs, n, bad, cnt = open(f, 'rb').read(), 0, {}, 0, 0, {}
    while k < len(d) and bad < 6:
        e, h = NAMES[d[k]], struct.unpack_from('<I', d, k + 1)[0]; k += 5; x = []
        for _ in range(6): l = struct.unpack_from('<I', d, k)[0]; x.append(d[k + 4:k + 4 + l]); k += 4 + l
        if e in NAMES[:5]: procs[h] = B.proc(); o = procs[h].start(e, *x[:4]); cnt[h] = 1
        elif h in procs: o = procs[h].call(e, x[0], x[1]); cnt[h] += 1
        else: continue
        n += 1
        for nm, a, b in (('public', o[0], x[4]), ('secret', o[1], x[5])):
            if a != b:
                df = [i for i in range(min(len(a), len(b))) if a[i] != b[i]]
                print('%s call %d: %s of process %d (its call %d): %s reply, lengths %d / %d, %d bytes differ, first at %s, last at %s' %
                      (os.path.basename(f), n, e, h, cnt[h], nm, len(a), len(b), len(df), df[:1], df[-1:])); bad += 1; procs.pop(h, None)
    print(os.path.basename(f), n, 'calls,', 'equal' if not bad else 'DIFFERENT'); worst |= bad
sys.exit(worst > 0)
