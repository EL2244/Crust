"""seal_times.py M|Q : whole blocks of reference payments with real block proofs, at capacity 256. For each size: mean bytes over several lists, the block
prover's core-seconds on THR threads, and the validator's time on one core (medians). In the second stage one merger makes the tree, off the clock, and the
block takes the shorter of a four-slot and a one-slot top. Bytes leave out the header and memos, and add 9 for second nullifiers."""
import os, sys, statistics as st
stage = sys.argv.pop(1); os.environ.update(REAL='lans', BR='0:%s:256' % stage)
from blocks import *
sizes = list(map(int, os.environ.get('SZ', '1,2,5,16,75,300,910').split(','))); n = max(sizes); N = fund(2 * 910 + 32); A = [d.addr(0, 5) for d in D_]
pay = lambda i: H[i % 8].pay(W.F, [(A[(i + 1) % 8], 1000 + i, b'x')], fr(i), first=i & 8, ins=N[i % 8][i // 8 * 2:i // 8 * 2 + 2])[0].wire()
R = list(map(rrel, pmap(lambda i: cached(i, lambda: pay(i)), range(n))))

def core_seconds(f): a = sum(cpu()); t = time.time(); r = f(); return r, sum(cpu()) - a, time.time() - t
def bare_bytes(raw):
    B = Blk(raw); c = list(map(len, B.col)); return len(raw) - B.n - c[5] - c[6] - sum(sum(len(leb(len(p))) for p in f.parts) - f.n - 7 for f in B.fs), c[9], len(B.seals[0])
def validate(raw):
    th, pf.THR, v = pf.THR, 1, []
    for _ in range(5): t = time.time(); W.P.add(raw); v.append(time.time() - t); W.P.undo()
    pf.THR = th; return st.median(v)
def block(L):      # the shortest block for these releases
    o = join(L); ways = [o]
    if not P.Q:
        o, t, _ = core_seconds(lambda: merge(W.F, o)); merging.append(t); ways = [robj(x.wire()).check(W.F) for x in [o] * (len(L) > 1) + [merge(W.F, o, ty=3)]]
    raw, x = min(((core_seconds(lambda: mine(W.F, [x])), x) for x in ways), key=lambda r: len(r[0][0]))
    handed.append(len(x.wire()) - sum(len(f.cols[4]) - 7 for f in x.fs.values())); return raw

say('threads', pf.THR, 'processor', [l.split(':')[1].strip() for l in open('/proc/cpuinfo') if 'model name' in l][0])
for k in sizes:
    merging, handed = [0] * P.Q, []
    runs = [block((R[i * k % n:] + R)[:k] if k * 2 <= n else R[i:k] + R[:i]) for i in range(ev('RUNS') or (12 if k < 100 else 3))]; b = [bare_bytes(r[0]) for r in runs]
    if os.environ.get('KEEP'): open('%s/block-%s-%d' % (os.environ['KEEP'], stage, k), 'wb').write(runs[0][0])
    say('SIZE %s %4d payments: block proof %.0f B (%d to %d), log %.0f B, bytes a payment %.0f' % (stage, k, st.mean(x[2] for x in b), min(x[2] for x in b), max(x[2] for x in b), st.mean(x[1] for x in b), st.mean(x[0] for x in b) / k + 9), '; the miner receives %.0f B less memos' % st.mean(handed))
    say('TIME %s %4d payments: proving %.2f core-s, %.2f s; validation %.2f ms a payment' % (stage, k, st.median(r[1] for r in runs), st.median(r[2] for r in runs), 1e3 * st.median(validate(r[0]) for r in runs[:3]) / k), '; merging %.2f core-s' % st.median(merging))
if P.Q:      # one thin item of another class beside a stacked class: the third group of a bundle, which has no approval proof
    x = H[0].pay(W.F, [(A[1], 5, b'')], fr('six'), ins=N[0][-2:], n=6)[0].fill(W.F)[2]; C_ = list(join(R).ct(W.F).values())
    for k in (16, 75, 910):
        if k <= n: say('SIZE Q %4d stacked: %.0f B, with one thin item %.0f B' % (k, *[st.mean(len(P.close([(0, c) for c in C_[i:k] + C_[:i]] + y, b'\0')) for i in range(12 if k < 100 else 3)) for y in ([], [(0, x)])]))
