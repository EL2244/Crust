"""traffic.py [blocks] : the second stage at twelve payments per simulated second, with fresh proofs, no network latency and merging off the clock.
One merger adds the new arrivals to its tree every ten seconds and hands the tree to a miner, who holds no bodies. The gaps between blocks are evenly
spaced quantiles of the exponential law of mean 75 s, in random order. A tree stops at 1,450 payments, which with their memos nearly fill a block, and the rest wait."""
import itertools, math, os, random, sys
count = int(sys.argv.pop(1)) if sys.argv[1:] else 8; os.environ.setdefault('REAL', 'lans')
from blocks import *
RATE, TICK, GAP, MOST = 12.13, 10, 75, 1450; rng = random.Random(1)
gaps = [-GAP * math.log(1 - (i + .5) / count) for i in range(count)]; rng.shuffle(gaps); found = list(itertools.accumulate(gaps)); span, arrivals, t = found[-1], [], 0
while (t := t + rng.expovariate(RATE)) < span: arrivals.append(t)
n = len(arrivals); N = fund(2 * n + 32); A = [d.addr(0, 5) for d in D_]; memo = lambda f: len(f.cols[4]) - 7
pay = lambda i: H[i % 8].pay(W.F, [(A[(i + 1) % 8], 1000 + i, b'x')], fr(i), first=i & 8, ins=N[i % 8][i // 8 * 2:i // 8 * 2 + 2])[0].wire()
tree, done, handed, uploads, mined, chain, blocks = None, 0, 0, 0, 0, 0, 0
for tick in range(TICK, int(span) + TICK + 1, TICK):
    while found and found[0] < tick:      # the miner closes the tree that it was last handed
        found.pop(0); blocks += 1
        if not tree: W.mine(); continue
        o = robj(tree.wire()).check(W.F); ways = [o]
        try: ways.append(merge(W.F, o, ty=3))
        except Bad: pass      # a tree at the cap on weights takes no further slot
        raw = min((mine(W.F, [x]) for x in ways), key=len); refused = W.add(raw); assert not refused, refused
        B = Blk(raw); c = list(map(len, B.col)); bare_ = len(raw) - c[5] - c[6] - sum(sum(len(leb(len(p))) for p in f.parts) - f.n - 7 for f in B.fs) - B.n
        say('block', blocks, 'payments', len(B.fs), 'bytes less header and memos', bare_, 'log', c[9], 'block proof', c[10]); mined += len(B.fs); chain += bare_; tree = None
    if not found: break
    new = [i for i in range(done, n) if arrivals[i] < tick][:MOST - len(tree.fs if tree else ())]
    if not new: continue
    done += len(new); R = list(map(rrel, pmap(lambda i: cached(('traffic', i), lambda: pay(i)), new)))
    uploads += sum(len(r.wire()) - memo(r.f) for r in R); tree = merge(W.F, join(([tree] if tree else []) + R)); handed += len(tree.wire()) - sum(map(memo, tree.fs.values()))
say('arrived', n, 'in %.0f s; mined' % span, mined, 'in', blocks, 'blocks; bytes a payment %.0f' % (chain / mined), '; Mbit/s to a miner without bodies %.2f, with bodies %.1f' % (8e-6 * handed / span, 8e-6 * uploads / done * RATE))
