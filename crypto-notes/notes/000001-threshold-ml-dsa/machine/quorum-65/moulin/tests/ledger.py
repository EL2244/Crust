"""ledger.py OUT COUNT: note in coord_judge.h against Ledger.step of lean/Coordinator/Count.lean, on random findings without pairs; r is the party that note lets return."""
import sys, os, random
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__))); from world import *
l = Coord(sys.argv[1] + '/coord.so').l; rnd = random.Random(1); bad = steps = voids = backs = 0
for t in range(int(sys.argv[2])):
    N = rnd.choice((3, 4, 7, 12, 128)); f = rnd.randint(1, (N - 1) // 2); n0 = rnd.randint(2 * f + 1, N); c = Chooser(N, n0, f); named, bench = set(), set()
    for u in range(30):
        names, late, failed = rnd.sample(range(N), rnd.choice((0, 0, 0, 1, rnd.randint(0, f)))), rnd.sample(range(N), rnd.choice((0, 1, 1, rnd.randint(0, N)))), rnd.random() < .6
        q = list(c.late[:c.nl]); r = next((i for i in q if c.stays[i] <= 1), q[0] if q else N)
        F = Findings(len(names), 0, len(late)); F.cheat[:len(names)] = names; F.silent[:len(late)] = late; e = l.note(C.byref(c), C.byref(F), failed)
        new = named | set(names); late = late if len(late) <= N - n0 else []; went = bool(new - named or set(late) - new - bench)
        bench = (bench | set(late)) - new - ({r} if failed and not went else set()); named = set() if f < len(new) else new
        steps += 1; voids += e < 0; backs += failed and not went and r < N; bad += named != {i for i in range(N) if c.id[i]} or bench != set(c.late[:c.nl]) or len(bench) != c.nl or (e > 0) != (went and e >= 0)
print(steps, 'steps,', voids, 'void,', backs, 'returns,', bad, 'differ'); sys.exit(bad > 0)
