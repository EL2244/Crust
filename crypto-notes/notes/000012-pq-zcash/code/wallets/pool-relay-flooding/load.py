# load.py: honest load on pool.py, on a model clock. A relay, a fat miner and a thin miner; the miners take turns.
# Proofs are ideal, and every build, merge, pull and check is charged a time, from build_times.out for proving. Run releases.py first.
# env: BR (0:Q:256 first stage, 0:M:256 second), RATE (payments a second), CORES (3 or 6), NB (blocks), SEED, YIELD (0: merging ahead does not yield).
import os, sys
sys.path.insert(1, os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-design/chain')
for k, v in dict(E=32768, LAG=512, LA=4096, MD=100, DL=100, BACK=10, LF=1024, LIVE=38, BR='0:Q:256', SUB=1 << 45, KEEP=10, STRICT=1).items():
    os.environ.setdefault(k, str(v))
os.environ.setdefault('T0', str((int(os.environ['BR'].split(':')[-1]) - 1) * 32768 + 600))
from pool import *
import pool as po, glob, numpy as np

RATE, CORES, NB, SEED, YIELD = ev('RATE', 12), ev('CORES', 6), ev('NB', 20), ev('SEED', 1), ev('YIELD', 1)
INTAKE = 12_500_000               # bytes a second at each node

CHECK = 8e-4                      # seconds to check a group in a block, as rule 8 charges a stacked payment

def measured(kind):               # seconds on CORES threads against the number of groups: linear between the points and past the last
    rows = [l.split() for l in open(os.path.dirname(os.path.abspath(__file__)) + '/build_times.out')]
    n, t = zip((0, 0), *[(int(r[2]), float(r[3])) for r in rows if r[:2] == [kind, str(CORES)]])
    return lambda x: float(np.interp(x, n, t)) + max(0, x - n[-1]) * (t[-1] - t[-2]) / (n[-1] - n[-2])
UNMERGED, MERGED, MERGE = map(measured, ('unmerged', 'merged', 'merge'))

def list_time(full, trees):       # a block proof on unmerged groups and on trees of these sizes; a top after the first counts as an unmerged group
    return UNMERGED(full + max(len(trees) - 1, 0)) + MERGED(sum(trees))

spent = [0.0]                     # model seconds used by the job in hand
due = {}                          # when each tree is finished
def groups(L): return sum(len(o.keys()) + 12 for o, _ in L)

trial0, merge0, closer0, pull0 = po.trial, po.merge, po.closer, Node.pull
def timed_trial(S, L, *a):
    spent[0] += CHECK * groups(L); return trial0(S, L, *a)
def timed_merge(S, o):            # the merger also derives the challenges of the trees that it joins
    spent[0] += MERGE(len(o.tops)) * (len(o.tops) > 1) + CHECK * sum(len(t.live()) for t in o.tops if type(t) is Nd)
    o = merge0(S, o); due[q1(o.tops[0])] = net.now + spent[0]; return o
def timed_closer(S, L):
    for o, proof in L:
        if not proof: trees = [len(t.live()) for t in o.tops if type(t) is Nd]; spent[0] += list_time(len(o.tops) - len(trees), trees)
    return closer0(S, L)
def timed_pull(s, p):
    n = s.n['pulled']; pull0(s, p); spent[0] += CHECK * groups(s.pul.get(p, ())) * (s.n['pulled'] - n)
po.trial, po.merge, po.closer, Node.pull = timed_trial, timed_merge, timed_closer, timed_pull

P = lib(1); close0, verify0 = P.close, P.verify      # an ideal block proof is padded to about the length of a real one
def length(I): full = sum(i[0] < 1 for i in I); return 19_000 + 7_000 * full.bit_length() + 20 * (len(I) - full)
P.close = lambda I, x, any_=0: (lambda s: s and s.ljust(length(I), b'\0'))(close0(I, x, any_))
P.verify = lambda I, x, b, same=0: len(b) == length(I) and verify0(I, x, b[:32])

def releases(folder):             # (index, file, kind, bytes); kind 1 is a bump of the payment before it
    out = []
    for name in sorted(glob.glob(folder + 'h?')):
        f, i = open(name, 'rb'), 0
        while (x := f.read(5)): out.append((i, name, x[0], f.read(num(x[1:])))); i += 1
    out.sort(key=lambda x: x[:2])
    return [x for x in out if not x[2]], {(x[0] - 1, x[1]): x for x in out if x[2]}

folder = '%s/build/cache/releases-%s-stub/' % (HERE, BR[0][2])
payments, bumps = releases(folder)
net = Net()
relay, fat, thin = Node(net, 'relay', 1, kap=INTAKE), Node(net, 'fat', 1, 0, 'direct' if Q0 else 'merge', kap=INTAKE), Node(net, 'thin', 0, 0, 0, 1, kap=INTAKE)
for n in net.N: n.key = G('key', n.name, SEED); n.move(T0, dec(open(folder + 'chain', 'rb').read())[0])
fat.link(relay); thin.link(relay, fat); thin.from_ = [fat, relay]; net.q.clear()
entered, enter0 = {}, fat.enter
fat.enter = lambda x, O: (entered.__setitem__(x.id, net.now), enter0(x, O))

class Job:                        # what a miner's cores are doing
    def __init__(s): s.tip, s.free, s.result, s.started, s.owed, s.ahead, s.paused, s.since = None, 0, None, None, False, False, None, 0
jobs, check, longest = {fat: Job(), thin: Job()}, [0.0], collections.Counter()

def work(m, j):
    now = net.now
    unfinished = lambda: [o for o in m.top if due[q1(o.tops[0])] > now]
    if j.tip != m.S.hd:           # a new tip aborts the job, with the trees that it had not finished
        j.tip, j.free, j.result, j.ahead, j.paused, j.since = m.S.hd, now + check[0], None, False, None, now
        m.top = [o for o in m.top if o not in unfinished()]
    if j.result and now >= j.free:
        m.put(j.result); j.result = None
        if m is fat and j.since is not None and not j.owed: longest['full'] = max(longest['full'], j.free - j.since); j.since = None
    tick = now % TICK == 5 * (m is thin)
    if now < j.free:
        if not (j.ahead and tick and YIELD): return
        j.paused = unfinished(), j.free - now; m.top = [o for o in m.top if o not in j.paused[0]]
    spent[0], j.ahead, new = 0.0, False, j.started != m.S.hd
    if new or j.owed or tick or m is thin and m.kn.get(fat, [0, 0])[1] < m.S.t and fat.out:
        first, got = new and m.fat, sum(m.got.values())
        j.result = m.build(quick=first); t = spent[0] + (sum(m.got.values()) - got) / INTAKE
        j.free, j.started, j.owed = now + t, m.S.hd, first
        if m is fat: longest['first' if first else 'later'] = max(longest['first' if first else 'later'], t)
    elif j.paused:                # resume, unless a build has merged some of these payments meanwhile
        trees, rest = j.paused; j.paused = None; held = {w for o in m.top for w in o.fs}
        if all(held.isdisjoint(o.fs) for o in trees):
            m.top += trees; due.update((q1(o.tops[0]), now + rest) for o in trees); j.free, j.ahead = now + rest, True
    elif m.mode == 'merge' and sum(m.wb.values()) > Wt():
        m.merge(); j.free, j.ahead = now + spent[0], True

sent, pending, mined, backlog, stale = {}, {}, {}, [], [0]
def post(x):
    f = rwire(Rd(x[3]))
    if still(relay.S, f): sent.setdefault(f.m, (net.now, bf(f))); pending[f.m] = x, f; relay.submit(x[3], 0, relay.hk)

def block(m):
    parent, pool = jobs[m].tip_time, list(m.pool.values())
    m.move(m.S.t, [m.cur(to=G('to', m.name))]); b = m.ch[-1]; check[0] = CHECK * grp(b.fs)
    for f in b.fs: mined[f.m] = net.now
    if m is fat:                  # step 4 of Served: how long had a payment been pooled that is left out of a block without F_j?
        room, inside = Wt() - (Wt() // 8 if m.mode == 'merge' else WS()), {f.wid for f in b.fs}
        paid_ = [sum(f.fee for f in b.fs if bf(f) >= i) >= room * PRC * (1 + 4 ** i / 10) for i in range(9)]
        stale[0] = max([stale[0]] + [net.now - max(entered[x.id], parent) for x in pool if x.f.wid not in inside and not paid_[x.b] and still(m.S, x.f)])
    backlog.append(sum(still(m.S, f) for _, f in pending.values()))
    print('t %4d %-4s payments %4d weight %.2f W, block proofs %d, bytes %d, left %d' % (net.now, m.name, len(b.fs), sum(map(wf, b.fs)) / Wt(), len(b.seals), len(b.raw), backlog[-1]), flush=True)

rng = np.random.default_rng(SEED)
gaps = rng.exponential(75, NB); times = list(np.cumsum(gaps)); times += [times[-1] + 75 * i for i in range(1, 19)]
print('stage', 1 if Q0 else 2, 'rate', RATE, 'cores', CORES, 'yield', YIELD, 'seed', SEED)
print('gaps: %d, from %.0f to %.0f s, mean %.0f s; mean wait with no delay and no cap %.0f s' % (NB, gaps.min(), gaps.max(), gaps.mean(), (gaps ** 2).sum() / 2 / gaps.sum()))
k = i = 0; later = []; seen = None
for j in jobs.values(): j.tip_time = 0
while k < NB or pending and k < NB + 18:      # after NB blocks arrivals stop, and blocks come every 75 s
    n = rng.poisson(RATE * (k < NB)); batch = payments[i:i + n]; i += n
    for x in batch + [x for t, x in later if t == net.now]: post(x)
    net.step(); later += [(net.now + 20, bumps[x[:2]]) for x in batch if x[:2] in bumps]
    new, seen = seen != relay.S.hd, relay.S.hd
    if new: pending = {y: x for y, x in pending.items() if still(relay.S, x[1])}
    if new or net.now % TICK == 0:            # wallets repeat their offers
        asked = {a[2][1] for a in relay.op}
        for x, f in pending.values():
            if b'\0' + f.wid not in relay.pool and b'\0' + f.wid not in asked: relay.submit(x[3], 0, relay.hk)
    for m, j in jobs.items():
        if j.tip != m.S.hd: j.tip_time = net.now + check[0]
        work(m, j)
    while k < len(times) and net.now >= times[k]:
        block((thin, fat)[k % 2]); k += 1
        if k == NB: end, count = net.now, len(mined)
net.step(2 * net.lat)
assert i <= len(payments) and len({x.S.hd for x in net.N}) == 1 and not any(x.ban or x.n['halved'] for x in (fat, thin))
waits = [[mined[m] - t for m, (t, b) in sent.items() if m in mined and (b > 0) == j] for j in (0, 1)]
top = int(gaps.argmax()); clear = [i - top for i in range(top, NB) if backlog[i] < 500][:1]
print('result: blocks from the longest gap until the backlog is under 500:', *clear or ['not within the run'])
t_c = max(longest['first'], longest['later'])
print('result: sent %.1f/s, mined %.1f/s, backlog largest %d, last %d; mean wait band 0 %.0f s, higher bands %.0f s; unmined %d' % (len(sent) / end, count / end, max(backlog[:NB]), backlog[NB - 1], np.mean(waits[0]), np.mean(waits[1]), len(sent) - len(mined)))
print('result: longest first build %.1f s, later build %.1f s, tip to end of second build %.1f s; oldest left out without F_j %d s, bound 10 + 2 t_c = %.0f s' % (longest['first'], longest['later'], longest['full'], stale[0], 10 + 2 * t_c))
