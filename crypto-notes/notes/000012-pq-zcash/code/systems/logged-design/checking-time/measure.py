# measure.py STAGE SUBROOTS: times the validator's check of proofs on blocks of many shapes, on one core, at capacity 256.
# STAGE is Q or M, and SUBROOTS the number of subroots in each past epoch. Each line gives a block's name, the counts
# that the table of charges multiplies (COUNTS), its charge and the least of five times, in microseconds.
import os, sys
HERE_ = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(1, HERE_ + '/../chain')
stage, live = sys.argv[1], int(sys.argv[2])
EPOCH = 32768
for k, v in dict(E=EPOCH, LAG=512, LA=4096, MD=100, DL=100, BACK=10, LF=1024, LIVE=live, BR='0:%s:256' % stage, SUB=1 << 45, POOL=1,
                 T0=255 * EPOCH + 300, REAL='lans').items():
    os.environ.setdefault(k, str(v))
from parties import *
import collections

COUNTS = ('group approval stacked slow slow_full_subroots seal stacked_kind epoch epoch_subroots kind_epoch_subroots '
          'merge capacity merge_epoch_subroots').split()


def counts(lists, ct):
    c = collections.Counter(group=len(ct), approval=sum(bool(y.ap) for y in ct.values()), seal=len(lists))
    kind = lambda y: (y.P.st, bool(y.ap))
    for l in lists:
        full = [ct[x] for x in l if x in ct]
        n = collections.Counter(map(kind, full))
        stacked = [y for y in full if n[kind(y)] > 2]
        c['stacked'] += len(stacked)
        c['slow'] += len(l) - len(stacked)
        c['slow_full_subroots'] += sum(y.tab.nt for y in full if n[kind(y)] <= 2)
        c['stacked_kind'] += sum(v > 2 for v in n.values())
        epochs = {len(y.tab.R): y.tab.nt for y in full}
        c['epoch'] += len(epochs)
        c['epoch_subroots'] += sum(epochs.values())
        c['kind_epoch_subroots'] += sum({(kind(y), len(y.tab.R)): y.tab.nt for y in stacked}.values())
        for node in (y for x in l if type(x) is Nd for y in x.nodes()):
            groups = [ct[y] for y in node.s if y in ct]
            c['merge'] += 1
            c['capacity'] += len({y.P.st for y in groups})
            c['merge_epoch_subroots'] += sum({len(y.tab.R): y.tab.nt for y in groups}.values())
    return [c[k] for k in COUNTS]


chain = Twin()
devices = [Device(G('seed', i)) for i in range(8)]
hosts = [Host(d, 4) for d in devices]
payees = [d.addr(0, 5) for d in devices]
chain.mine(mint=[hosts[i % 8].addr(G('handle', i), 12) + (10**8,) for i in range(1024)])
chain.mine(n=MD + BACK)
notes = [h.notes(chain.F) for h in hosts]
cache = os.environ.get('CACHE', HERE + '/build/cache')
os.makedirs(cache, exist_ok=True)


def release(i, actions):
    """Payment number i, of that many actions, proved at the present anchor."""
    path = '%s/t-%s' % (cache, G('cache', i, actions, chain.F.hd, lib(1).ty, lib(1).tya, lib(1).bid, BUILD).hex()[:24])
    if not os.path.exists(path):
        r = hosts[i % 8].pay(chain.F, [(payees[(i + 1) % 8], 1000 + i, b'')], G('fresh', i), ins=notes[i % 8][i // 8:i // 8 + 1], n=actions)[0]
        open(path + '.t', 'wb').write(r.wire())
        os.rename(path + '.t', path)
    return open(path, 'rb').read()


make = lambda first, n, actions=2: list(map(rrel, pmap(lambda i: release(i, actions), range(first, first + n))))
old = make(0, 32)                                  # anchors that see 254 closed epochs
chain.mine(n=LAG - 300 + BACK + 1 - (chain.F.t - T0))
new, rings = make(32, 256), make(288, 8, 16)       # anchors that see 255; rings of eight groups, two of them with approvals
assert ix(old[0].f.l) + 1 == ix(new[0].f.l)


def show(label, lists):
    raw = mine(chain.F, lists)
    threads, pf.THR, times = pf.THR, 1, []
    for _ in range(5):
        TM.clear()
        block = chain.P.add(raw)
        times.append(TM['nodes'] + TM['seals'])
        chain.P.undo()
    pf.THR = threads
    print(stage, live, label.replace(' ', '_'), *counts(block.Ls, native(chain.P, block.fs).ct), block.tm - ctm(chain.P, block.t), round(1e6 * min(times)), flush=True)


split = lambda R, k: [join(R[i:i + k]) for i in range(0, len(R), k)]
print('# stage subroots block', *COUNTS, 'charge time')
for n in (1, 2, 3, 4, 8, 16, 32, 64, 128, 256):
    show('direct %d' % n, [join(new[:n])])
for seals, k in ((8, 1), (8, 2), (32, 2), (8, 3), (8, 8), (4, 32)):
    show('%d seals of %d' % (seals, k), split(new[:seals * k], k))
for n in (1, 2, 8):
    show('%d rings' % n, [join(rings[:n])])
    show('%d rings and 32' % n, [join(rings[:n] + new[:32])])
for n in (1, 2, 16, 32):
    show('two epochs, %d each' % n, [join(old[:n] + new[:n])])
show('8 seals, two epochs in each', [join(old[4 * i:4 * i + 4] + new[4 * i:4 * i + 4]) for i in range(8)])
if stage == 'M':
    for n in (2, 4, 16, 64, 256):
        tree = merge(chain.F, join(new[:n]))
        show('tree of %d' % n, [tree])
        show('tree of %d under one slot' % n, [merge(chain.F, tree, ty=3)])
    fours = merge(chain.F, join(new[:128]), levels=1)
    show('32 tops', [fours])
    show('32 tops in 8 seals', [merge(chain.F, join(new[16 * i:16 * i + 16]), levels=1) for i in range(8)])
    show('32 one-slot tops', [merge(chain.F, join(new[:32]), ty=3)])
    show('tree of rings', [merge(chain.F, join(rings))])
    show('tree over two epochs', [merge(chain.F, join(x for p in zip(old, new) for x in p))])
    tree = merge(chain.F, join(new[:64])).check(chain.F)
    show('tree of 64, half cut', [tree.cut(lambda f: f.wid[0] & 1)])
    show('tree of 64 and 32 direct', [join([tree] + new[64:96])])
