# list_lengths.py Q|M K1+K2 : bytes of real block proofs on the longest lists that the policy makes, where two capacities meet and epochs have all 342 subroots.
# A list mixes four types of group: at each capacity, with and without an approval proof. Each type is absent, slow (two groups) or batched. Lists repeat their items.
import itertools, math, os, sys
chain = os.path.dirname(os.path.abspath(__file__)) + '/../../systems/logged-design/chain'; sys.path.insert(1, chain)
stage, caps = sys.argv[1:3]; low, high = map(int, caps.split('+'))
os.environ.update(REAL='lans', BR='0:%s:%s' % (stage, caps), T0=str(16 * (low - 1) - 2), LIVE='342', SUB=str(1 << 45))
from parties import *

W = Twin(); A = Host(Device(b'a' * 32), 4); to = Device(b'b' * 32).addr(0, 1); fr = lambda i: G('fr', i); P = lib(1)
W.mine(mint=[A.addr(fr(99 + i), 12) + (10**8,) for i in range(40)]); W.mine(n=MD + 1); notes = A.notes(W.F); R = []
while ix(W.F.t - 1) <= low + 1:                # a bundle of eight groups at every second height, across the change of capacity
    R.append(A.pay(W.F, [(to, 5, b'')], fr(len(R)), ins=notes[len(R):len(R) + 1], n=16)[0]); W.mine(n=2)
groups = join(R).ct(W.F); assert all(c.ok() for c in groups.values())
types = collections.defaultdict(list); heads = {}
for (w, g), c in groups.items(): types[c.P.st, bool(c.ap)].append(c); heads[c.P.st, pb(c.f.l), g] = c
types = [types[k] for k in sorted(types)]; heads = list(heads.values()); assert len(types) == 4
take = lambda kind, X, n: [(kind, X[i % len(X)]) for i in range(n)]

def mixes(n):                                  # lists of n groups, named by a letter for each type: - absent, s slow, b batched
    for m in '--b-', '---b', 'sssb', 'ssbs', 'sbsb', 'bbbb':
        yield m, sum((take(0, X, {'-': 0, 's': 2, 'b': (n - 2 * m.count('s')) // m.count('b')}[x]) for x, X in zip(m, types)), [])
def proved(I): s = P.close(I, b'\0'); assert P.verify(I, b'\0', s); return len(s)
def longest(name, L, charge=0):
    v = [(proved(I) - charge, m) for m, I in L]; print(name, 'lists', len(v), 'least', *min(v), 'most', *max(v), flush=True)

print('stage', 1 + (stage == 'M'), 'capacities', caps, 'tables', len({len(c.tab.R) for c in groups.values()}), 'classes of head', len(heads) * (stage == 'M'))
limit = math.ceil(2**21 / (1536 + 2 * high)) - 1
longest('P5, %d groups:' % limit, mixes(limit))
longest('P7, lane of 48 groups:', mixes(48))
if stage == 'M':
    tops = []                                  # of one slot and of four, under shared roots of every depth, at both capacities
    for ty in 3, 2:
        for part in [r for r in R if ix(r.f.l) <= low], [r for r in R if ix(r.f.l) > low]:
            for batch in 1, 4, 16, None:
                o = merge(W.F, join(part), levels=1, ty=ty, batch=batch); t = o.tops[0]; tops.append((2, derive(P, t, o.ct(W.F), set())[0], t.body))
    longest('P5, 13 tops on 1,408 groups:', [('', tops[-13:] + take(1, heads, 1408))])
    for name, T, n in ('1 top', tops[-1:], 32), ('16 tops', tops, 32), ('16 four-slot tops', 2 * tops[8:], 32), ('16 four-slot tops', 2 * tops[8:], 1408):
        longest('P7, the lane and %s on %d groups, less 256 a top and 8 a group:' % (name, n),
                [(m, T + take(1, heads, n) + I) for m, I in mixes(48)], 256 * len(T) + 8 * n)
