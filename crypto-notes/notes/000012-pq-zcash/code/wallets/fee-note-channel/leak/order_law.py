# Two channels are open; the orders of two more plans are enumerated. Scripts that share one leak value and channel-note flags must give one law of views.
# usage: order_law.py SEED SCRIPTS - LAMBDA - REVEAL
import sys,itertools,collections,random,math
from term_model import *
class Perm:
  def __init__(s,ch): s.ch=ch;s.n=[]
  def shuffle(s,l):
    i=len(s.n);s.n.append(len(l));c=s.ch[i];r=[]
    while l: c,j=divmod(c,len(l));r.append(l.pop(j))
    l+=r
def run(rv,X,Z,bl,ch):
  G=Game(5,dict(loss=0));G.Ro=Perm((0,0)+ch);G.issue(1,False);G.issue(2,False)
  G.haddr(0) if rv=='host' else G.issue(1,rv=='full2')
  def pay(y,job=0):
    G.R.shuffle=lambda l:l.sort(key=lambda g:(g.v<9,(g.cm*y[3])%7)) if l and hasattr(l[0],'v') else None
    i=G.send(0,[(a,1,0) for a in y[0]],y[1],1,False,False,False,False,y[2])
    if i is not None: G.prove(i,0,1,job)
    return i
  for a in(0,1):
    pay(([a],1,0,1));G.mine([a]);G.mine([])
    for o in range(3): G.sync(o,0,None)
  s=G.st[0][-1];i=pay(X,rv=='job')
  if bl: G.st[0].append(s.cp())
  j=pay(Z)
  if i is None or j is None: return None
  if rv=='again': G.mine([]);G.mine([]);G.sync(0,0,None);G.st[0][-1].lock=[];G.prove(i,0,1,0)
  if rv=='full0': G.full(0)
  return G,G.finish()
rv=sys.argv[6];A=random.Random(int(sys.argv[1]));S=[];t=collections.Counter()
for _ in range(int(sys.argv[2])):
  y=lambda:(A.choice([[0],[1],[2],[0,2],[2,1],[]]),A.choice([1,2]),A.random()<.2,A.randrange(1,4));X,Z,bl=y(),y(),A.random()<.6;r=run(rv,X,Z,bl,(0,0))
  if not r: continue
  ns=[math.factorial(n) for n in r[0].Ro.n[2:]]
  if math.prod(ns)>150: continue
  R={ch:run(rv,X,Z,bl,ch)[1] for ch in itertools.product(*map(range,ns))};G=r[0];bs=[G.bodies[b] for b in G.seen];ws=collections.Counter(x for b in bs for p in b.pairs for x in p)
  named=[any(R[c][0]!=R[c[:i]+(0,)+c[i+1:]][0] for c in R) or any(ws[x]>1 for p in bs[2+i].pairs for x in p) for i in(0,1)]
  S.append(({L for L,_ in R.values()},tuple(named[i] and len(G.plans[2+i].act)!=G.Ro.n[2+i] for i in(0,1)),{V:c/len(R) for V,c in collections.Counter(V for _,V in R.values()).items()},repr(G.log),any(named)))
for a,b in itertools.combinations(S,2):
  if a[3]!=b[3] and a[0]&b[0]: t['flags equal' if a[1]==b[1] else 'flags differ','named' if a[4] else 'unnamed','equal' if a[2].keys()==b[2].keys() and all(abs(a[2][v]-b[2][v])<1e-9 for v in a[2]) else 'DIFFER']+=1
print(rv,len(S),sorted(t.items()))
