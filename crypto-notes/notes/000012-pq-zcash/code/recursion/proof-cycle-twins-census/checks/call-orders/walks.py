# Random event-free orders on random graphs with planted defects, then mutants. usage: python3 walks.py RUNS MUTANT_RUNS
from model import *
import collections
sys.setrecursionlimit(100000)
def walk(O,ob,recs,mode,ext,mut,rng,keys=('K',)):
  g=G(dict(O),mode,mut,ext,keys=keys,rng=rng);ref=G(O,mode,(),ext,keys=keys);cells=list(O)
  by=collections.defaultdict(list)
  for z in cells:by[(ref.cls(z),O[z])].append(z)
  def need(z):
    n=g.names(z) if g.cls(z) else []
    if z[0]=='cap' and 'pieces' not in g.mut:n=[(('lf',)+z[1:4],d) for d in z[4]]
    return [by[k] for k in n if by[k]]
  nd={z:need(z) for z in cells};out=[];late=rng.random();skip=set(z for z in cells if rng.random()<0.03)
  while True:
    c=[z for z in cells if z not in g.pos and z not in skip];rng.shuffle(c)
    if rng.random()<0.95:c.sort(key=lambda z:(not all(any(y in g.pos for y in a) for a in nd[z]), z[0]=='st' and z[4]==3 and rng.random()<late))
    for z in c:
      h=g.copy();h.call(z)
      if not h.ev:g=h;break
    else:break
    if rng.random()<0.05:   # interleaved validator run, marks kept
      h=g.copy();x=h.run(rng.choice(ob),recs);out.append((x,h.ev,len(h.log)-len(g.log)))
      if not h.ev:g=h
  for o in ob:
    h=g.copy();x=h.run(o,recs);out.append((x,h.ev,len(h.log)-len(g.log)))
  return out,g
def rgraph(rng):
  n=rng.randint(1,4);ac=rng.random()<0.6
  return [[rng.randrange(v+1,n) if ac else rng.randrange(n) for _ in range(rng.randint(1,2))] if (v<n-1 or not ac) and (v==0 or rng.random()<0.8) and (n>1 or not ac) else [] for v in range(n)]
DEF=[None,'hint','hist','branch','branchlie','key','root','lie','junk','twin','acc','acc','eqstate','two']
def sweep(mut,N,seed,modes=('game','hashed','committed')):
  rng=random.Random(seed);c=collections.Counter()
  for t in range(N):
    mode=rng.choice(modes);ext='msg' if mode=='committed' else rng.choice(('msg','val'))
    try:O,ob,recs=build(rng,mode,ext,rgraph(rng),rng.choice(DEF),rng.choice((0,0,0.03,0.1)))
    except StopIteration:continue
    out,g=walk(O,ob,recs,mode,ext,mut,rng)
    for x,e,n in out:
      c['runs']+=1
      if x.startswith('FAIL'):
        c['fail']+=1
        if not e:c['UNC '+mode+' '+x]+=1
      elif not e:
        c['clean '+x]+=1
        if n>7:c['too many new calls']+=1
  return dict(c)
if __name__=='__main__':
  print('base',sweep((),int(sys.argv[1]),1),flush=True)
  for m in('foldname','B3a','B3b','hdname','capname','pieces','state','histname','dup','brfirst','markstate','nobeta'):
    print(m,sweep((m,),int(sys.argv[2]),2),flush=True)
