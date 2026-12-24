# Honest runs, then a search over event-free orders of calls on small graphs, complete unless it stops at its cap
from model import *
sys.setrecursionlimit(100000)
# 1. honest multi-level runs
for mode in('game','hashed','committed'):
  for ext in(('msg','val') if mode!='committed' else ('msg',)):
    g=G({},mode,ext=ext,rng=random.Random(1));recs={}
    o=prove(g,3,[],recs,n=0)
    for d in range(1,151):o=prove(g,1,[o],recs,n=d)
    for d in range(151,211):o=prove(g,2,[o,o],recs,n=d)
    q=len(g.log);x=g.run(o,recs);print('honest',mode,ext,x,'event',g.ev,'calls',q,'new',len(g.log)-q)
# 2. exhaustive orders on loops
for name,gr in(('self',[[0]]),('self2',[[0,0]])):
  for mode in('game','hashed','committed'):
    for ext in(('msg','val') if mode!='committed' else ('msg',)):
      for mut in((),('foldname',),('B3a',),('B3b',),('B3a','B3b')):
        O,ob,recs=build(random.Random(5),mode,ext,gr)
        r,w,cut=dfs(O,ob,recs,mode,ext,mut,cap=60000)
        f=sum(v for k,v in r.items() if k[0].startswith('FAIL'));u=sum(v for k,v in r.items() if k[0].startswith('FAIL') and not k[1]);a=r.get(('accept',False),0)
        print(name,mode,ext,mut,'cells',len(O),'states',sum(r.values()),'fail',f,'UNCOUNTED',u,'clean-accept',a,'cut' if cut else '',w[0] if w else '',flush=True)
# 3. two-node graphs, junk leaves left uncalled; 'cut' marks a search stopped at the cap
for name,gr in(('two',[[1],[0]]),('tail-self',[[1],[1]]),('chain',[[1],[]])):
  for mode,ext,mut in(('game','val',()),('committed','msg',()),('game','val',('foldname',)),('game','val',('B3a',))):
    O,ob,recs=build(random.Random(5),mode,ext,gr)
    O={z:v for z,v in O.items() if not(z[0]=='lf' and z[5][0]=='J')}
    r,w,cut=dfs(O,ob,recs,mode,ext,mut,cap=140000)
    f=sum(v for k,v in r.items() if k[0].startswith('FAIL'));u=sum(v for k,v in r.items() if k[0].startswith('FAIL') and not k[1]);a=r.get(('accept',False),0)
    print(name,mode,ext,mut,'cells',len(O),'states',sum(r.values()),'fail',f,'UNCOUNTED',u,'clean-accept',a,'cut' if cut else 'full',w[0] if w else '',flush=True)
