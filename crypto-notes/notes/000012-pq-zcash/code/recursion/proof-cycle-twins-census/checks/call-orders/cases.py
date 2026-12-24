# Single cases for the game on the log and both bindings
from model import *
import collections, hashlib
from walks import walk
# (a) child finished BETWEEN the parent's steps: event-free orders exist, and the object unfolds
rng=random.Random(3);c=collections.Counter()
for t in range(600):
  for mode in('game','hashed','committed'):
    O,ob,recs=build(rng,mode,'msg',[[1],[]])
    out,g=walk(O,ob,recs,mode,'msg',(),rng);zs=list(recs);x,e,_=out[-2]
    if x=='accept' and not e and all(z in g.pos for z in zs):
      s2=g.look(zs[0][:4]+(2,),zs[0][5]);c[mode,'child after parent step 2' if g.pos[zs[1]]>g.pos[s2] else 'before']+=1
print('between',dict(c))
# (b) circuits whose rows compute a FIXED hash: the judge refuses all
H=lambda q:int.from_bytes(hashlib.blake2b(repr(q).encode(),digest_size=2).digest(),'big')
c=collections.Counter()
for t in range(200):
  g=G({},'game',bits=16,rng=random.Random(t));root=H(('app',0,(),None))
  h=g.call(('hd',0,0,'K',root,ACC0));k=next(j for j in itertools.count() if H(('hd',0,0,j,root,ACC0))==h) # unbounded prover
  W=('T',0,k,root,ACC0,(),None,None,(h,root));assert all(H(q)==o for q,o in pairs(W,'game')) and sat(W,(h,0,0,None),'game')
  pc=tuple(g.call(('lf','K',0,0,j,x)) for j,x in enumerate(('ok',W,W)))
  a=g.call(('st','K',0,0,1,'K',(h,0,0,None)));b=g.call(('st','K',0,0,2,a,g.call(('cap','K',0,0,pc))));u=M(0,b%P)
  c[g.run((0,0,root,ACC0,(None,pc,u,0,0),u),{}),g.ev]+=1
print('fixed-hash rows',dict(c))
# (c) two keys, marks kept across runs: with several keys a mark must hold the key (flag 'markkey')
for mut in((),('markkey',)):
  for mode in('hashed','committed'):
    g=G({},mode,mut,keys=('K','K2'),rng=random.Random(9));recs={}
    o=prove(g,0,[],recs,'K');r1=g.run(o,recs,'K');e=g.O[list(recs)[0]]
    root=12345;h=g.call(('hd',0,0,'K2',root,ACC0));W=('T',0,'K2',root,ACC0,(),None,None,(h,root))  # false app pair
    lam=g.call(('rec','K2',0,W)) if mode=='hashed' else None
    pc=tuple(g.call(('lf','K2',0,0,j,x)) for j,x in enumerate(('ok',W,W)))
    a=g.call(('st','K2',0,0,1,'K2',(h,0,0,lam)));b=g.call(('st','K2',0,0,2,a,g.call(('cap','K2',0,0,pc))));u=M(0,b%P)
    z=('st','K2',0,0,3,b,(u,0,0));g.O[z]=e;recs[z]=W
    print('two keys',mode,mut,r1,g.run((0,0,root,ACC0,(lam,pc,u,0,0),u),recs,'K2'),'event',g.ev)
# (d) rate of B3 at the last step, one try a run; table picked by the last value among two members; uniform 8-bit outputs on the pair
c=collections.Counter();N=40000
for t in range(N):
  rng=random.Random(t);g=G({},'game',ext='val',rng=rng);root=[rng.getrandbits(8)|256 for _ in(0,1)]
  g.O[('app',3,(),('s',0))]=rng.getrandbits(8)|256;g.O[('app',3,(),('s',1))]=rng.getrandbits(8)|256
  ro=root[0];h=g.call(('hd',3,0,'K',ro,ACC0));Ws=[]
  for j in(0,1):
    l=g.call(('hl',('ok',('s',j))));a=g.call(('h1',('s',j)));e=g.call(('h2',a,l));Ws.append(('T',3,'K',ro,ACC0,(),None,(('s',j),l),(h,a,e,ro)))
  pc=tuple(g.call(('lf','K',0,0,j,x)) for j,x in enumerate(('ok',Ws[0],Ws[1])))
  a=g.call(('st','K',0,0,1,'K',(h,3,0,None)));b=g.call(('st','K',0,0,2,a,g.call(('cap','K',0,0,pc))));u=M(3,b%P)
  x=g.run((3,0,ro,ACC0,(None,pc,u,0,0),u),{});c[x,g.ev]+=1
print('B3 rate one node',dict(c),'expected',N/256)
# (e) two mutants on graphs built for them
for mut,df,gr in((('hdname',),'hint',[[1],[]]),((),'hint',[[1],[]]),(('markstate',),'eqstate',[[1,2],[3],[],[]]),((),'eqstate',[[1,2],[3],[],[]])):
  rng=random.Random(4);c=collections.Counter()
  for t in range(1500):
    mode=rng.choice(('game','hashed','committed'));O,ob,recs=build(rng,mode,'msg',gr,df)
    for x,e,n in walk(O,ob,recs,mode,'msg',mut,rng)[0]:
      c['fail']+=x.startswith('FAIL');c['uncounted']+=(x.startswith('FAIL') and not e)
  print(mut,df,dict(c))
# (f) header called after the fold
for mut in((),('hdname',)):
  for mode in('game','hashed','committed'):
    res=[]
    for sd in range(40):
      O,ob,recs=build(random.Random(sd),mode,'msg',[[1],[]],'hint')
      if ob[1][5]==M(ob[1][0],list(recs)[1][5]%P):continue
      g=G(O,mode,mut);hd=('hd',ob[1][0],0,'K',ob[1][2],ob[1][3])
      rk={'hl':0,'h1':0,'h2':1,'app':0,'lf':0,'rec':0,'cap':1,'fo':6,'hd':7}
      key=lambda z:(2+z[4]-1+(10 if z[3]==1 else 0)) if z[0]=='st' else rk[z[0]]
      for z in sorted(O,key=key):g.call(z)
      res.append((g.run(ob[0],recs),g.ev))
    print(mut,mode,{k:res.count(k) for k in set(res)})
# (g) an extractor that reads a word sent after the last step: one node, two tables, no event
g=G({},'game',rng=random.Random(2));Ws=[];ro=g.call(('app',3,(),('s',0)));h=g.call(('hd',3,0,'K',ro,ACC0))
for j in(0,1):
  l=g.call(('hl',('ok',('s',j))));a=g.call(('h1',('s',j)));e=g.call(('h2',a,l));Ws.append(('T',3,'K',ro,ACC0,(),None,(('s',j),l),(h,a,e,ro)))
pc=tuple(g.call(('lf','K',0,0,j,x)) for j,x in enumerate(('ok',Ws[0],Ws[1])))
a=g.call(('st','K',0,0,1,'K',(h,3,0,None)));b=g.call(('st','K',0,0,2,a,g.call(('cap','K',0,0,pc))));u=M(3,b%P)
ob=(3,0,ro,ACC0,(None,pc,u,0,0),u)
for last in(0,1):
  t=g.copy();T0=G.table
  t.table=lambda z,r,last=last,t=t:(r[4][1+last] if r and r[0]=='N' else T0(t,z,r))
  print('unhashed last word',last,'both satisfy',all(sat(W,(h,3,0,None),'game') for W in Ws),t.run(ob,{}),'event',t.ev)
# (h) Check passes any root on twin circuits; an honest merger above it is refused
g=G({},'game',rng=random.Random(3));recs={};ro=g.call(('app',0,(),None));bad=777;h=g.call(('hd',0,0,'K',bad,ACC0))
W=('T',0,'K',ro,ACC0,(),None,None,(h,ro));pc=tuple(g.call(('lf','K',0,0,j,x)) for j,x in enumerate(('ok',W,W)))
a=g.call(('st','K',0,0,1,'K',(h,0,0,None)));b=g.call(('st','K',0,0,2,a,g.call(('cap','K',0,0,pc))));u=M(0,b%P)
ch=(0,0,bad,ACC0,(None,pc,u,0,0),u);print('Check on a false root',bool(g.check(ch,'K')))
top=prove(g,1,[ch],recs,n=1);print('honest merger above it',g.run(top,recs),'event',g.ev)
