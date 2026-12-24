# Least number K of blocks with at most 8 kB of seal per block, by wallet proof (leaf), speed, efficiency and size uplift.
# usage: least_blocks.py [case...]
# A line gives the case, transactions per block and log2 of the budget per block, then K, the seal's size (KB), the circuit,
# the delay in minutes with and without streaming (min), the witness (GBw), the data hashed (TB), the stream state and one coset in GB,
# the entry cuts that fit under the limit, the bodies, the share of work after the last arrival, the rounds, and the seal's size for 1 and for 32 blocks (K1, K32; the latter with its witness in GB).
import sys
from size_model import *
D=('depth-4','depth-8'); G=('gates','gates-deep-products'); E=log2(.75)
J=lambda c,F=D,ms=None:[b3(c,j,ms) for j in F]
# case: (error bits, end of the opening (clear or deep pin), leaves, log efficiency, size uplift)
V={'base':(128,'c',J(1466),0,1),'calls1679':(128,'c',J(1679),0,1),'base-pin':(128,'dp',J(1466),0,1),'uplift':(128,'c',J(1466),0,4/3),
 'merge':(128,'c',J(1466,D,MERGE),0,1),'merge-eff':(128,'c',J(1466,D,MERGE),E,1),'double':(128,'c',J(1466,D,84),0,1),'double-eff':(128,'c',J(1466,D,84),E,1),
 'gates':(128,'c',J(1466,G),0,1),'gates-merge':(128,'c',J(1466,G,MERGE),0,1),'gates-merge-eff':(128,'c',J(1466,G,MERGE),E,1),
 'p2':(256,'c',[kc(4528,j,cp) for j,cp in((10,1),(7,2),(5,3))],0,1)}
for m in sys.argv[1:] or V:
  lam,tl,LL,dl,up=V[m];p=mk(lam,tl)
  print(m,'ms per leaf',[round(l[3]*30e-6,1) for l in LL],'Mbit',[round(l[1]/1e6,2) for l in LL],'nu_l',[l[2] for l in LL])
  def least(n,lb,cap=8000):
      x=best(p,n,lb,LL)
      if x is None:return None
      K=max(1,int(x['B']*up/cap))
      while K<250:
          x=best(p,n*K,lb+log2(K),LL)
          if x is None:K+=1;continue
          if x['B']*up<=cap*K:return K,x
          K+=1
  for n in(10,100,1000,7500):
    for lb in(32,35,38):
      r=least(n,lb+dl);k1=best(p,n,lb+dl,LL);k32=best(p,32*n,lb+dl+5,LL)
      if r:
          K,x=r;l0=x['plan'][0]
          print(m,n,lb,'K',K,'KB',round(x['KB']*up,1),x['leaf'],'min',round((1+x['tail'])*K*1.25+2,1),round(2*K*1.25+2,1),'GBw',round(2**x['lgW']/8e9,1),'TB',x['TB'],'state',round(l0['st']),'coset',round(2**ceil(l0['lk'])*l0['r']*lam/8e9,1),'cuts',int((8000*K-x['KB']*up*1000)/(35 if lam==128 else 51)),'bodiesMB',round(K*n*342e-6,2),'tail',x['tail'],'rounds',x['rounds'],'K1',k1['KB'],'K32',k32 and (k32['KB'],round(2**k32['lgW']/8e9)),flush=True)
      else: print(m,n,lb,None,'K1',k1 and k1['KB'],flush=True)
  if m=='base': print('17.7 kB a block',[(n,)+(lambda r:(r[0],r[1]['KB']))(least(n,35,17732)) for n in(10,100,1000,7500)])
  if m in('base','merge','double','gates','gates-merge'):
    for lb in(35,38): print('grow',lb,[(K,(best(p,7500*K,lb+log2(K),LL) or {}).get('KB')) for K in(1,16,64,512)])
    print('budget',[(lb,(best(p,7500,lb,LL) or {}).get('KB')) for lb in(34.5,)])
