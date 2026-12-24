# Steps, calls and look-ups of each shape; the maximum of the pair form Phi on the class graph; bad coins a round on a small field.
# Shapes: Z hiding, S closing, W and D wide: (rounds, [(depth, strata)], long messages in words, list size, log blocks).
import math,random,itertools,numpy as np
S={'Z':(67,[(13,48),(13,16)],[189,192,598,544],979,12),'S':(61,[(14,36),(14,14)],[189,192,609,544],223,11),'W':(94,[(11,237),(10,91),(9,32)],[2295,192,1058,1056],197,17),'D':(83,[(12,63),(11,21)],[2295,192,739,736],793,14)}
for k,(r,L,long,J,b) in S.items():
  st=r+1+sum(-(-x//124)-1 for x in long);kk=st+sum(t*d+1 for d,t in L)+2
  print(k,'steps',st,'k',kk,'lookups 2^%.2f'%math.log2(sum(2*t*2**d for d,t in L)),'alpha bits %.1f'%(192-math.log2(12*J)),'pair bits %.1f'%(192-math.log2((255 if b>12 else 1)*J*(J-1)/2)),'record room MB %.2f'%(72*2**(b+2)/1e6),'tails',[4+(x-1)%124+1 for x in long])
print('states a fold step',[sum(1 for c in range(64) if 8*c//124==s) for s in range(6)],'straddled',sum(8*c//124!=(8*c+3)//124 for c in range(64)),'id apart from state',sum(8*c//124!=(8*c+4)//124 for c in range(64)))
np.random.seed(1)
def mx(A,n=300):
  best=0
  for _ in range(n):
    x=np.random.dirichlet(np.ones(len(A))*.3)
    for _ in range(400):x=x*(A@x);x/=x.sum()
    best=max(best,x@A@x/2)
  return round(float(best),4)
def graph(L,rs,ns):
  N=['s%d'%i for i in range(1,ns+1)]+['r%d'%l for l in range(len(L))]+['h%d'%i for i in range(L[0][0])];I={a:i for i,a in enumerate(N)};A=np.eye(len(N))
  def j(a,b,w):A[I[a],I[b]]+=w;A[I[b],I[a]]+=w
  for i in range(2,ns+1):j('s%d'%i,'s%d'%(i-1),1)
  for i in range(1,L[0][0]):j('h%d'%i,'h%d'%(i-1),2)
  for l,(d,t) in enumerate(L):j('s%d'%rs[l],'r%d'%l,1);j('r%d'%l,'h%d'%(d-1),t);j('s%d'%rs[l],'h%d'%(d-1),t)
  return A
print('Phi W',mx(graph(S['W'][1],[2,6,10],12)),238/4,'Z',mx(graph(S['Z'][1],[2,6],8)),49/4)
A=np.eye(12)
for i in range(5):A[i,i+1]=A[i+1,i]=1
A[:6,6:10]=16;A[6:10,:6]=16;A[0,10:]=1;A[10:,0]=1
print('Phi fold',mx(A),17/4)
phi=[0xa181e7d66f5ff795,0xb973d466f5c9d0ca,0x5eed70a1716ac784,0x461f4311ebfce0da]
from functools import reduce
print('phi independent',all(reduce(lambda a,b:a^b,c) for n in range(1,5) for c in itertools.combinations(phi,n)),'sum',reduce(lambda a,b:a^b,phi))
# GF(16), exhaustive: two tables under one cap are told apart by the plane sums. u=(e,n in 2,delta in 2 nodes), j one bit, zone term. Most bad coins a round over all nonzero bit tables
def mul(a,b):
  r=0
  for i in range(4):
    if b>>i&1:r^=a<<i
  for i in(6,5,4):
    if r>>i&1:r^=19<<(i-4)
  return r
T=[[mul(a,b) for b in range(16)] for a in range(16)]
fo=lambda t,y:tuple(a^T[y][a^b] for a,b in zip(t[::2],t[1::2]))
def worst(ph):
  w=[0]*4;dead=0;seen=set()
  for m in range(1,2**16):
    t=tuple((ph[0] if m>>2*i&1 else 0)^(ph[1] if m>>2*i+1&1 else 0) for i in range(8))
    if not any(t):dead+=1
    else:seen.add(t)
  for r in range(3):
    nx=set()
    for t in seen:
      f=[fo(t,y) for y in range(16)];w[r]=max(w[r],sum(not any(x) for x in f));nx|={x for x in f if any(x)}
    seen=nx
  w[3]=max(sum(a[0]^T[l][B]==0 for l in range(16)) for a in seen for B in range(16));return w,dead
print('plane sums: bad coins a round, dead tables: phi independent',worst((6,7)),'dependent',worst((1,1)))
# public rows: defects merged by alpha^0..12 have at most 12 roots over GF(16); a repeated power cancels at every coin
pw=lambda a,n:reduce(lambda x,_:T[x][a],range(n),1)
def rts(E,ex):return sum(reduce(lambda a,b:a^b,(T[e][pw(a,n)] for e,n in zip(E,ex)))==0 for a in range(16))
random.seed(1);print('merge: max roots',max(rts([random.randrange(16) for _ in range(12)]+[1],range(13)) for _ in range(4000)),'one power used twice',rts([1,1],[9,9]))
