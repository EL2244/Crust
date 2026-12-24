# toy of the residue tail: Sigma = GF(16), D = 2; exact ranks on sampled weights a (uniform, sparse, unit, repeated)
import random
random.seed(5)
def mul(a,b):
  r=0
  while b:
    if b&1:r^=a
    b>>=1;a<<=1
    if a&16:a^=19
  return r
inv={a:b for a in range(1,16) for b in range(1,16) if mul(a,b)==1}
def pm(a,b):
  o=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
    for j,y in enumerate(b):o[i+j]^=mul(x,y)
  return o
def ev(p,x):
  r=0
  for c in reversed(p):r=mul(r,x)^c
  return r
def rank(M):
  M=[r[:] for r in M];k=0
  for c in range(len(M[0]) if M else 0):
    p=next((i for i in range(k,len(M)) if M[i][c]),None)
    if p is None:continue
    M[k],M[p]=M[p],M[k];v=inv[M[k][c]]
    for i in range(k+1,len(M)):
      if M[i][c]:
        f=mul(M[i][c],v);M[i]=[x^mul(f,y) for x,y in zip(M[i],M[k])]
    k+=1
  return k
irr=[[c,b,1] for b in range(16) for c in range(16) if all(ev([c,b,1],x) for x in range(16))]
for k,j,n,l in((4,2,5,3),(6,2,6,2),(6,3,6,3),(8,3,7,2),(8,2,5,3)):
  e=-(-k//j)-1;es=[min(e,k-1-(e+1)*i) for i in range(j)]
  f=[1]
  for g in random.sample(irr,k//2):f=pm(f,g)
  for sp,x0 in ((1,0),(1,e-1),(1,e)):
    d=k+l-1+sp;leak=0;ent=99;tested=[0,0,99]
    for it in range(120):
      mode=it%4
      a=[[random.randrange(16) if mode==0 else random.randrange(2)*random.randrange(2) if mode==1 else 0 for _ in range(k)] for _ in range(n)]
      if mode==2:
        for i in range(j):a[i][(e+1)*i+es[i]]=1
      if mode==3:
        for r in range(n):a[r]=a[0] if r else [random.randrange(16) for _ in range(k)]
      J=random.sample(range(16),l+1);p=J.pop()
      def view(r,P):  # tops of the W_i, values on J | value at p, for a change P of row r
        v=[]
        for i in range(j):
          w=pm(a[r][(e+1)*i:(e+1)*i+es[i]+1],P+[0]*(d+1-len(P)));v+=w[d+1+x0:d+1+es[i]]
        for s in range(n):v+=[ev(P,x) if s==r else 0 for x in J]
        return v,[ev(P,p) if s==r else 0 for s in range(n)]
      Rn=[view(r,[0]*t+f) for r in range(n) for t in range(l+sp)];Dt=[view(r,[0]*t+[1]) for r in range(n) for t in range(k)]
      r0=rank([x[0] for x in Rn]);lk=rank([x[0] for x in Rn+Dt])-r0;en=rank([x[0]+x[1] for x in Rn])-r0
      leak=max(leak,lk);ent=min(ent,en)
      if r0==n*l+k-j:tested=[tested[0]+1,max(tested[1],lk),min(tested[2],en)]
    jj=sum(x-x0==1 for x in es)
    print('k',k,'j',j,'rows',n,'e',e,'sp',sp,'max leak',leak,'min entropy',ent,'claim',(n-jj if x0>=e-1 else None),'d-d0',x0,'full-rank runs,leak,entropy',tested,'n-k+j',n-k+j)
