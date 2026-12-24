# price of the mask degree: T d = d0 (rank test), A d = d0+e-1, B d = d0+e
from math import log2,comb,ceil
def row(nm,els,msgs,N,k,l,j,r,opt):
  e=-(-k//j)-1;es=[min(e,k-1-(e+1)*i) for i in range(j)];n=-(-els//(k//8));d0=k+l;d=d0+{'T':0,'A':e-1,'B':e}[opt];nc=n+j
  W=sum(max(d,d0+x)+1 for x in es)-8
  if r:th=max(d+1+2*r,d+e+r);G=(r+1)*(128-log2((r+1)*nc))-log2(comb(N,d+2+2*r));Rb=16*(d+r+1);eta=8
  else:th=d+e;eta=ceil((128-10+log2(comb(N,d+2)))/16);G=16*eta-log2(comb(N,d+2));Rb=2*eta*(d+1)
  J=log2(comb(N,l)/comb(th,l));ent=16*{'T':n-k+j,'A':n-sum(x==e for x in es),'B':n}[opt]
  print(nm,'N',N,'k',k,'l',l,'j',j,'r',r,opt,'rows',n,'d',d,'set',th,'bytes off tree',32+Rb+16*msgs+2*W+2*n*l+15,'leaf B',2*(nc+eta),'G %.1f J %.1f'%(G,J),'entropy',ent)
for r,k,j,l in((3,16,4,17),(3,16,4,18),(3,16,8,17),(3,24,6,19),(3,8,2,16),(0,8,4,15),(0,8,8,15),(0,16,8,17)):
  for o in'TAB':row('S',55,25,3584,k,l,j,r,o)
for r,k,j,l in((4,24,6,20),(4,32,8,22),(3,24,6,19),(0,16,8,17)):
  for o in'TAB':row('P5',127,28,3584,k,l,j,r,o)
