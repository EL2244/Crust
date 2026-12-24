# errors.py S lv l k eta s cap bound n q ncl len (from test c): errors of rounds 1 and 3 in exact integers, for agreement sizes a*; round 2 is the constant 2/2^128
import sys;from math import comb as C,log2;from fractions import Fraction as Fr
S,lv,l,k,eta,s,cap,bd,n,q,nl,_=map(int,sys.argv[1:]);N=S<<lv;d=k+l-1;lg=lambda x:log2(x.denominator)-log2(x.numerator)
def mu(a,b):
    o={}
    for(i,j),x in a.items():
        for(u,v),y in b.items():
            if i+u<=l:o[i+u,j+v]=o.get((i+u,j+v),0)+x*y
    return o
f={(0,1):1,(1,0):1}  # (leaves opened, co-path nodes) under one node
for _ in range(lv):f=mu(f,f);del f[0,2];f[0,1]=1
while S>1:f=mu(f,f);S//=2
assert sum(x for(i,j),x in f.items() if i==l)==C(N,l);ch=sum(x for(i,j),x in f.items() if i==l and j<=cap);w=[Fr(1)]+[Fr(0)]*l
for _ in range(51):w=[(w[i]*Fr(i,N) if i<l else w[i])+(w[i-1]*Fr(N-i+1,N) if i else 0) for i in range(l+1)]
p=w[l]*ch/C(N,l);print('ch share %.5f p %.5f draws %.3f short block 2^-%.1f fixed draw 2^-%.1f'%(ch/C(N,l),p,1/p,lg(1-w[l]),lg((1-p)**bd)))
for a in range(2*k+l,2*k+l+6):ea=min(Fr(C(N,d+2)),Fr(C(N,d+2)*(d+2),C(a,d+1)))/2**(16*eta);er=Fr(C(N,d+1),C(a,d+1))*Fr(n+q+nl-1,2**(128-s.bit_length()))**s;print('a*',a,'eps1 %.2f (%.2f, %.2f) eps2 127 eps3 %.2f'%(lg(ea+er),lg(ea),lg(er),lg(Fr(C(a-1,l),ch)+(1-p)**bd+Fr(1,2**128))))
