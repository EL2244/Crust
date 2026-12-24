# Irreducible trinomials for the test coin; first-round error, query grinding and calls of 4-ary state-leaf shapes.
from math import *
lc=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2)
nb=lambda L:(L+1)//168+1
def last(a,t,sz):
    q,r=divmod(a,t); return -(r*log2((q+1)/sz)+(t-r)*log2(q/sz))
def irr(p,n):
    def mm(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a>>n&1:a^=p
        return r
    def g(a,b):
        while b:
            while a and a.bit_length()>=b.bit_length():a^=b<<(a.bit_length()-b.bit_length())
            a,b=b,a
        return a
    x=2
    for i in range(1,n//2+1):
        x=mm(x,x)
        if g(p,x^2)!=1:return False
    return True
print([(n,[k for k in range(1,n) if irr(1<<n|1<<k|1,n)][:2]) for n in range(5,24,2)])
NC=43
for SR in(12,24):
 for t,dep,l in((16,5,9),(15,5,9),(17,5,9),(13,6,11),(12,6,11),(13,6,9),(14,6,9),(15,6,9)):
  sz=4**dep;M=t*sz;D=108+t;NS=(NC*SR+NC+10+152+7)//8;n2=-(-NS//l);W=8*NS+8*l
  for g1 in(0,16):
   for s in range(200):
    e=128*l-log2(n2)-lc(M,D+1)+(lc(D-1+s,D) if s else 0)+g1
    if e>=128:break
   c=[t*(nb(32+2*W)+dep)+nb(px+32*t)+nb(px+l*D*16+8)+nb(px+(NC*SR+1)*16+8)+nb(px+19*D*16+8) for px in(0,32)]
   print(NC,SR,(t,dep,l),'g1',g1,'s',s,'e1',round(e,1),'g4>=',round(128-last(D-1+s,t,sz),2),'calls',c,'MiB',M*2*W>>20)
