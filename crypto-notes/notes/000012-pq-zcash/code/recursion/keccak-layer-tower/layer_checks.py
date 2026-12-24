#!/usr/bin/env python3
# Checks of the layer lemmas and counts for the 13,093-byte proof (exact arithmetic where possible).
import itertools, random
from functools import reduce
from math import comb, log2, ceil
from fractions import Fraction as Fr
# chi inverse and operand covers
for a in itertools.product((0,1),repeat=5):
    b=[a[i]^((1^a[(i+1)%5])&a[(i+2)%5]) for i in range(5)]
    assert all(a[i]==b[i]^((1^b[(i+1)%5])&(b[(i+2)%5]^((1^b[(i+3)%5])&b[(i+4)%5]))) for i in range(5))
mon=set()
for i in range(5):
    j=lambda t:(i+t)%5
    mon|={frozenset(m) for m in ([j(1),j(2)],[j(1),j(4)],[j(3),j(4)],[j(1),j(3),j(4)])}
need=set()
for m in mon:
    r=m-{4} if 4 in m else m-{3} if 3 in m else m
    if len(r)==2: need.add(tuple(sorted(r)))
print('depth-1 products',sorted(need)); assert all(0 in p or 1 in p for p in need)
# Frobenius halving, exhaustive over challenges, s=5,6
def field(s,m):
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            b>>=1;a<<=1
            if a>>s:a^=m
        return r
    def fr(a,t):
        for _ in range(t%s):a=mul(a,a)
        return a
    tr=lambda a:reduce(lambda x,t:x^fr(a,t),range(s),0)
    du=[next(c for c in range(1<<s) if all(tr(mul(c,1<<j))==(i==j) for j in range(s))) for i in range(s)]
    return mul,fr,du
random.seed(1)
for s,m,hs in ((5,0b100101,(3,2,1)),(5,0b100101,(2,1)),(6,0b1000011,(2,1))):
    mul,fr,du=field(s,m); worst=0; E=range(1<<s)
    MUL=[[mul(a,b) for b in E] for a in E]; FR=[[fr(a,t) for a in E] for t in range(s)]
    for _ in range(10):
        n,N=2,4; x=[1]+[random.getrandbits(1) for _ in range(N-1)]; Y=[random.getrandbits(s) for _ in range(n)]
        A=[[[random.getrandbits(s) for _ in range(N)] for _ in range(s)] for _ in range(n)]
        # a map phi is stored as its values on the coefficients A[u][i][c] with x[c]=1
        on=[(u,i,c) for u in range(n) for i in range(s) for c in range(N) if x[c]]
        wt=[MUL[MUL[Y[u]][du[i]]] for u,i,c in on]
        def side(ph):  # sum of Fr^t Z(phi_t)
            r=0
            for t,p in enumerate(ph):
                z=0
                for w,y in zip(wt,p): z^=w[y]
                r^=FR[t][z]
            return r
        def step(ph,v,h,msg,chal):  # the verifier's update in Lemma 2(2), to h maps
            new=ph[:h]
            for j,(e,c) in enumerate(zip(msg,chal),1):
                v^=FR[j*h][e]^MUL[c][e]
                for t,p in enumerate(ph[j*h:j*h+h]):
                    row=MUL[FR[-t][c]]; new[t]=[y^row[z] for y,z in zip(new[t],p)]
            return new,v
        v=reduce(lambda y,z:y^z,(A[u][i][c] for u,i,c in on if Y[u]>>i&1),0)
        ph=[[FR[-t][A[u][i][c]] for u,i,c in on] for t in range(s)]
        for h in hs:
            assert side(ph)==v
            a=-(-len(ph)//h); honest=[side(ph[j*h:j*h+h]) for j in range(1,a)]
            # a false claim with random messages: count the challenges that make the new claim true
            false=v^random.randrange(1,1<<s); msg=[random.getrandbits(s) for _ in honest]; cnt=0
            for chal in itertools.product(E,repeat=a-1):
                p,w=step(ph,false,h,msg,chal); cnt+=side(p)==w
            worst=max(worst,cnt/(1<<s)**(a-2))
            ph,v=step(ph,v,h,honest,[random.getrandbits(s) for _ in honest])
        assert side(ph)==v
    print('frobenius s',s,'plan',hs,'complete; worst error * |E| =',worst)
# exact first-round error and query terms
def lg(f): return log2(f.numerator>>max(0,f.numerator.bit_length()-60))+max(0,f.numerator.bit_length()-60)-log2(f.denominator>>max(0,f.denominator.bit_length()-60))-max(0,f.denominator.bit_length()-60)
def eps1(n,k,e,s,L,r):
    Q=1<<L; t=Fr(comb(n,k+e+s),Q**(s+1))+Fr(1,Q**min(r*e,s+9))
    for j in range(1,min(r-1,s//e)+1):
        for w in range(s-j*e+1): t+=Fr(comb(n,k-1+(j+1)*min(w+1,e)+w),Q**(j*e+w))
    return lg(t)
g=lambda x:x+128+log2(16/15)  # bits ground in the last round for error (15/16) 2^-128
qh,qp,qs=8*log2(2059/8)-70*log2(5),log2(comb(487,6))-log2(comb(1<<25,6)),log2(comb(502,6))-log2(comb(1<<25,6))
print('hidden 2^23: eps1',eps1(12500000,800,260,461,48,440),'query',qh,'g',g(qh))
print('last plain: eps1',eps1(1<<25,175,71,139,50,159),'query',qp,'g',g(qp))
print('last sorted: eps1',eps1(1<<26,175,78,154,50,159),'query',qs,'g',g(qs))
# rewinding bound from collision resistance for the hidden layer
k,s0,a,q,n=800,461,2059,8,12500000; th,B=16,4; a2=4*a; e2=a2//3; assert a2>=max(a+1+e2,k+2*s0+2*e2)
p=Fr(th,(th-1)*B); tail=sum(comb(a2,i)*p.numerator**i*(p.denominator-p.numerator)**(a2-i) for i in range(e2+1,a2+1)); print('a2,e2',a2,e2,'tail',lg(Fr(tail,p.denominator**a2)))
S=log2((1.25*n+1)/2**15+10/2**8); gR=g(qh); print('log sum n_i 2^-g_i',S,'theta gamma 2^-gR',log2(th)+q*log2(a2/q)-70*log2(5)-gR)
print('error 1/2 with Adv(T) = T^2/2^256 at',(127.5-1-S/2-log2(B)-1)/1.5,' with Adv(T) = T/2^127 at',(127-2-S)/2-log2(B)-1,' extractor time 2^127 at',(127-log2(4*a2)+gR)/2)
# byte and call counts of the 13,093-byte proof
nb=lambda bits,tag:((bits+7)//8+tag)//168+1
print('calls: cap',nb(256*8,1),'leaf',8*nb(440*24,1),'z',nb(2*(800+260-1)*24,2),"z'",nb(1599*24,2),'msg',[nb(c*120,2) for c in (11,9,22,22,32,32,11,10)])
hid=256+8*1320+70*160+2*1059*3+1599*3+15*(11+9+22+22+32+32+11+10); print('hidden bytes absorbed',hid,'as a clear proof (4 siblings per node, no cap)',8*1320+70*128+2*(1059-8)*3+(1599-8-5)*3+15*(149+2))
for s in (106,107):
    f=p_=t=0
    for d in range(1,9):
        m=ceil(64*217*2*(15+(15 if d&1 else 25))/s); f+=7
        while m>5: m=(m+1)//2;p_+=2
        t+=m
    print('s',s,'elements',f,p_,t,'bytes',f*s/8,p_*s/8,t*s/8)
print('cols',6*159*25/8,'z',2*(175+78-1-6)*25/8,"z'",(349-6-5)*25/8,'step 5',8*125/8)
