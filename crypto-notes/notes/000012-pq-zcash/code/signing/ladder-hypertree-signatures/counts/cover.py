"""Cover bounds, ladder counts, barrier figures and bound constants. Needs ./moments (see moments.cpp)."""
import math, itertools, subprocess, numpy as np
from fractions import Fraction as Fr
from collections import defaultdict
from math import comb, log2, lgamma, log
from functools import cache
@cache
def automaton(w,a=4):
    # state: sorted tuple of (rho,rho'); None=-1 ; 0 current ; k = entering, k positions left incl. this one
    ids={};order=[];E=[]
    def gid(s):
        s=tuple(sorted(s))
        if s not in ids: ids[s]=len(order);order.append(s)
        return ids[s]
    s1=gid([(0,0)]);s2=gid([(0,-1),(-1,0)])
    def intro(s,j):
        yield s,0,0
        for k,v in enumerate(s):
            if v[j]<0:
                t=list(s);x=list(v);x[j]=w;t[k]=tuple(x);yield t,0,1
        x=[-1,-1];x[j]=w;yield list(s)+[tuple(x)],1,1
    i=0
    while i<len(order):
        s=order[i]
        for t,f0,n0 in intro(list(s),0):
            for u,f1,n1 in intro(t,1):
                hop=[any(v[j]==1 for v in u) for j in (0,1)]
                ph=Fr(0)
                for eq,pr in ((1,Fr(1,a)),(0,Fr(a-1,a))):
                    d=(0,0 if eq else 1);p=pr
                    for v in u:
                        p*=Fr(sum(all(v[j]<0 or ((c!=d[j]) if (v[j]==0 and hop[j]) else (c==d[j])) for j in (0,1)) for c in range(a)),a)
                    ph+=p
                if ph==0: continue
                nx=[tuple(-1 if (v[j]<0 or (v[j]==0 and hop[j])) else max(v[j]-1,0) for j in (0,1)) for v in u]
                nx=[v for v in nx if v!=(-1,-1)]
                E.append((i,gid(nx),f0+f1,n0+n1,ph))
        i+=1
    return order,E,s1,s2
def m2tab(w,Ls,R,a=4):
    order,E,s1,s2=automaton(w,a); n=len(order)
    src=np.array([e[0] for e in E]);dst=np.array([e[1] for e in E]);nf=np.array([e[2] for e in E]);ni=np.array([e[3] for e in E]);ph=np.array([float(e[4]) for e in E])
    sz=np.array([len(s) for s in order])[src];fin=np.array([all(max(v)<=0 for v in s) for s in order])
    out={L:{} for L in Ls}
    for r in range(1,R+1):
        wt=ph*np.where(nf>=1,np.maximum(r-sz,0),1)*np.where(nf>=2,np.maximum(r-sz-1,0),1)
        v=np.zeros(n);v[s1]=r;v[s2]=r*(r-1);ls=0
        for p in range(1,max(Ls)+1):
            v=np.bincount(dst,weights=v[src]*wt*((ni==0) if p==1 else 1),minlength=n);m=v.max();v/=m;ls+=log2(m)
            if p in out: out[p][r]=ls+log2(v[fin].sum())
    return out,n,len(E)
def brute(a,w,L,r):
    T=np.array(list(itertools.product(range(a),repeat=L)));n=len(T)
    C=np.zeros((n,n),int)
    eq=T[:,None,:]==T[None]
    for j in range(L): C|=eq[:,:,max(0,j-w+1):j+1].all(2).astype(int)<<j
    s1=s2=0;full=(1<<L)-1;k=0
    for t in itertools.product(range(n),repeat=r-1):
        x=C[0].copy()
        for i in t:x|=C[i]
        c=(x==full).mean();s1+=c;s2+=c*c;k+=1
    return s1/k,s2/k
def lP(r,w,L,a=4): return min(0,log2(r)-w*log2(a)+(L-w)*log2(1/a+(1-1/a)*(r-1)*a**-w))
bad=0;cnt=0
for a,w,L,r in [(2,w,L,r) for w in(1,2,3,4) for L in range(w,8) for r in(1,2,3) ]+[(2,w,L,4) for w in(1,2,3) for L in range(w,6)]+[(3,w,L,r) for w in(1,2,3) for L in range(w,5) for r in(2,3)]+[(4,w,L,r) for w in (1,2) for L in range(w,4) for r in(2,3)]+[(4,w,5,2) for w in(1,2,3,4)]:
    b1,b2=brute(a,w,L,r);m=m2tab(w,[L],r,a)[0][L][r];cnt+=1
    if log2(b2)>m+1e-9 or log2(b1)>lP(r,w,L,a)+1e-9: bad+=1;print('BAD',a,w,L,r,b1,b2,m)
print('brute cases',cnt,'bad',bad,flush=True)
Ls=[66,74,75,76,80,86,92]
t,n,ne=m2tab(4,Ls,400);print('states',n,'edges',ne)
print('m2 L75',[(r,round(t[75][r],2),round(2*lP(r,4,75),2)) for r in(1,16,24,32,40,48,56,64,80)])
def ls(x):
    m=max(x);return m+log2(sum(2**(y-m) for y in x))
def cover(L,g,H,lq,lU=30,w=4,t=t,eps0=2**-24):
    lam=2.**(lq-H)*(1+eps0);R=range(1,3000)
    lp={r:(-lam+r*log(lam)-lgamma(r+1))/log(2) for r in R}
    mu=ls([lp[r]+lP(r,w,L) for r in R]);v=ls([lp[r]+min(t[L].get(r,0),lP(r,w,L)) for r in R]);dev=(lU+v-H)/2
    return dict(single=g-mu,dev=g-dev,tot=g-min(0,ls([mu,dev])),v=v,union=g-mu-lU)
for L,g,H in[(75,8,60),(74,10,60),(66,10,61),(86,10,59),(92,10,60)]:
    for lq in(64,65,66,67): print(L,g,H,lq,{k:round(x,3) for k,x in cover(L,g,H,lq).items()},flush=True)
print('U40',cover(75,8,60,64,40))
t3=m2tab(3,[89],200)[0]
print('uncoded set, w 3',{k:round(x,3) for k,x in cover(89,8,64,64,30,3,t3).items()})
# ladders
def cl(W1,b,g):
    W=[W1]+[4*x for x in b[:-1]];acc=Fr(1,2**g)
    for x,y in zip(b,W): acc*=Fr(math.perm(y,x),y**x)
    left=[]
    for r in(1,2,3,4):
        p=Fr(1,2**g)
        for x,y in zip(b,W):
            d={x:Fr(1)}
            for _ in range(r-1):
                e=defaultdict(Fr)
                for u,q in d.items():
                    for k in range(min(x,y-u)+1): e[u+k]+=q*Fr(comb(y-u,k)*comb(u,x-k),comb(y,x))
                d=e
            p*=sum(q*math.perm(u,x) for u,q in d.items())/y**x
        left.append(round(log2(p.denominator)-log2(p.numerator),2))
    print('coded',W1,g,'v',sum(b),'secret',sum(W),'bits',g+sum(x*log2(y) for x,y in zip(b,W)),'tries',float(1/acc),left)
cl(4,[1,2]+[4]*11,2);cl(2,[1,2]+[4]*11,3);cl(4,[1]*59,10)
p=[1]
for _ in range(60): p=[sum(p[i-k] for k in(1,2,3,4) if 0<=i-k<len(p)) for i in range(len(p)+4)]
print('skip tries',2**128/sum(p[:147]))
for L,hs,lad in[(75,[10]+[5]*10,177),(74,[10,7,7]+[6]*6,147),(92,[10]+[5]*10,177)]:
    nb=sum(4**min(j,4) for j in range(L+1));N=2**60*nb;Nh=0
    for k,h in enumerate(hs):
        s=(h+1)//2;sel=sum(2**max(0,h-2*(s-j)) for j in range(s));N+=2**sum(hs[:k])*(sel+2**h*lad);Nh+=2**sum(hs[:k+1])
    print(L,nb,log2(N),log2(Nh))
# barriers
for A in(4,5,6):
    print(A,[(v,round(log2(comb(A*v,v)//((A-1)*v+1)),2)) for v in range(30,42)])
def cnt(A,v,den=1):
    d={0:1}
    for j in range(1,v+1):
        e={};s=0
        for q in range(1,2+A*(j-1)//den): s+=d.get(q-1,0);e[q]=s
        d=e
    return sum(d.values())
print('Fuss-Catalan ok',all(cnt(A,v)==comb(A*v,v)//((A-1)*v+1) for A in(2,3,4,5) for v in range(1,42)))
print('648 free bits',[(v,round(log2(cnt(648,v,128)),2)) for v in(33,34,35)])
for K,S in[(231e3,105e3),(462e3,210e3),(236e3,128e3),(472e3,256e3),(192e3,151e3)]:
    print(K,S,[(D,round(log2((K+1)/114)+(D-1)*log2((S/(D-1)+1)/114),1)) for D in range(6,13)])
for N in(177,2**13,2**17,2**18):
    v=0
    while sum(comb(N,i) for i in range(v+2))<=2**107:v+=1
    print(N,v+1)
o=subprocess.run(['./moments','4','2','300','75'],capture_output=True,text=True,check=True).stdout.split('\n')[:-1]
print('max difference to moments.cpp',max(abs(float(l.split()[1])-t[75][int(l.split()[0])]) for l in o))
c=cover(75,8,60,64);pb=2**(128-c['single']);dv=2**(128-c['dev'])
for l in(88,98):
    mu=1+2.**(59-l);e0=mu*(1+2**-8)+dv;st=2*mu+pb+dv
    print(l,'rom',e0,128-log2(e0),'Q',63-log2(e0)/2,'std',st,128-log2(st),63-log2(st)/2,'beta',60+74.2-127-l,'3beta',60+74.2-127-l+log2(3))
# the smaller constants of Sections B, E, F, H, I and J for the main set (logarithms to base 2)
acc=Fr(1,4)*Fr(12,16)*Fr(math.perm(8,4),8**4)*Fr(math.perm(16,4),16**4)**10;l2=lambda x:round(log2(x),2);lN=74.195
c40=cover(75,8,60,64,40);e30=(1+2.**-29)*(1+2**-8)+dv;e40=(1+2.**-9)*(1+2**-8)+2**(128-c40['dev'])
print('patterns',l2(4*comb(4,2)*comb(8,4)*comb(16,4)**10),'search fails, log2 of the exponent',l2(2**32*float(acc)/2),'(shared roots)',l2(2**32*2.**-10),'(ten zero bits)')
print('beta replaced, U 2^30',round(60-88+22-128+log2(e30),2),'U 2^40: eps',round(e40,4),'beta',round(80+lN-88-127,2),'replaced',round(80-88+22-128+log2(e40),2))
print('counter above 2^18: head',round(2**18*log2(1-acc),1),'digest',round(2**18*log2(1-2**-8),1),'calls per device call',l2(231005+12*2**18))
print('equal subkeys',round(60+lN-257,2),'with pid',round(60+log2(4+2**(lN-88))-257,2),'delta',round(30+lN-256/log(2),2))
print('faults: three games',round(3*(1+2.**-29)+pb+dv,4),'4 beta',round(60+lN-88-127+2,2),'prefix bits for 76 chunks',l2(77),'sessions',math.ceil(256/log2(77)),'inputs of the bottom subkey',math.ceil(18516*17/64))
print('two patterns at worst',round(2-log2(2/4*12/16*math.perm(8,4)/8**4*(math.perm(8,4)/16**4)**10),2))
print('quorums: N, t, rows per stage forced',[(N,t,t*next(v for v in range(99) if sum(comb(N,i) for i in range(v+1))>2**118/(32*t*t))) for N in(177,2**17,2**18) for t in(2,8,12,13,14,16)])
# skip ladder after two and three patterns: sampled patterns, exact count per sample
def sk2(v,N):
    np.random.seed(1);left={2:[],3:[]}
    def draw():
        while 1:
            d=np.cumsum(np.random.randint(1,5,v))
            if d[-1]<=N:return d
    for _ in range(20000):
        o=np.zeros(N+1,bool);o[draw()]=1
        for r in(2,3):
            o[draw()]=1;x=np.zeros(N+1);x[0]=1
            for i in range(v):
                y=np.zeros(N+1)
                for k in(1,2,3,4):y[k:]+=x[:-k]
                x=y*o
            left[r].append(x.sum())
    print('skip reuse',{r:128-log2(np.mean(a)) for r,a in left.items()})
sk2(60,146)
# padding: least T with Pr[all searches of a pass take more than T calls] <= 2^-20 (eleven head searches, one digest search)
def pad(ps,n=60000):
    f=np.zeros(n);f[0]=1
    for q in ps:
        g=np.zeros(n)
        for i in range(1,n): g[i]=(1-q)*g[i-1]+q*f[i-1]
        f=g
    T=int(np.argmax(f[::-1].cumsum()[::-1]<=2.**-20))-1
    print('padding',T,'mean',round(sum(1/q for q in ps)),'added',round(T-sum(1/q for q in ps)))
pad([float(Fr(1,4)*Fr(12,16)*Fr(math.perm(8,4),8**4)*Fr(math.perm(16,4),16**4)**10)]*11+[2.**-8])
# the constants of Sections E and F for the sets of Section J, at U = 2^30 and an identifier of 88 bits
def nodes(w,L,hs,lad):
    N=2**sum(hs)*sum(4**min(j,w) for j in range(L+1));Nh=0
    for k,h in enumerate(hs):
        s=(h+1)//2;N+=2**sum(hs[:k])*(sum(2**max(0,h-2*(s-j)) for j in range(s))+2**h*lad);Nh+=2**sum(hs[:k+1])
    return log2(N),log2(Nh)
def tail(g,lq,eps0): return 30-g-eps0**2*2.**lq/(2+2*eps0)/log(2)
def consts(name,w,L,g,hs,lad,lq,t,eps0=2**-24):
    c=cover(L,g,sum(hs),lq,30,w,t,eps0);D=ls([-c['dev'],tail(g,lq,eps0)]);mu=1+2.**-29;n,nh=nodes(w,L,hs,lad)
    print(name,'union',round(c['union'],2),'Delta',round(D,2),'eps',round(mu*(1+2**-8)+2**(128+D),4),'three games',round(2*mu+2**(128-c['single'])+2**(128+D),4),'beta',round(60+n-88-127,3),'N',round(n,3),'heads',round(nh,3))
for s in[('main',4,75,8,[10]+[5]*10,177,64,t),('580 calls',4,66,10,[10]+[6]*6+[5]*3,177,64,t),('454 calls',4,86,10,[12]+[8]*5+[7],177,64,t),('skip',4,74,10,[10,7,7]+[6]*6,147,64,t),('uncoded',3,89,8,[9]+[5]*11,237,64,t3)]: consts(*s)
for lq,L,hs in[(24,76,[10,7,7]),(32,80,[10,7,7,6]),(40,76,[10]+[6]*5)]: consts('2^%d messages, eps0 = 16/sqrt(q):'%lq,4,L,8,hs,177,lq,t,16/2**(lq/2))
print('last term of Delta at eps0 = 2^-24, g0 = 8 and 10',[(lq,round(tail(8,lq,2**-24),1),round(tail(10,lq,2**-24),1)) for lq in(55,56,64)],'largest L in the digest at H 60, g0 8',(256-60-8)//2)
print('adaptive corruption, 2^30 devices: per query',l2(2.22*2.**-98),'calls of F for the other keys',l2(2**30*(1024*177+341)),'quantum sum reaches 1 at',l2((2.**98/(4*2.22))**.5))
print('PRF reduction: keys',l2(2**30*231005),'per device call',l2(231005+104887),'in all at V 2^94',l2(2**30*231005+2.**94*(231005+104887)),'14 times the first terms',l2(14*2.**-226),l2(14*2.**-111))
print('faults: per session',l2(3.22*2.**(18-128)),'quantum sum reaches 1 at',l2((2.**128/(4*3.22))**.5))
print('seconds at 64 MHz with a margin of 12%: signing',round(294.9e6*1.12/64e6,2),'setup',round(574e6*1.12/64e6,2),'products in the field',1224+8*2369)
