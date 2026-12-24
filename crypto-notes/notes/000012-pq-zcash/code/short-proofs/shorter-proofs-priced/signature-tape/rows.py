# rows.py: word model of the tape rows (16 nets) on a random function: (1) every slot true for all marks; (2) words that greedy refuses and the rows take; (3) floor for any placement
import random,hashlib,itertools,sys
from functools import lru_cache
from math import log2
R=random.Random(1);tab={}
def Fn(a,s,x):
    if (a,s,x) not in tab: tab[a,s,x]=R.getrandbits(64)
    return tab[a,s,x]
def chain(w,a,d):
    for s in range(d,15): w=Fn(a,s,w)
    return w
G=lambda p:[int(s>=p) for s in range(16)];e=lambda g:[g[s]^(g[s-1] if s else 0) for s in range(16)]
def X(l):
    r=0
    for v in l:r^=v
    return r
def strip(p1,p2,p3,n1,wA,wB,aA,aB,aC,Om):   # the equations of a strip on bits; returns dA,dB,endC,endA,x15 or None
    G1,G2,G3,N=G(p1),G(p2),G(p3),G(n1)
    if any(b&~a for a,b in zip(G1+G2+N,G2+G3+G3)): return None
    e1,e2,e3,en=e(G1),e(G2),e(G3),e(N);z=[a&b for a,b in zip(e1,e2)]
    H=lambda E,s:X((15-p+s)*E[p] for p in range(s,16));HB=lambda s:X((s-p)*en[p] for p in range(s+1))
    dA=H(e2,p1);dB=HB(p3);O=[Om]
    for s in range(16):
        x=(e1[s]^z[s])*wA^e3[s]*wB^(1^e1[s]^z[s]^e3[s])*O[s]
        if s<15: O.append(Fn((1^G1[s])*aC^(G1[s]^G3[s])*aA^G3[s]*aB,H(e1,s)^G1[s]*(H(e1,s)^H(e2,s))^G3[s]*(H(e2,s)^HB(s)),x))
    return dA,dB,X(e1[s]*O[s] for s in range(16)),X((e2[s]^z[s])*O[s] for s in range(16))^X(z)*wA,x
n=bad=0
for p in itertools.product(range(16),repeat=4):
    w=[R.getrandbits(64) for _ in range(10)];o=strip(*p,*w[:6])
    if not o: continue
    a=R.randint(p[3],15);b=R.randint(a,15);o2=strip(p[3],a,b,R.randint(0,b),*w[6:10],w[3],o[4]);n+=1;bad+=o[3]!=chain(w[0],w[2],o[0]) or o2[2]!=chain(w[1],w[3],o[1]);tab.clear()
print('marks',n,'false slots',bad)
lo=lambda i:max(0,31*((i+42)//50-1));hi=lambda i:496 if (i+42)//50>=15 else 31*((i+42)//50)+30
def greedy(D):
    q=u=p=0
    for i,d in enumerate(D):
        if q<lo(i): q,u,p=lo(i),0,0
        if q>hi(i): return 0
        if not u and p<=d: u,p=1,p+15-d
        else: q,u,p=q+1,0,max(p,d)-d
    return 1
def best(ds,ns,p):   # place all of ds, any order, in ns strips from carry p: least carry, plan
    @lru_cache(None)
    def f(ms,k,p):
        if k==0: return None if ms else (p,())
        if len(ms)>2*k: return None
        o=None
        for a in set(ms)|{None}:
            if a is not None and a<p: continue
            m1=list(ms)
            if a is not None:m1.remove(a)
            p2=p+(15-a if a is not None else 0)
            for b in set(m1)|{None}:
                m2=list(m1)
                if b is not None:m2.remove(b)
                r=f(tuple(m2),k-1,0 if b is None else max(p2,b)-b)
                if r and (not o or r[0]<o[0]): o=(r[0],((a,b),)+r[1])
        return o
    return f(tuple(sorted(ds)),ns,p)
def place(D):
    i=p=0;S={}
    for g in range(16):
        for c in range(8):
            q=31*g+4*c;ns=4 if c<7 or g==15 else 3;k=2*ns
            while True:
                I=[j for j in range(i,min(i+k,770))]
                r=best([D[j] for j in I],ns,p) if all(lo(j)<=q<=hi(j) for j in I) else None
                if r: break
                k-=1
            i+=len(I);p=r[0]
            for t,ab in enumerate(r[1]):
                for b,d in enumerate(ab):
                    if d is not None: j=next(j for j in I if D[j]==d);I.remove(j);S[q+t,b]=j
    return S if i==770 else None
def rows(D,S):   # fill marks, run the equations and both crossbars
    w=[R.getrandbits(64) for _ in D];A=lambda j:(j+1)<<8;p1=0;aC=Om=0;sl={};prev=None
    for q in range(498):
        a,b=S.get((q,0)),S.get((q,1));dA,dB=(15 if j is None else D[j] for j in(a,b));p2=p1+15-dA;p3=max(p2,dB);wa,wb=(0 if j is None else w[j] for j in(a,b));aA,aB=(0 if j is None else A(j) for j in(a,b))
        o=strip(p1,p2,p3,p3-dB,wa,wb,aA,aB,aC,Om);assert o and o[:2]==(dA,dB);sl[q,0]=(wa,o[3],aA|dA<<1|1)
        if prev: sl[q-1,1]=(prev[0],o[2],prev[1])
        prev=(wb,aB|dB<<1|1);p1,aC,Om=p3-dB,aB,o[4]
    s1,s2={},{}
    for (q,b),j in S.items():
        g=min(q//31,15);u=2*(q-31*g)+b;o=j+42-50*g;assert 0<=o<128 and g in((j+42)//50-1,(j+42)//50) and (g,u//8,o%8) not in s1;s1[g,u//8,o%8]=(q,b);s2[g,o]=u//8
    for j,d in enumerate(D):
        t=[sl[s1[g,s2[g,j+42-50*g],(j+42-50*g)%8]] for g in((j+42)//50-1,(j+42)//50) if (g,j+42-50*g) in s2];assert t==[(w[j],chain(w[j],A(j),d),A(j)|d<<1|1)]
    tab.clear();return 1
def word(th):
    D=[]
    for l in range(22):
        x=R.choices(range(16),[th**d for d in range(16)],k=32);c=480-sum(x);D+=x+[c>>8,c>>4&15,c&15]
    return D
for th in(.93,.92,.91):
    m=ok=tr=0
    while m<12 and tr<4000:
        tr+=1;D=word(th)
        if greedy(D): continue
        m+=1;S=place(D);ok+=bool(S) and rows(D,S)
    print('tilt',th,'tries',tr,'greedy misfits',m,'rows met by another order',ok,flush=True)
import numpy as np
def law(i0):   # steps of chains i0..769
    l,w=divmod(i0,35);u=np.ones(16)/16;one=lambda k:np.array([1.]) if k==0 else np.convolve(one(k-1),u)
    cs=lambda c,w:sum(15-(c>>4*(34-j)&15) for j in range(max(w,32),35))
    def lay(w):
        a,b=one(min(w,32)),one(32-min(w,32));o=np.zeros(526)
        for x,px in enumerate(a):
            for y,py in enumerate(b): o[y+cs(x+y,w)]+=px*py
        return o
    r=lay(w);f=lay(0)
    for _ in range(21-l): r=np.convolve(r,f)
    return r
print('floor for any fill',[(n,round(log2(max(1e-300,law(max(0,50*n-42))[15*(498-31*max(0,n-1))+1:].sum())),1)) for n in range(0,15,2)])
mu=2**-67.888;print('keys with p>1/2',log2(70*(5*mu)**4))
