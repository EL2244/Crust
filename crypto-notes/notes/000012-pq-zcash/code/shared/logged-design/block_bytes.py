# Byte model of a block of the logged design (header left out).
# Mean seal bytes = expected openings + fixed words fitted by least squares to measured seal lengths; bundles and logs from the formats.
import os,numpy as np
from functools import lru_cache
from math import ceil,log2
lg=lambda n:max(0,ceil(log2(n)-1e-12))
HERE=os.path.dirname(os.path.abspath(__file__))
ENT=[]   # seal shapes: sites, two header words, the number of levels, then 16 words a level
for l in open(HERE+'/seal_shapes.txt'):
    w=list(map(int,l.split(','))); ENT.append((w[0],w[1],w[2],[w[4+16*i:20+16*i] for i in range(w[3])]))
def sib(N,t):
    s=0;h=0
    while N>2**h:
        c=2**h/N; W=ceil(N/2**h); s+=(W//2)*2*((1-c)**t-max(0,1-2*c)**t); h+=1
    return s
def feat(e):
    J,P,g,L=e; o=0
    for i,(w,nco,t,gq,gf,np_,t3,_,lk,lm,H,gz,gg,a,A,r) in enumerate(L):
        N=nco<<lk; o+=16*w*t+32*sib(N,t)
    la=L[-1]; k=la[10]<<la[9]
    return o,[lg(J),k,la[5],la[15],len(L)-1,sum(y[5]*lg(y[0]) for y in L[:-1]),sum(y[9] for y in L),sum(y[10] for y in L),sum(y[2] for y in L[:-1]),sum(lg(y[0]) for y in L)]
ent=lambda s:next((e for e in ENT if e[0]>=s),None)
CP={'M':1769,'Q':1819}   # hash calls of a full item, by stage
def kind(k,q,n,tops,p=0):   # full items ('pair'), or heads under one-slot or four-slot tops; returns sites and features
    if k=='pair': c=CP[q]; return (n*c if n<3 else n*-(-c//64)*64),[n==1,n==2,n>2,(n>2)*lg(n),0,0,0,q=='Q']
    return tops*(953 if k=='one' else 1901)+n*(11+2*p),[0,0,0,0,k=='one',k=='four',lg(tops),0]
X=[];Y=[];SEALS=[]
for l in open(HERE+'/seal_lengths.txt'):   # kind, stage (M: 2, Q: 1), parity, payments, tops, measured bytes, 1 if the seal verified
    w=l.split(); s,u=kind(w[0],w[1],int(w[3]),int(w[4]),int(w[2])); o,v=feat(ent(s)); X.append(u+v); Y.append(int(w[5])-o); SEALS.append((w[0],w[1],int(w[3]),int(w[4]),int(w[2]),int(w[5])))
X=np.array(X,float); co=np.linalg.lstsq(X,np.array(Y),rcond=None)[0]
_c={}
def size(s,u):
    e=ent(s)
    if e is None: return 1e9
    if e[0] not in _c: o,v=feat(e); _c[e[0]]=o+float(np.dot(co[8:],v))
    return _c[e[0]]+float(np.dot(co[:8],u))
PI=4607/32768; U=1/(np.e-1)+1-6
N4=20+sum(b+U for b in(10,20,14,14,14,9,18,17))/8; N1=20+sum(b+U for b in(10,19,14,14,17,20))/8
form=lambda n,ap=180,Rs=2,p=PI:(9 if n<5 else 11)+32*ceil(n/2)+n*(95+32*p)+7+420*ceil(n/16)+ap*min(ceil(n/2),Rs)
pi=lambda w:w-(-w//32); cl=lambda d:0 if d<1 else 2 if d<3 else 4 if d<5 else 8
def mg(T,lv=99,bt=256):      # merge a list of (weight, depth or None); returns tops, nodes, batches
    nd=nb=0
    while lv and len(T)>1:
        lv-=1; G=[[]]
        for t in T:
            if len(G[-1])==4 or sum(y[0] for y in G[-1])+t[0]>16384: G.append([])
            G[-1].append(t)
        k=sum(len(g)>1 for g in G)
        if not k: break
        T=[];j=0
        for g in G:
            if len(g)<2: T+=g
            else: T.append((pi(sum(y[0] for y in g)),lg(min(bt,k-j//bt*bt)))); j+=1
        nd+=k; nb+=ceil(k/bt)
    return T,nd,nb
@lru_cache(None)
def own(m,lv): return mg([(8,None)]*m,lv)
@lru_cache(None)
def tree(n,mu):
    if mu=='all': return mg([(8,None)]*n)
    if mu=='solo': return mg([(8,None)]*n,bt=1)
    lv=1 if mu<0 else 99; mu=abs(mu); T=[];a=b=0
    for i in range(0,n,mu): x=own(min(mu,n-i),lv); T+=x[0];a+=x[1];b+=x[2]
    x=mg(T); return x[0],a+x[1],b+x[2]
# N stage 2, Q stage 1 (256 epochs unless named), W signature checked inside the group proof; c calls of a full item, h of a head, t4, t1 of a top, f bundle bytes
S={'N':dict(c=1769,h=11,f=847,t4=1901,t1=953,q=0),'Q':dict(c=1819,f=847,q=1),'W':dict(c=1536,h=89,f=667,t4=1901,t1=953,q=0),
   'N128':dict(c=1558,h=11,f=847,t4=1901,t1=953,q=0),'N512':dict(c=2232,h=11,f=847,t4=2005,t1=985,q=0),'Q128':dict(c=1568,f=847,q=1),'Q512':dict(c=2242,f=847,q=1)}
def lst(n,s): c=s['c']; return 5+size(n*c if n<3 else n*-(-c//64)*64,[n==1,n==2,n>2,(n>2)*lg(n),0,0,0,s['q']])
def direct(n,s):
    cap=2**21//(-(-s['c']//64)*64); k=ceil(n/cap); return 5+min(n//cap*lst(cap,s)+(lst(n%cap,s) if n%cap else 0),k*lst(ceil(n/k),s))
def merged(n,s,mu,top='min',p=None,part=0):
    if p is None: return (1-PI)*merged(n,s,mu,top,0,part)+PI*merged(n,s,mu,top,1,part)
    T,nd,nb=tree(n,mu); k=len(T); L=nd*N4+513*nb+nd*max(0,1-128/max(nb,1))+6.5+k+(nd>12)+(nb>127); h=n*(s['h']+2*p)
    a=(L,3+size(h+sum(s['t4']+8*cl(d) for w,d in T),[0,0,0,0,0,1,lg(k),0])) if nd else (0,direct(1,s))
    b=(L+385+k*N1,3+size(h+k*(s['t1']+6*cl(lg(k))),[0,0,0,0,1,0,lg(k),0])) if all(w<=16384 for w,d in T) else (0,1e9)
    x={'four':a,'one':b,'min':min(a,b,key=sum)}[top]; return (sum(x),)+x if part<0 else (sum(x),*x)[part]
rng=np.random.default_rng(1); EX=rng.exponential(1,40000)
def vary(f,fn,nb,cap=4e6,mx=8192):      # exponential gaps, Poisson arrivals, backlog carried under the byte cap
    g=lru_cache(None)(fn); room=min(mx,hold(f,fn,cap)); q=0;t=0;m=0; A=np.random.default_rng(2).poisson(EX*nb)
    for a in A:
        q+=int(a); n=min(q,room); q-=n
        if n: r=n if n<400 or n==room else n-n%5+2; t+=g(r)*n/r; m+=n
    return f+t/m
def hold(f,fn,cap):
    n=int(cap/f)
    while n*f+fn(n)+190>cap: n-=1
    return n
