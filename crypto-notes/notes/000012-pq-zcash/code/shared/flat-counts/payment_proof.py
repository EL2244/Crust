# Payment proof on a random modulus: numbers of the test, bytes, calls, places, and the classical bound of a parameter set.
# Computed; values for ideal objects.
from math import *
from functools import lru_cache
lg=log2;P=lambda x:2.0**max(min(x,1000),-1070);lC=lambda n,j:(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1))/log(2);lf=lambda n:lgamma(n+1)/log(2)
L_=65536;K0=WM=0   # K0: fixed k_0 by mu; WM: fixed degree cap
@lru_cache(None)
def NA(k0,mu,A,wp,E1,E6):   # at agreement A: least s with eps_1 <= 2^-E1, eps_6 <= 2^-E6
    k=k0*mu;dl=128*mu;d=k+dl;Ab=A-d;b=lambda v:lC(L_,d+v)-lC(A-v,d);hi=Ab-15
    if hi<1 or b(hi)-16*hi>-E6: return None
    lo=0
    while hi-lo>1: m=(lo+hi)//2;lo,hi=(lo,m) if b(m)-16*m<=-E6 else (m,hi)
    best=None
    for rho in range(hi,min(hi+6,Ab-14)):
        m=rho-1;i8=8*ceil((Ab-m)/8);left=P(-E6)-P(b(rho)-16*rho)-P(-128)-max(k0+242,128+128*((m+dl)//i8))*P(-128)*(1+P(-63))
        if left<=0: continue
        x=[b(v) for v in range(max(1,rho-80),rho+1)];sb=x[-1]+lg(sum(P(y-x[-1]) for y in x))+1e-4;need=2*(sb-lg(left))+E1;J=d+dl+2*m
        s=int(need/128)
        while True:
            u,v=s*(lg(wp)-128),lC(J+s-1,s)-128*s
            if -(max(u,v)+lg(1+P(-abs(u-v))))>=need: break
            s+=1
        if best is None or s<best[1]: best=(rho,s)
    return best
e7=lambda A,t,st:t*lg(L_/(A-1))-(st-t)*st*P(-32)/log(2)
def grid(K,pr,sig,cell=224,n=2):   # used place-columns of each block (a block = 64 strips of 32 places; unused places are 0, uncommitted)
    per=32//pr;rb=ceil(n*K/per/64);u=ceil((sig+cell)/64)
    return [per*pr]*rb+[32]*(u//32)+([u%32] if u%32 else [])
def leaf(K,pr,sig,ct,mu,t,A,E1=119.4,E6=116,nb=64,po=1088,sel=2,ke=1,marg=2,st=None,two=0,nx=0,cell=224,tie=5):
    bl=grid(K,pr,sig,cell);pl=sum(bl);tp=ceil(marg*t/mu);k0=K0[mu] if K0 else 1600+tp+sel+ke
    if K0 and (k0-1604)*mu<t: return None
    k=k0*mu;st=st or (32 if t<=32 else 64 if t<=64 else 128)
    nw=12 if two else 17;wide=ceil(128*nw/(16*(mu-1)));Mc=ceil(pl*16/mu);M=Mc+wide+1;wp=WM or ceil(M/8)+3
    x=NA(k0,mu,A,wp,E1,E6)
    if not x or 2*x[1]+t>k: return None
    rho,s=x;ms=[256,pl+1] if two else [64,32,4*len(bl)+1];Ps=[16*(5*m-4) for m in ms];v0=16*sum(m-1 for m in ms);lv=int(lg(L_//st))
    msg=[32+po+ct+nb*st,16*s]+Ps+[16*k0+v0,2*(k+128*mu)]
    c0=32+2*(wide+9);col=c0+2*Mc;body=sum(msg)-nb*t+4*len(msg)+t*(col+nb*lv)
    mc=sum((y+(64 if i else 0)+nx)//136+1 for i,y in enumerate(msg));cc=ceil((c0+nx)/128)+ceil(2*Mc/128);hint=ceil(t/8)
    calls=mc+t*(cc+lv)+tie;places=25*(mc+tie)+16*hint+t*(ceil(col/8)+9*(cc-1)+2*ceil(nb/8)*lv)-8*len(msg)
    ep=[E1,125]+[128-lg(5*(m-1)) for m in ms]+[E6,e7(A,t,st)]
    return dict(body=body,calls=calls,places=places,t=t,mu=mu,k0=k0,A=A,rho=rho,s=s,wp=wp,st=st,ep=ep,code=round(L_*col/1e6),k=k,blocks=len(bl),pl=pl,col=col,M=M,lb=lv+1)
def best(K,pr,sig,ct,E7,mus=(8,4,2),**kw):   # least body with eps_7 <= 2^-E7
    r=None
    for mu in mus:
        for t in range(20,110):
            A=int(L_*P(-(E7+1e-4)/t))+1
            if A>L_*.6: break
            o=leaf(K,pr,sig,ct,mu,t,A,**kw)
            if o and (r is None or o['body']<r['body']): r=o
    return r
# ---- classical, one level a game (chance 1/2 at L, W = L/sqrt2)
def solve(f):
    lo,hi=10,256
    for _ in range(50): m=(lo+hi)/2;lo,hi=(lo,m) if f(m)>.5 else (m,hi)
    return lo-.5
@lru_cache(None)
def Wp(n): return (n-1)/2 if n<=504 else {511:254.75,512:255.0}[n]
@lru_cache(None)
def Wm(n,K): return Wp(n) if K==1 else solve(lambda u:P((K+1)*u-n*K-lf(K+1))+P(2*u-512))
@lru_cache(None)
def Wf(n): return solve(lambda u:P(u-n)+2*P(2*u-512))
def terms(x,S,late):   # late: the extractor forks at the last round; nf keyed files, se account tables, sh shared queries, gn bits of a short node
    ep,b,d,Kv=S['ep'],S['b'],S['d'],S['K'];r=len(b);T=P(x);inv=P(-Wp(S['om']));lin=[P(-S['kap'])];c=0
    if S.get('nf'): inv+=P(-Wf(S['nf']));lin.append(P(31-Wf(S['nf'])))
    if S.get('se'): inv+=P(-254.5);c+=P(224-254.5)   # level 2^255, runs padded to 2^224 steps
    nd=P(-Wp(S['nb']));chi=[0]*r
    if late: w=1+S['A']/((S['A']-S['k']-97)//2+1);chi[0]=w*S['l']*nd;chi[-1]=w*S['A']*nd+(S['A']+1)*inv;c+=P(10)*w*T*nd
    else: inv+=nd*(S['nb']<S['om']);chi[0]=(S['l']+1)*inv
    rd=[K*P(-bb)*(P(-e)+T*P(-Wm(dd,K))+T*ch) for e,bb,dd,K,ch in zip(ep,b,d,Kv,chi)]
    c+=4.25*P(2*x-256)+.5*P(2*x-S.get('gn',999))+2*T*inv+sum(P(10+x-Wm(dd,K)) for dd,K in zip(d,Kv))+(P(2*x-S['nm']-1) if S.get('birthday') else P(x-Wp(S['nm'])))
    return rd,lin,c
def bound(x,S):
    o=[]
    for late in S.get('late',(0,1)):
        rd,lin,c=terms(x,S,late);o.append(c+P(x)*(max(max(rd),sum(lin)) if S.get('sh') else max(rd)+sum(lin)))
    return min(o)
def bits(S,s0,f=bound):
    lo,hi=40,135
    for _ in range(30): m=(lo+hi)/2;lo,hi=(lo,m) if f(m,S)>s0 else (m,hi)
    return floor(lo*100)/100
form=lambda cm,hd=9,a=32:hd+2*cm+7+a+32*2*(1+4607/32768)
