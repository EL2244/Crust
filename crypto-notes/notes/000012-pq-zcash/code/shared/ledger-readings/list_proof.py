# Block proof on lists: search for the shortest format at a given coding cost, and exact errors by round.
# reg: U half the distance, P cube-root radius, J Johnson radius with the exponent-7 count, T the same with the cubic count, O values and slopes.
# env NOZ=1: no value at level 0; R0, RU: fold depths tried at level 0 and above.
import os
from math import log2 as lg,ceil,sqrt,floor,isqrt
from functools import lru_cache
from fractions import Fraction as Fr
import proof_size as S, classical as D
lst=lambda N,k,A:1 if 2*A>=N+k else N*(A-k+1)//(A*A-N*(k-1))
def cnt(reg,k,N,m):   # (A, bad fold coins)
    if reg=='J':
        A=-(-isqrt((2*m+1)**2*k*N-1)//(2*m))+1;return A,(m+.5)**7*N*N/3/(k/N)**1.5
    d0=k-1;A=-(-isqrt((2*m+1)**2*d0*N-1)//(2*m))+1
    return A,8/3*N*N*(m+.5)**3/d0   # after 2026/2056
def opts(reg,k,N,R,lam,wd,l0):   # (A, ground bits at folds, extra words, L, tag)
    Q=8*wd;o=[]
    if reg=='U': A=(N+k+1)//2;o.append((A,max(0,ceil(lg(N+2)+lam-Q)),0,1,0))
    if reg=='P':
        r=(k-1)/N
        for e in range(1,12):
            eta=r/2**e;s=r+eta
            if s>=.9: continue
            A=ceil(s**(1/3)*N);s=(A/N)**3;eta=s-r;L=lst(N,k,A)
            E=N*(1-s**.5)/eta+2/(eta*(s**(1/3)-s**.5))+2*L
            o.append((A,max(0,ceil(lg(E)+lam-Q)),1,L,e))
    if reg in'JT':
        for m in (3,4,6,8,12,16,24,32,48,64,128,256):
            A,E=cnt(reg,k,N,m)
            if A>.9*N: continue
            L=lst(N,k,A);o.append((A,max(0,ceil(lg(E+2*L)+lam-Q)),1,L,m))
    if reg=='O':   # tau = R+3 (+3 coded at level 0)
        nu=(k-1).bit_length();tau=R+3;b=(R+nu-1)**tau
        for g in range(8,22):
            best=None
            for le in range(4,16):
                L=2**le;a=ceil((N+sqrt(N*N+4.*(L+1)*L*N*(k-1)))/(2*(L+1)))+1
                if L**3*b>=2**Q: continue
                # minimise D+u with u^R D^3 >= L^3 b
                x=(3*le+lg(b));u=ceil(2**((x+3*lg(R/3))/(R+3)));Dd=ceil(2**((x-R*lg(u))/3))+1
                rem=2**g-Dd-u-R-3
                if rem<2: continue
                j=ceil(N/rem);A=a+(R-1)*j
                if a>=k+(R+1)*j and A<.9*N and (not best or A<best[0]): best=(A,max(0,g+lam-Q),(tau+3*l0)*(R+1),1,(g,a,j,Dd,L,u))
            if best:o.append(best)
    return o
GQ=24;NOZ=int(os.environ.get('NOZ',0));RU=eval(os.environ.get('RU','(2,3,4,5)'));R0=eval(os.environ.get('R0','(5,6,7,8,9)'));NR=530
front=lambda g:(NR*S.HG*2**max(g,5),NR*(g>7)+NR*(g>15))   # cost and nonce bytes of the rounds ahead of level 0 at g ground bits
def lev(reg,k,N,R,cb,lam,nb,wd,l0):
    o=[]
    for A,gf,w,L,tg in opts(reg,k,N,R,lam,wd,l0):
        if gf>31: continue
        gz=max(0,ceil(lg(max(L*(L-1)//2,1)*(R+(k-1).bit_length()))+lam-8*wd)) if L>1 else -99
        for gq in range(14,GQ+1):
            t=ceil((lam-gq+.01)/-lg((A-1)/N));s,u=S.sib(t,N)
            nz=NOZ and l0 and L>1;fm,fb=front(ceil(lam-127+lg(L if nz else 1))) if l0 else (0,0)
            o.append((fm+N*S.col(cb)+S.HG*(2**gq+(R+(reg=='O'))*2**gf+2.**gz),fb+u*cb+nb*(s+1)+wd*(w-nz+2*R)+R*(gf//8+1)+4+(L>1)*2,((R,k,N,A,t,gf,gq,L,tg),)))
    return S.par(o)
@lru_cache(None)
def sp(k,n,R,gq,lam,nb,wd):   # last level on seeded multipliers, powers: rh = r+1, 8 ground bits at the seeds
    best=None
    for rh in range(2,120):
        lo=k+3*rh-2;f=lambda a:rh*(R-8*wd)+S.LC(n,k+2*rh-1)-S.LC(a-rh,k+rh-1)<=-lam+8;hi=min(12*k,n-1)
        if lo>hi or not f(hi): continue
        while lo<hi:
            m=(lo+hi)//2
            if f(m): hi=m
            else: lo=m+1
        t=ceil((lam-gq+.01)/-lg((lo-1)/n));s,u=S.sib(t,n);c=wd*(2*k+rh-1)+u*(wd<<R)+nb*(s+1)+2*wd*R+2*R+6
        if not best or c<best[0]: best=(c,t,rh-1,lo)
    return best
@lru_cache(None)
def up(reg,sd,m,dep,lam,nb,wd):
    o=[(0,wd*m,())] if m<=4096 else []
    if m<128 or dep==0: return o
    for R in RU:
        if m%(1<<R): continue
        k=m>>R;u=up(reg,sd,k,dep-1,lam,nb,wd)
        for N in [k*r for r in (4,6,8,12,16,24,32,48,64,96,128,256,512,1024,2048,4096)]+D.near(k):
            if N>2**25: continue
            if sd and k<=900 and N>=32*k:
                for gq in (12,16,20,22,24):
                    b=sp(k,N,R,gq,lam,nb,wd)
                    if b:o.append((N*S.col(wd<<R)+S.HG*2**gq,b[0],(('seed',R,k,N,b[3],b[1],gq,b[2]),)))
            o+=[(x[0]+y[0],x[1]+y[1],x[2]+y[2]) for x in lev(reg,k,N,R,wd<<R,lam,nb,wd,0) for y in u]
        o=S.par(o)
    return o
@lru_cache(None)
def commit(reg,sd,lanes,n,lam,nb,wd):
    o=[]
    for R in R0:
        k=8*ceil(lanes/512)*n*128>>R;u=up(reg,sd,k,6,lam,nb,wd)
        for N in [int(k*r) for r in (2,3,4,5,6,7,8.38,10,12,14,16,20,24,32,48,64,96,112,128,192,256,512,896)]+D.near(k):
            if N<<R>2**34: continue
            o+=[(x[0]+y[0],x[1]+y[1],x[2]+y[2]) for x in lev(reg,k,N,R,4<<R,lam,nb,wd,1) for y in u]
    return S.par(o)
from math import comb
def lgf(x): x=Fr(x);s=x.denominator.bit_length()-x.numerator.bit_length()+70;return floor(100*(s-lg((x.numerator<<s)//x.denominator)))/100
def exact(reg,wd,lv):   # bits by round, ground bits included, exact arithmetic: (zeta or samples or seeds, folds, points) a level
    K=2**(8*wd);o=[]
    for i,x in enumerate(lv):
        Lp=0 if i+1==len(lv) else 1 if lv[i+1][0]=='seed' else lv[i+1][7]
        if x[0]=='seed':
            _,R,k,N,A,t,gq,r=x;assert A>k+3*r;o.append((lgf(Fr(2**R,K)**(r+1)*comb(N,k+2*r+1)/comb(A-r-1,k+r)/256),lgf(Fr(2,K)),lgf(((A-1)*(Fr(1,N)+Fr(1,2**64)))**t/2**gq)));continue
        R,k,N,A,t,gf,gq,L,m=x;nu=(k-1).bit_length();z=lgf(Fr(comb(L,2)*(R+nu),K)) if L>1 else None
        if i: assert lv[i-1][1]==k<<R
        if reg in'JT': assert L==N*(A-k+1)//(A*A-N*(k-1)) and (2*m*A)**2>=(2*m+1)**2*N*(k-(reg!='J'))
        if reg=='J': E=isqrt((2*m+1)**14*N**7//(9*2**14*k**3))+1
        elif reg=='T': E=(2*m+1)**3*N*N//(3*(k-1))+1
        elif reg=='U': E=N
        elif reg=='O':
            g,a,j,Dd,LL,u=m;b=LL**3*(R+nu-1)**(R+3);assert b<=min(u**R*Dd**3,K-1) and k+(R+1)*j<=a and N*a+LL*N*(k-1)<(LL+1)*a*a and A==a+(R-1)*j
            E=Dd+1+(N-a)//(j+1)+u+R-1;z=lgf(Fr(u+R-1,K)/2**gf)
        else: E=None
        o.append((z,E and lgf(Fr(E+2*L)/K/2**gf),lgf((((A-1)*(Fr(1,N)+Fr(1,2**64)))**t+Fr(Lp,K))/2**gq)))
    return o
def price(reg,sd,lanes,n,lam,nb,wd,ab):   # ab = multiple of the coding cost of the built six-round proof
    co,fr=D.built(n)
    x=[y for y in commit(reg,sd,lanes,n,lam,nb,wd) if y[0]<=ab*co]
    if not x: return None
    return fr+x[-1][1],x[-1][0],x[-1][2]
def reader(lv,s):   # lg products in B: two transforms a row, folding, g on the domain, locator; s = words of B a coin
    return round(lg(sum((2**R*(s if i else 1))*N*lg(N)+2**R*N*s*(s if i else 1)+s*N*lg(N)/2+N*lg(N)**2 for i,(R,k,N,*_) in enumerate(lv))),2)
