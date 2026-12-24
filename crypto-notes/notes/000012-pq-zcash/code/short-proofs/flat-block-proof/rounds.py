#!/usr/bin/env python3
# Every round of the one-row block proof, from the soundness lemmas (some in fractions, some in logarithms with 0.01 bit of slack), with bytes and model seconds.
# rounds.py LAM k0 "w,lgmu,H,N,t,gq,gf,t3,gz" .. "w,lgmu,H,N,t,gq" : N = 0 takes the least multiple of GR (env, "g0,g1,..") ; prints bits, bytes and model seconds
import sys,os; from math import log2,ceil,comb,isqrt,lgamma,log,exp; from fractions import Fraction as Fr; from functools import lru_cache
Q=2**32; q=2**128; q0=q-2**64; E=9; JE=13
lg=lambda x:(lambda a,b:log2(x.numerator>>a)+a-log2(x.denominator>>b)-b)(max(0,x.numerator.bit_length()-60),max(0,x.denominator.bit_length()-60))
cl=lambda x:(x-1).bit_length()
J=lambda n,a,k:n*(a-k+1)//(a*a-n*(k-1)) if a*a>n*(k-1) else None
def qe(n,A,t,last): return ((A-1)*(Fr(1,n)+Fr(1,2**64)))**t+(0 if last else Fr(1,q))
def Amax(n,t,g,lam,last):
    A=int(n*2**((g-lam)/t))+2
    while qe(n,A,t,last)>Fr(2**g,2**lam): A-=1
    return A
def rootup(x,i):  # least integer u with u^i >= x
    u=max(1,int(2**(lg(x)/i)) if x>1 else 1)
    while u**i<x: u+=1
    return u
def inner(lam,w,lm,H,n,t,gq,gf,t3,gz):
    mu=1<<lm;k=mu*H;R=cl(w);N1=k+4*mu+E-1;A=Amax(n,t,gq,lam,0);l=R+lm+cl(H);tau=R+3
    j1=E-1+int(n*2**(128/E-32))
    while comb(n,E)*q>Q**E*comb(j1+1,E): j1+=1
    L1,L2=J(n,A,N1),J(n,A-j1,k+4*mu+6)
    if not L1 or not L2 or A>n: return None
    b=Fr(2**gz,2**lam)-Fr(4*t3+H+6,q0)-Fr(2,q)
    if b<=0: return None
    ec=Fr(N1+4*(4*mu+E),q0)**t3*((q*L2)**2+(L1*6/(5*b))**5*6/b); best=None   # eps' = 5b/6, eps'' = b/6
    top=A-j1; lo=isqrt(n*(k-1))+1
    for f in range(1,40):
        j=(top-lo)*f//(40*R); a=top-R*j; L=J(n,a,k)
        if j<1 or not L or A-2*(j1+R*j)<k: continue
        x=L**3*(l-1)**tau; D=ceil((x*(3/R)**R)**(1/(R+3))); u=rootup(Fr(x,D**3),R); c=1+(n-a-j)//(j+1)
        assert Fr(x,D**3)<q   # then each lower root is below 1/q
        e=D+c+2+u+R-1
        if not best or e<best[0]: best=(e,a,j,D,L,u)
    if not best: return None
    e,a,j,D,L,u=best; bits=dict(samples=gf+128-log2(u+R),folds=gf-lg(Fr(e,q)+ec),zZ=float(lam),points=gq-lg(qe(n,A,t,0)))
    if Fr(e,q)+ec>Fr(2**gf,2**lam): return None
    return dict(k=k,N1=N1,A=A,a=a,j=j,D=D,L=L,j1=j1,L1=L1,L2=L2,tau=tau,chi=round(gf-lg(ec),1),bits=bits)
lf=lambda x:lgamma(x+1)/log(2); lc=lambda n,k:lf(n)-lf(k)-lf(n-k)
def lse(x): m=max(x); return m+log2(sum(2**(y-m) for y in x))+.01
def last(lam,w,lm,H,n,t,gq,gf=10,gg=10,A=0):
    k=H<<lm;A=A or Amax(n,t,gq,lam,1);d=k-1;Ab=A-d;p0=n/Q/log(2)
    if Ab<2*(JE+3)+2 or 2*A>n: return None
    Cn=[lc(n,i) for i in range(A+1)];F=[lf(i) for i in range(A+2)];C=lambda a,b:F[a]-F[b]-F[a-b];b=lambda v:Cn[d+v]-C(A-v,d)
    e=gg-lam;fix=lse([p0-128,p0+(JE+1)*log2(n/Q)-lf(JE+1)]);rho=next((v for v in range(1,Ab+1) if b(v)-32*v<=e-2),0)
    if not rho or fix>e-3.9: return None
    r=rho-1;e1,e2=e-1,e-2.7;eg=lse([b(rho)-32*rho,e1,e2,fix]);assert eg<=e
    lam_=[lse([32*(2*p+1-j)+1e-9+Cn[d+j]-C(A-m,d+j)+p0-32*(p+m)+m*log2(n)-F[m] for m in range(r-p+1) for j in [min(2*p+1,Ab-m)]]) for p in range(r+1)]
    pr=lambda j,p,x:2*p+(lgamma((j+x)/4+p)-lgamma((j+x)/4))/log(2)-128*p+1e-6   # prod_t (j+4t+x)/q
    def eps(p):
        s=sorted(range(r+1),key=lambda i:-lam_[i])[:12];rest=lam_[s[-1]]+log2(r+1)+max(lam_)+log2(r+1)+1+pr(d+2*r,p,w)
        pa=lse([lam_[i]+lam_[j]+pr(d+i+j,p,w) for i in s for j in s]+[rest])-2*e1;sp=[]
        for v in range(min(r,Ab-2)+1):
            j=min(Ab,2*v+25);o=64*v+1e-8+pr(v,p,max(w-1,1))+Cn[d+v+2]-C(A-v-2,d);y=log2((p+1)*(v+2))+1e-6+32*max(v,3*v-j+25)+pr(j,p,w)+Cn[d+j]-C(A-v-2,Ab-j);sp.append(min(o,y)-32*v)
        return lse([pa,lse(sp)-e2]),pa
    lo,hi=1,2*k
    while hi-lo>1:
        m=(lo+hi)//2
        if eps(m)[0]<=gf-lam: hi=m
        else: lo=m
    gz=max(4,ceil(lam-128+log2(H+2)+1e-9))
    return dict(k=k,A=A,r=r,p=hi,gz=gz,bits=dict(samples=gf-eps(hi)[0],pairs=gf-eps(hi)[1],zeta=gz+128-log2(H+2),gamma=gg-eg,points=gq-lg(qe(n,A,t,1))))
def sib(t,n):
    u=lambda x:x*(1-(1-1/x)**t);s=0;m=n
    while m>1: s+=2*u((m+1)//2)-u(m)-(m&1)*(1-(1-1/m)**t);m=(m+1)//2
    return s,u(n)
nb=lambda g:(max(0,g-7)+2.54)/8      # Rice code of nonce div min(2^(g-1), 64)
WIDE=int(os.environ.get('WIDE',0))   # 128 bytes a column call in place of 88; model unit costs in seconds: a call 33e-9, a butterfly .097e-9
def tcol(w,k,l): return (-(-16*w//(128 if WIDE else 88))+1)*33e-9+64*-(-w//16)*log2(k)*.097e-9
def tower(lam,k0,S,GR,pr=1,NBY=32,only=-1):
    B=T=0;cells=64*k0;nodes=0
    for l,s in enumerate(S):
        w,lm,H,n,t,gq=s[:6];la=l==len(S)-1;k=H<<lm;assert 4*w*k>=cells,(l,cells);f=(lambda n:last(lam,w,lm,H,n,t,gq)) if la else (lambda n:inner(lam,w,lm,H,n,t,gq,*s[6:]))
        if only>=0 and l!=only: cells=k+(4<<lm)+E-1;continue
        if not n:
            g0=int((k*1.06)*4**((lam-gq)/t))//GR[l];hi=max(1,int(g0*.9))
            while not f(hi*GR[l]): hi+=max(1,hi//300)
            while f((hi-1)*GR[l]): hi-=1
            n=hi*GR[l]
        x=f(n);assert x,('fails',l);sb,u=sib(t,n);R=cl(w);by=32+u*16*w+NBY*sb+nb(gq)+32*(R+lm)+16*H+(32 if l else 0);tm=n*tcol(w,k,l)+33e-9*2**gq;nodes+=sb
        if la: by+=16*x['p']+16*(1<<lm)+4*(k-1)+nb(x['gz']);tm+=w*x['p']*(k+(1<<cl(k)))*1e-9
        else:
            gf,t3,gz=s[6:];np_=x['tau']+3*(l==0);by+=16*np_*(R+1)+64*t3+(R+1)*nb(gf)+nb(gz);tm+=33e-9*((R+1)*2**gf+2**gz+(l==0)*1100*2**(lam-128))+np_*cells*.2e-9*(3 if l else 1)+k*(4*t3*1e-9+8*log2(k)*.6e-9);cells=x['N1']
        B+=by;T+=tm
        if pr: print(' level',l,'N',n,'t',t,{a:b for a,b in x.items() if a!='bits'},{a:int(100*b)/100 for a,b in x['bits'].items()},'B %d s %.3f'%(by,tm))
    return B,T,nodes
def steps(lam,d1=32): X=max(4,lam-128);return {n:128+X+b-log2(d) for n,b,d in (('switch, merge, closing',0,1),('sum, eq, cross',1,2),('dividing',2,3),('first round',5,d1))}
if __name__=='__main__':
    a=sys.argv;GR=list(map(int,os.environ.get('GR','4096,4096,4096,4096').split(',')));B,T,nd=tower(int(a[1]),int(a[2]),[tuple(map(int,x.split(','))) for x in a[3:]],GR);print(steps(int(a[1])));print('opening B %d (root 0 in), s %.3f, nodes %d'%(B,T,nd))
