# The flat design's quantum bounds, for wallet proofs with six rounds of challenges, with the hash terms valued for an ideal hash.
# routes: N pins, K searched key, T tags on pairs; engines: n nested, f one energy, nc nested on the clock.
# A cost is (work t, root-width s = sum of sqrt(width) over layers); one query a layer: s = t.
from math import *
import os
from flat_bound import show
lg=log2;P=lambda x:2.0**max(min(x,1000),-1070);mid=[119.7,120.7,118.7,117.3];b0=[19,18,18,18,18,20]
def mk(t,s,kap,b=b0,d=416,om=456,nm=254,gw=256,R=0,fq=128):
    l=t*8*(65536//(t*8));A=(l+13313)//2;e6=((A-1)/l*(1+l/t*P(-32)*(t!=128)))**t+(1.003*(R+1)/comb(t,R)/(l/t)**R if R else 0)
    return dict(ep=[l*P(-16*s)+P(3-fq)]+[P(128-fq-m) for m in mid]+[e6],b=b,l=l,t=t,d=d,om=om,nm=nm,gw=gw,kap=kap)
W128=([21]+b0[1:],488,511,270,264)   # ground bits and widths of the wide set
# base: the set of the flat design's prototype; middle: smaller errors at the same widths; wide: also wider digests; strict: errors for 2^128 quantum queries
SETS={'base':mk(128,7,116),'middle':mk(151,8,130),'wide':mk(151,8,130,*W128),'strict':mk(333,17,260,fq=256)}
TAGS={'base':mk(128,7,116,R=7)}
# load: lg forms, units a step, lg steps a form, lg steps of the whole reader[, lg further classical steps, each asking all oracles]
LOADS={'time':(34,8,26,57.3),'caps':(38,8,26,70)}
# readings: R k t^1.5 2^(-s/2); Y random function; M sponge of capacity 512 on an ideal permutation, W the same at two calls a unit; P is Y by layers
RD=os.environ.get('RD','RY')
ad=lambda a,b:(a[0]+b[0],a[1]+b[1]);mul=lambda k,a:(k*a[0],k*a[1])
def a2(c,s,rd):
    if rd=='W': return a2(mul(2,c),s,'M')
    if rd=='M': return 1.34*P(3*lg(c[0]))*(P(-s)+P(-512))
    return P(lg(3)+2*lg(c[1])+lg(c[0])-s) if rd=='P' else P(lg(4/3)+3*lg(c[0])-s)
col=a2
def clp(c1,c2,s,rd,k=1):
    if rd=='W': return clp(mul(2,c1),mul(2,c2),s,'M',k)
    c=ad(c1,c2)
    if rd=='R': return k*P(1.5*lg(c[0])-s/2)
    if rd=='M':
        b=sqrt(a2(c1,s,rd));u=1.74*(c2[0]+1)*sqrt(k*P(-s)+c[0]*P(-512))
        return b*b+6*b*u+3*u*u+49*P(1.5*lg(c[0])-800)
    b=sqrt(a2(c1,s,rd)+2*k*P(-s));u=3.03*(c2[rd=='P']+1)*sqrt(k)*P(-s/2)
    return b*b+6*b*u+3*u*u
nres=lambda Q,s,L,p,b,dep:64*p*Q**3 if dep is None else min(64*Q*Q,80*L*s*s)*p*P(1-b/2)*(1+P(-b/4-.5))**2*Q
amp=lambda y,t,s,rd:y*col(t,s,rd)   # a term of the bound: y times the generic bound on finding an s-bit collision at cost t
def run(S,x,L,dep,uni=False,glob=False):   # x = lg sqrt(Q d); honest depth 2^55, laid out in 2^39 layers under the clock's even width; classical Y shares the d layers
    ln,oc,ls,lt,Y=(*L,0)[:5];Y=P(Y);N=P(ln);d=P(x if dep is None else min(dep,x));Q=P(2*x)/d;H=N*P(ls)+P(37)+P(lt)*(glob and uni);Dh=P(39 if uni else 55);hb=P(23.5 if S['kap']>128 else 22.5);qb=Q+N*hb+Y   # hb: honest oracle queries a transaction; block proofs with errors below 2^-128 grind more
    if dep is None: c=(Q+H+Y,Q+H+Y)
    elif uni: w=max((Q+Y)/d,H/2/(d+Dh),1);D=d+Dh+H/w;c=(w*D,D*sqrt(w))
    else: c=(Q+H+Y,sqrt((Q+Y)*d)+sqrt(H*Dh))
    return N,oc,Q,c,(P(lt),P(lt if dep is None else lt/2+19)),N*sum(P(b) for b in S['b'])+Y,qb,qb if dep is None else sqrt((Q+Y)*d)+sqrt(N*hb*Dh),Q+N*P(16)+Y
def use(S,x,L,rd,en,par,kind,w={},pin='zid',hit=False,dep=None):   # kind: E (route N, with the named use on the same budget), K, T (one Fill, no Cut)
    d,om,gw=(w.get(k,S[k]) for k in('d','om','gw'));nd=512;ck=en[-1]=='c';N,oc,Q,T,TR,qc,qb,sb,qt=run(S,x,L,dep,ck,pin=='tree');n=1 if kind=='T' else N;gl=kind=='T' or pin=='tree'   # T, tree: the whole reader in every call
    if kind=='T': TR=ad(mul(2,TR),(32*qt+N*P(15),32*qt+N*P(15)))
    if gl and not(ck and pin=='tree'): T=ad(T,TR)
    TA=T;Tp=T if gl else ad(T,TR);Lam=2*P(x)+sqrt(qc+6*N);ep,b,l,t=S['ep'],S['b'],S['l'],S['t'];eh=max(v*P(-k) for v,k in zip(ep,b));E=kind=='E'
    p=(N if E and pin=='zid' else 1)*P(-gw);LL=4 if pin=='tree' or kind=='T' else N*P(23);Tc=mul(2*oc,T);c1=mul(2*oc,Tp);ex=0;k_=P(28 if dep is None else 16)
    qh=(Q-Q*Q/2/T[0] if dep is None else Q)+k_;nl=n
    MU=lambda a:sqrt(2*qh*max(y*P(-k/2) for y,k in zip(a,b)))+sqrt(qc*max(y*P(-k) for y,k in zip(a,b)))+sqrt(nl*sum(a))
    cres=lambda m,U:2*min(64*U[0]**2,160*LL*U[1]**2)*p*m*m;WT=lambda v,dc,m:200*v*dc*(sqrt(qc+6*N)+k_*Q/P(x))/Lam*k_*TA[0]/TA[1]**2/4.05/m/m>1
    y,e,de,z,C,fo,fd,l0,J,dl=par
    if en=='f':
        nu=y*P(-20)/eh;a=[1+sqrt(nu*v/(1+l0)) for v in ep];G=[1+nu*v/(u-1) for u,v in zip(a,ep)];G[0]+=E/a[0];tau=[(g+l0)/nu for g in G]
        eb=max(P(-k)*u*v for k,u,v in zip(b,a,tau));m0=Lam*Lam*eb;tau=[P(k)*eb/u for k,u in zip(b,a)];T1=mul(sqrt(nu),Tc);tg=mul(1.25*sqrt(nu)+4,Tc);res=max(a)*nres(qb,sb,LL,p,18,dep);dc=0;wh=nu
    else:
        eb=(1+1/y)*eh;m0=Lam*Lam*eb;tau=[P(k)*eb-v for v,k in zip(ep,b)];tau[0]/=1+E;a=[1+v/k for v,k in zip(ep,tau)];a[0]+=E;nu=sum(a)+1;wh=1/tau[0];dc=fd*m0*ck
        if ck:
            mu=MU(a);T1=mul((5.1*mu/sqrt(dc)+9)*oc,T);tg=mul(.5,T1);res=cres(mu,T)
            if WT(1/min(tau),dc,mu): return None
        else: K=1.25/sqrt(min(tau))+3;tg=mul(K+1,Tc);T1=mul(2*K+4,Tc);res=max(a)*nres(qb,sb,LL,p,18,dep)
    ya=max(n*(1+e/l0 if en[0]=='f' else 1),4);bb=max(min(fo,.25),1/ya);m=sqrt((3*bb*ya+1)/4);W0=-expm1(C*log1p(-bb*(1-1.1*bb)));dl=P(-max(dl,9))
    if en[0]=='f':
        e2=e+P(-10)+de;c0=1-e2-t*1.63**-J-z-P(-9);fl=3.55*J*J*l/z+P(12)*(J+2);t2=mul(12.7*J*l/z,T1);hn=16.3*J;lk=dl
        if kind=='K': c0=.995-e-P(-10)-t*1.63**-J-z-P(-9)   # one Cut, e2 - e1 = .005, error 2^-80: under 2^14 sqrt(nu) calls
        if c0<.004 or de<.002 or nu<P(40) or z/2.25/J/l>1.63**-J/1000: return None
        ent=2*C*m*9/16*log(36/dl)/(sqrt(e2)-sqrt(e2-de))
    else:
        e2=e+de;c0=1-e2-.03*E-z;J=ceil(log(2*t/z)/log(1.25));fl=J*(14*pi*(nu+2)*J*l/z+2*ceil(log(6*J/z)/log(4/3))+2);t2=mul(70*(nu+3)*J*l/z,T1);hn=5*J;lk=nu*dl*dl
        if E and (c0<.004 or de<.002) or y>500 or z>.9: return None
        if E:
            dth=asin(sqrt(e2/nu))-asin(sqrt(e/nu));Nf=10.
            for _ in range(6): Nf=log(4*(Nf+1)/dl)/dth
            ent=2*C*m*(Nf+6)
    if kind=='K':   # fo is a <= 1/4; Dec decides, no Cut
        A=max(min(fo,.25),1/n);tK=oc*(pi/2*P(128)+Tp[0]);ent=P(14)*(en[0]=='f');te=ad(mul(fl+ent,T1),mul(2*sqrt((3*A*n+1)/4),(tK,tK)));oms=0
        if en[0]=='f': wc=(1+e/l0)/(c0*A*(1-1.1*A));e*=1-1.1*A
        else: e=(1-z)*(1-1.1*A);wc=1/A/e
        wn=hn*wc;wc*=4
    elif kind=='T': te=ad(mul(fl,T1),c1);wn=hn;wc=4;oms=z;e=1   # tags with no Cut and no Amp
    else: te=ad(mul(ent+fl,T1),mul(2*C*m,c1));c0*=(1-dl)**2;wn=hn/c0/W0;wc=1/c0/W0;oms=C*bb*ya*lk/c0/W0
    if E and en=='nc': ex=sqrt(.5*dc*n*sum(a))/mu
    G=(sqrt(1.03*(m0+dc+res))+ex)**2;f=1.03*(1+ex/sqrt(G))*n/e;wd=f*sum(a);wl=f*sum(i*u for i,u in enumerate(a));pn=wd*clp(c1,tg,d,rd)+wl*clp(c1,tg,nd,rd);wh*=n/e
    if pin=='tree': pn+=wd*(clp(c1,tg,om,rd,2*N)+39*clp(c1,tg,nd,rd,4*N))
    cut=E and not hit;ph=wn*clp(te,t2,nd,rd)+wc*col(te,om if cut else nd,rd);c3=(3*oc*Tp[0],3*oc*Tp[1])
    PK=(lambda s,r,u=1:amp(wh*u,mul(7/3,c3),s,r)) if en[0]=='f' else (lambda s,r,u=1:n*u/e*amp(wh*e/n,c3,s,r));pk=PK(om,rd) if hit and E else 0
    if E:   # named use on the same budget: y = 4, one turn, no entry game; pins that do not bind
        y1=4;m1=sqrt(3*y1+4)/4;u=W0/(1-.81875**C);t1=ad(mul(ent*m1/m+fl,T1),mul(4*C*m1,c1));ph+=u*wn*clp(t1,t2,nd,rd)+u*wc*(col(t1,om if cut else nd,rd)+C*y1/4*(lk+P(-63)));pk+=PK(om,rd,2/n) if hit else 0
    return dict(B=G/e+oms+pn+ph+pk,main=G/e+oms,res=1.03*res/e,J=J,nu=nu,c1=c1,tg=tg,te=te,t2=t2,K=te[0]/T[0]/oc,wd=wd,wl=wl,wn=wn,wc=wc,wh=wh,T=T[0]*oc,PK=PK)
def rest(S,x,L,rd,rt,w={},dep=None,**k):
    N,oc,Q,T,TR,qc,qb,sb,qt=run(S,x,L,dep);p=P(-w.get('gw',S['gw']));Tp=ad(T,TR);om=w.get('om',S['om']);lev=0
    if rt=='T': Tp=ad(ad(Tp,TR),(32*qt+N*P(15),32*qt+N*P(15)))
    if rt=='K': v=oc*(pi/2*P(128)+Tp[0]);c=lambda u:(u*v,u*v);lev=amp(4*N,c(2),om,rd)+min(amp(N*N/2,c(2),512,rd),amp(4*sqrt(N),c(2.5*sqrt(N)),512,rd))+amp(16*N,c(2),512,rd)
    return ((2*P(x)+sqrt(qb-Q))*P(-S['kap']/2)+sqrt(nres(qb,sb,P(18.65),p*P(13),4,dep)))**2+(29 if dep is None else 64)*sb*sb*qb*p,col(mul(oc,Tp),w.get('nm',S['nm']),rd)+col(mul(oc,Tp),om,rd),lev
#        y, e, e2-e1, zeta, C, b (Amp), dc/main, lam0, J, -lg delta
FIX={'n':(4,.8,.05,.06,8,1/4,1/16,1,1,40),'f':(24,.55,.1,.2,1,1/4,1,1,18,64)};FIX['nc']=FIX['n']
def opt(S,x,L,rd,en,kind,**k):
    f=lambda p:(use(S,x,L,rd,en,p,kind,**k) or {'B':9e99})['B'];F=en[0]=='f'
    v,p=min((f(s),s) for s in([P(c),*s[:4],.25*g,*s[5:],90 if F else 50] for c in range(12 if F else 4,-68,-4) for s in((.8,.05,.06,3,.03,.05,1,20),(.55,.1,.2,1,.06,.1,1,18),(.3,.15,.3,1,.2,.3,.5,16)) for g in((1,P(-10),P(-20),P(-40)) if kind=='K' else(1,P(-6)))))
    ix=[0,3,5]+([] if kind in'KT' and not F else[1,(1,3)])+([] if kind in'KT' else[2,4,9,(1,2)])+([6] if en[-1]=='c' else[])+([7,8] if F else[])
    for st in(4,2,1.4,1.15,1.4,1.1,1.04):
        go=True
        while go:
            go=False
            for i in ix:
                for g in(st,1/st):
                    r=list(p)
                    if type(i) is tuple: h=min(r[i[0]],r[i[1]])*(min(g,1.9)-1);r[i[0]]+=h;r[i[1]]-=h
                    elif i in(4,8): r[i]+=1 if g>1 else -1
                    else: r[i]*=g
                    y=f(r) if min(r)>0 else 9e99
                    if y<v*.999: v,p,go=y,r,True
    return v,p
def total(nm,x,L,rd,en,rt='N',**k):
    S=(TAGS if rt=='T' else SETS)[nm];r=sum(rest(S,x,L,rd,rt,**k))
    if r>1: return r
    return r+(opt(S,x,L,rd,en,rt,**k)[0] if rt!='N' else P(-63)+opt(S,x,L,rd,en,'E',**k)[0])
def level(nm,L,rd,en,s0=.5,**k):
    hi=ceil((SETS[nm]['kap']-2+lg(s0))/2);st=1
    while hi>30 and total(nm,hi,L,rd,en,**k)>s0: hi-=st;st=min(st+1,3)
    if hi<=30: return '-'
    lo,hi=hi,hi+3
    for _ in range(8):
        m=(lo+hi)/2;lo,hi=(lo,m) if total(nm,m,L,rd,en,**k)>s0 else (m,hi)
    return floor(lo*10)/10 if k.get('dep') is None else floor(lo*20)/10
r1=lambda v:round(lg(v),1)
