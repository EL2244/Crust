# The flat design's quantum bound, by the rewinding of Section S4 of notes/quantum-proofs/quantum-ledger-reductions-options.md,
# with the hash terms valued for an ideal hash. A round is a round of challenges in the wallet proof.
# routes: pins, key (searched), read. options: L charge for long signer keys, K entry tests at the least threshold. A cost is (work t, root-width s); single queries: s = t.
from math import *
import os
lg=log2;P=lambda x:2.0**max(min(x,1000),-1070);lC=lambda n,j:(lgamma(n+1)-lgamma(j+1)-lgamma(n-j+1))/log(2);mid=[315,155,635]
def six(t,s,kap,b1=19,**w):
    l=t*8*(65536//(t*8));A=(l+13313)//2
    return dict(dict(ep=[l*P(-16*s)+P(-125)]+[v*P(-128) for v in mid+[1664]]+[((A-1)/l*(1+l/t*P(-32)*(t!=128)))**t],b=[b1,18,18,18,18,20],l=l,t=t,io=0,lb=10,kap=kap,d=416,om=456,nm=254,gw=256),**w)
def seven(t,m,A,kap,b=[18]*6+[20],dg=37,st=0,**w):   # mu = 8; st = points a stratum
    k=13312;l=t*(st or 8*(65536//(t*8)));assert A>=k+3*m and A>=k+1024+m;w_=l//t
    return dict(dict(ep=[P((m+1)*(lg(dg+1)-32)+lC(l,k+2*m+1)-lC(A-m-1,k+m)),P(-125)]+[v*P(-128) for v in mid+[1664+16*m]]+[((A-1)/l*(1+w_*P(-32)*(w_&w_-1>0)))**t],b=b,l=l,t=t,m=m,io=5,lb=ceil(lg(w_))+1,kap=kap,d=416,om=456,nm=254,gw=256),**w)
# W134 is set W: seven rounds, digests of 59 B, cm of 60 B, and block proofs with error 2^-134
SETS={'base':six(128,7,116),'middle':six(151,8,130),'W134':seven(62,1679,18366,134,st=1024,d=472,om=480)}
LOADS={'caps':(38,8,26,70),'time':(34,8,26,57.3)};XL={'u64':(38,64,26,70),'u512':(38,512,26,70),'s28':(38,8,28,70)}   # lg forms, units a step, lg steps a form, lg steps of the reader[, lg other work]
ad=lambda *a:(sum(u[0] for u in a),sum(u[1] for u in a));mul=lambda k,a:(k*a[0],k*a[1])
# readings: R square-root shape, Y random function, M sponge on an ideal permutation (a unit is a call), D = M at two calls a unit and one time; by layers P = Y, N = M, inputs of at most BL blocks
RD=os.environ.get('RD','RYMD');CAP=512;BL=512
a2=lambda c,s,rd:P(lg(3)+2*lg(c[1])+lg(c[0])-s) if rd=='P' else P(2*lg(c[1])+lg(c[0])+2*lg(2.47*sqrt(P(-s)+P(-CAP))+3.52*sqrt(BL*P(-CAP)))) if rd=='N' else 1.34*P(3*lg(c[0])+3*(rd=='D')+lg(P(-s)+P(-CAP))) if rd in'MD' else P(lg(4/3)+3*lg(c[0])-s)
col=a2
def clp(c1,c2,s,rd):
    if rd=='D': c1=c2=ad(c1,c2)
    if rd=='R': return P(1.5*lg(c1[0]+c2[0])-s/2)
    b=sqrt(a2(c1,s,rd)+2*P(-s));u=3.03*(c2[rd=='P']+1)*P(-s/2)
    if rd in'MD': k=1+(rd=='D');A,B=sqrt(P(-s)+k*(c1[0]+c2[0])*P(-CAP)),sqrt(P(-s)+k*c1[0]*P(-CAP));u=1.16*k*c2[0]*(A*A+A*B+B*B)/(A+B)
    if rd=='N': v=(c1[0]+c2[0])*P(-CAP);u=c2[1]*(3.1*P(-s/2)+2.53*sqrt(3*BL*v))
    return b*b+6*b*u+3*u*u
bp=lambda b:b*(1-1.1*b)
amp=lambda y,t,s,rd:y*col(t,s,rd)   # a term of the bound: y times the generic bound on finding an s-bit collision at cost t
nres=lambda Q,s,L,p,b,dep:64*p*Q**3 if dep is None else min(64*Q*Q,80*L*s*s)*p*P(1-b/2)*(1+P(-b/4-.5))**2*Q
STEPS=1   # steps charged for one query of the attacker
def run(S,x,L,dep):
    ln,oc,ls,lt,Y=(*L,0)[:5];Y=P(Y);N=P(ln);d=P(x if dep is None else min(dep,x));Q=P(2*x)/d;H=N*P(ls)+P(37);qb=Q+N*P(22.5)+Y
    T=(Q+H+Y,Q+H+Y if dep is None else sqrt((Q+Y)*d)+sqrt(H*P(55)));Tp=ad(T,(P(lt),P(lt if dep is None else lt/2+19)))
    e=((STEPS-1)*oc*Q,(STEPS-1)*oc*(Q if dep is None else P(x)))
    return N,Q,ad(mul(oc,T),e),ad(mul(oc,Tp),e),N*sum(P(b) for b in S['b'])+Y,qb,qb if dep is None else sqrt((Q+Y)*d)+sqrt(N*P(77.5)),ad((oc*pi/2*P(128),)*2,mul(5*oc,Tp))
def eng(S,x,L,rd,par,rt,op='',dep=None,gam=None,log_=None):   # S['look']: cap on lookups of the reader (pins)
    y,e,de,z,C,bb,l0,J,dl,md=par;N,Q,T,Tp,qc,qb,sb,tK=run(S,x,L,dep);ep,b,l,t,io,lb,d,om=(S[k] for k in('ep','b','l','t','io','lb','d','om'));Tc=mul(2,T)
    E=rt!='key';Lam2=(2*P(x)+sqrt(qc+len(b)*N))**2;pin=rt=='pins';res=nres(qb,sb,S.get('look',N*P(23)) if pin else 66/80,(gam or (N if pin else 1))*P(-S['gw']),min(b),dep);dl=P(-max(dl,9))
    def psi(nu):
        a=[1+sqrt(nu*v/(1+l0)) for v in ep];eb=max(P(-k)*((sqrt(v)+sqrt((1+l0)/nu))**2+E*(i==io)/nu) for i,(v,k) in enumerate(zip(ep,b)));tm=min(P(k)*eb/u for k,u in zip(b,a));K0=1.25/sqrt(tm)+3
        wd,wl=N*sum(a),N*sum(i*u for i,u in enumerate(a));g=lambda u,v:wd*clp(u,v,d,rd)+wl*clp(u,v,512,rd);p0=Lam2*eb+max(a)*res
        tg=mul(K0+1 if 'K' in op else 1.25*sqrt(nu)+4,Tc);v=1.0274*p0+g(mul(2,Tp),tg);rows=[('entry',mul(2,Tp),tg,wd,wl)]
        if log_ is not None: log_.update({'main':p0,'rows':rows,'res':max(a)*res})
        return 1.002*v
    nu=y/max(zip((v*P(-k) for v,k in zip(ep,b)),ep))[1];e1=e+P(-10);e2=e1+de
    u0=1.63**-J;z1=t*u0;F,G=J*J*l,J*l
    z0=1-e2-z1-z-P(-9);fl=3.55*F/z+P(12)*(J+2);Np=N*(1+e/l0)
    if z0<.004 or de<.002 or rt=='key' and e>3*l0 or nu<P(40) or z/2.25/G>u0/1000 or not io and sqrt(nu)*ep[0]/l>P(-10): return 9e99
    cut=lambda n_,dd,u,v:mul(9/16*(sqrt(n_)*log(36/dd)/(sqrt(v)-sqrt(u))+16)+2,Tc);fw=om if rt=='pins' else 512
    def prog(n_,ent,W,k=1,tag='',fw=fw,ft=Tp):   # Fill and Find after an entry of cost ent, weight 1/W
        te=ad(ent,mul(fl*sqrt(n_),Tc));t2=mul(12.7*G/z*sqrt(n_),Tc)
        if log_ is not None: log_[tag+'fill']=(te,t2,1.63*J*lb/W,k/W)
        return (1.63*J*lb*clp(te,t2,512,rd)+k*col(ad(te,ft),fw,rd))/W
    def lin(n_,yy,U,tag='',ex=0,fw=fw,C=C):
        yy=max(yy,4);v=max(min(bb,.25),1/yy);m=sqrt((3*v*yy+1)/4)
        if yy<1e4: m=ceil(sqrt(3*yy+4)/4);yy=4*(4*m*m-1)/3;v=.25
        W=z0*-expm1(C*log1p(-bp(v)))*(1-dl);return prog(n_,mul(2*C*m,ad(cut(n_,dl,e1,e2),U)),W,tag=tag,fw=fw)+C*v*yy*(dl+ex)/W
    ps=psi(nu)
    lk=lin(nu,1+e/l0,mul(2,Tp),'charge ',fw=om,C=md if rt=='key' else C) if 'L' in op else 0
    if rt=='key': v=max(min(bb,.25),1/N);W=z0*-expm1(C*log1p(-bp(v)))*(1-dl)/(1+e/l0);return ps/e+prog(nu,ad(mul(2*C*sqrt((3*v*N+1)/4),tK),cut(nu,dl,e1,e2)),W,4,ft=tK)+dl/W+lk
    o=ps/e+lin(nu,Np,mul(2,Tp))
    if pin: o+=P(-63)+lin(nu,2*(1+e/l0),mul(2,Tp),'named ',P(-63))
    return o+lk
def lev(S,x,L,rd,op,dep=None):
    N,Q,T,Tp,qc,qb,sb,tK=run(S,x,L,dep);om=S['om'];two=amp(16*N,mul(2,tK),512,rd);x2=amp(4*N,mul(2,tK),om,rd);x1=min(amp(N*N/2,mul(2,tK),512,rd),amp(4*sqrt(N),mul(2.5*sqrt(N),tK),512,rd))
    return x2+two+x1
def rest(S,x,L,rd,rt,op='',dep=None,**k):
    N,Q,T,Tp,qc,qb,sb,tK=run(S,x,L,dep);p=P(-S['gw'])
    return ((2*P(x)+sqrt(qb-Q))*P(-S['kap']/2)+sqrt(nres(qb,sb,P(18.65),p*P(13),4,dep)))**2+(29 if dep is None else 64)*sb*sb*qb*p,col(Tp,S['nm'],rd)+(col(Tp,S['om'],rd) if rt=='pins' else lev(S,x,L,rd,op,dep))
#  y, e, e2-e1, zeta, C, b, l, J, -lg delta, C' (key)
def opt(S,x,L,rd,rt,op='',**k):
    f=lambda p:eng(S,x,L,rd,p,rt,op,**k);j=bool(S['io'])
    v,p=min((f(s),s) for s in([P(c),*s[:4],g,s[4],s[5]-j,90,16] for c in range(12,-68,-4) for s in((.8,.05,.06,3,1,20),(.55,.04,.25,1,.3,18),(.3,.1,.3,1,.5,16)) for g in((.25,P(-12),P(-24),P(-40)) if rt=='key' else(.25,))))
    ix=[0,1,2,3,5,6,7,8,(1,3),(1,2)]+[4]
    for st in(4,2,1.4,1.15,1.4,1.1,1.04):
        go=True
        while go:
            go=False
            for i in ix:
                for g in(st,1/st):
                    r=list(p)
                    if type(i) is tuple: h=min(r[i[0]],r[i[1]])*(min(g,1.9)-1);r[i[0]]+=h;r[i[1]]-=h
                    elif i in(4,7): r[i]+=1 if g>1 else -1
                    else: r[i]*=g
                    w=f(r) if min(r)>0 else 9e99
                    if w<v*.999: v,p,go=w,r,True
    return v,p
def total(S,x,L,rd,rt,op='',fix=None,**k):
    r=sum(rest(S,x,L,rd,rt,op,**k))
    return r if r>1 else r+(eng(S,x,L,rd,fix,rt,op,**k) if fix else opt(S,x,L,rd,rt,op,**k)[0])
def level(S,L,rd,rt,op='',s0=.5,**k):
    hi=ceil((S['kap']-2+lg(s0))/2);st=1
    while hi>30 and total(S,hi,L,rd,rt,op,**k)>s0: hi-=st;st=min(st+1,3)
    if hi<=30: return '-'
    lo,hi=hi,hi+3
    for _ in range(8): m=(lo+hi)/2;lo,hi=(lo,m) if total(S,m,L,rd,rt,op,**k)>s0 else (m,hi)
    return floor(lo*(10 if k.get('dep') is None else 20))/10
J_=lambda l:' '.join(map(str,l));r1=lambda v:round(lg(v),1)
def row(a):
    nm,w,ld,rt,op=a;S=dict(SETS[nm],**w);L={**LOADS,**XL}[ld]
    return J_([nm,w,ld,rt,op,' | '.join(J_(level(S,L,rd,rt,op,s) for rd in RD) for s in(.5,2**-10,2**-20)),'| floor',J_(r1(min(total(S,z,L,rd,rt,op) for z in(20,30,38,46))) for rd in RD)])
def fix(a):   # premises and least bits for 2^-8 a line at fixed numbers
    nm,w,x,ld,rt,op,par=a;S=dict(SETS[nm],**w);L=LOADS[ld];g={};sh=P(-8);eng(S,x,L,'Y',par,rt,op,log_=g);eh=max(v*P(-k) for v,k in zip(S['ep'],S['b']));e=par[1];N,Q,T,Tp,qc,qb,sb,tK=run(S,x,L,None)
    f=lambda h:next((s for s in range(64,999) if h(s)<=sh),'-');cm_=lambda w_,u,v:[ceil(CAP+lg(w_*clp(u,v,999,r)/sh)) for r in'MD'];m0=1.0274*g['main']
    o=['fixed choice',nm,w,x,ld,rt,op,'main/q2e',round(1.002*m0/e/P(2*x)/eh,2),'kappa',r1(rest(S,x,L,'Y',rt,op)[0]),'T',r1(T[0]),'cells',ceil(S['gw']+lg(1.03*g['res']/e/sh))]
    for k in g:
        if k.endswith('rows'):
            for n_,u,v,wd,wl in g[k]:
                z=1.002/e
                o+=['|',k[:-4]+n_,r1(u[0]),r1(v[0]),r1(sh/z/wd),r1(sh/z/wl),'d',[f(lambda s:z*wd*clp(u,v,s,r)) for r in RD],'capacity M D',cm_(z*(wd+wl),u,v)]
        if k.endswith('fill'): te,t2,wn,wc=g[k];o+=['|',k,r1(te[0]),r1(t2[0]),r1(sh/wn),'find',r1(sh/wc),'h',[f(lambda s:wn*clp(te,t2,s,r)) for r in RD],'capacity M D',cm_(wn,te,t2),'find bits',[f(lambda s:wc*a2(te,s,r)) for r in RD[1:]]]
    return J_(o+['| names',[f(lambda s:a2(Tp,s,r)) for r in RD[1:]],'lev',[r1(lev(S,x,L,r,op)) for r in RD[1:]],'total',[r1(total(S,x,L,r,rt,op,fix=par)) for r in RD],'level',[level(S,L,r,rt,op,fix=par) for r in RD]])
def lay(a):
    nm,w,rt,op,g=a;S=dict(SETS[nm],**w);return J_(['layers',*a,*[[level(S,LOADS['caps'],r,rt,op,s,dep=d,gam=g) for d in(32,40,48)] for r in'PN' for s in(.5,2**-10)]])
def mix(a):   # most other (classical) work beside q = 2^x at 1/2
    nm,w,x,rt,op=a;S=dict(SETS[nm],**w);o=[]
    for r in RD:
        y=60
        while y<110 and total(S,x,(*LOADS['caps'],y+1),r,rt,op)<=.5: y+=1
        o.append(y if y>60 else'-')
    return J_(['mixed',*a,*o])
def size(S,be=21,ports=664):   # seven rounds, built layout: body bytes, calls, lanes
    t,nd=S['t'],S['lb']-1;w=[17536+ports,4*(13312+S['m']+1),5056,2496,10176,30160,28672];mc=ceil((w[0]+64*t+8)/136)+sum(ceil((v+72)/136) for v in w[1:])+17
    return sum(w)+28+t*(128*be+80+64*nd),mc+t*(be+1+nd),25*(mc+t*(be+1))-12*t+16*nd*t
def classical(S):   # classical readings L, L at 2^-20, P and C
    import classical as D;lf=D.leaf;D.leaf=lambda *a,**k:dict(lanes=0,l=S['l'],e=[-lg(v) for v in S['ep']]);Z=D.mk(S['t'],2,S['b'],S['d']//8,S['om'],S['nm'],32 if S['gw']==256 else 64,S['gw']//8,S['kap'])
    o=D.bits(Z,'L'),D.bits(Z,'L',2**-20),D.bits(Z,'P'),D.bits(Z,'C');D.leaf=lf;return o
def show(jobs):   # jobs: (function, argument); env JOBS sets the number of processes
    from multiprocessing import Pool
    with Pool(int(os.environ.get('JOBS',4))) as p:
        for r in p.imap(_go,jobs): print(r,flush=True)
def _go(a): return a[0](a[1])
