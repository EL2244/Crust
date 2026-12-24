# Quantum bound of the flat design on the joint sets, routes key and read. Ideal-model readings.
# Keys of a set beside those of flat_bound: nf bits of a keyed file node, kk bits of its key.
import os,sys
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../ledger-readings'))
from math import *
import flat_bound as B
from flat_bound import lg,P,ad,mul,bp,col,clp,nres,run,LOADS,XL,SETS,total,J_,r1
def hit(c,S,rd,dep=None):   # a second input on a keyed file node
    nb=S.get('nf')
    if not nb: return 0
    if dep is not None: return (P(lg(1.74)+lg(c[1])-nb/2)+P(lg(5.7)+lg(c[1])+lg(c[0])/2-256))**2
    t=lg(c[0])+(rd=='D');return (P(lg(1.74)+t-nb/2)+P(lg(4.7)+1.5*t-S.get('kk',512)/2))**2
def eng(S,x,L,rd,par,rt,op='',dep=None,gam=None):
    y,e,de,z,C,bb,l0,J,dl,md=par;N,Q,T,Tp,qc,qb,sb,tK=run(S,x,L,dep);ep,b,l,t,io,lb,d,om=(S[k] for k in('ep','b','l','t','io','lb','d','om'));Tc=mul(2,T)
    E=rt!='key';Lam2=(2*P(x)+sqrt(qc+len(b)*N))**2;res=nres(qb,sb,66/80,(gam or 1)*P(-S['gw']),min(b),dep);dl=P(-max(dl,9))
    nu=y/max(zip((v*P(-k) for v,k in zip(ep,b)),ep))[1];e1=e+P(-10);e2=e1+de
    u0=1.63**-J;F,G=J*J*l,J*l;z0=1-e2-t*u0-z-P(-9);fl=3.55*F/z+P(12)*(J+2)
    if z0<.004 or de<.002 or rt=='key' and e>3*l0 or nu<P(40) or z/2.25/G>u0/1000 or not io and sqrt(nu)*ep[0]/l>P(-10): return 9e99
    a=[1+sqrt(nu*v/(1+l0)) for v in ep];eb=max(P(-k)*((sqrt(v)+sqrt((1+l0)/nu))**2+E*(i==io)/nu) for i,(v,k) in enumerate(zip(ep,b)));tm=min(P(k)*eb/u for k,u in zip(b,a));K0=1.25/sqrt(tm)+3
    wd,wl=N*sum(a),N*sum(i*u for i,u in enumerate(a));g=lambda u,v:wd*clp(u,v,d,rd)+wl*clp(u,v,512,rd);p0=Lam2*eb+max(a)*res
    ps=1.0274*p0+g(mul(2,Tp),mul(K0+1 if 'K' in op else 1.25*sqrt(nu)+4,Tc))
    ps*=1.002;cut=mul(9/16*(sqrt(nu)*log(36/dl)/(sqrt(e2)-sqrt(e1))+16)+2,Tc)
    def prog(ent,W,k=1,files=1,fw=512,ft=Tp):   # Fill and Find after an entry of cost ent, weight 1/W
        te=ad(ent,mul(fl*sqrt(nu),Tc));t2=mul(12.7*G/z*sqrt(nu),Tc)
        return (1.63*J*lb*clp(te,t2,512,rd)+k*col(ad(te,ft),fw,rd)+files*hit(ad(te,Tp),S,rd,dep))/W
    def lin(yy,files=1,fw=512,C=C):
        yy=max(yy,4);v=max(min(bb,.25),1/yy);m=sqrt((3*v*yy+1)/4)
        if yy<1e4: m=ceil(sqrt(3*yy+4)/4);yy=4*(4*m*m-1)/3;v=.25
        W=z0*-expm1(C*log1p(-bp(v)))*(1-dl);return prog(mul(2*C*m,ad(cut,mul(2,Tp))),W,files=files,fw=fw)+C*v*yy*dl/W
    lk=lin(1+e/l0,0,om,md if rt=='key' else C) if 'L' in op else 0
    if rt=='key': v=max(min(bb,.25),1/N);W=z0*-expm1(C*log1p(-bp(v)))*(1-dl)/(1+e/l0);return ps/e+prog(ad(mul(2*C*sqrt((3*v*N+1)/4),tK),cut),W,4,ft=tK)+dl/W+lk
    return ps/e+lin(N*(1+e/l0))+lk
B.eng=eng
def level(S,L,rd,rt,op='',s0=.5,**k):   # lg queries at which the bound is s0
    hi=ceil((S['kap']-2+lg(s0))/2);st=1
    while hi>30 and total(S,hi,L,rd,rt,op,**k)>s0: hi-=st;st=min(st+1,3)
    if hi<=30: return '-'
    lo,hi=hi,hi+3
    for _ in range(9): m=(lo+hi)/2;lo,hi=(lo,m) if total(S,m,L,rd,rt,op,**k)>s0 else (m,hi)
    return floor(lo*100)/100
def mk(ep,b,t,d,om,kap,l=65536,lb=11,nm=255,**w): return dict(dict(ep=[P(-e) for e in ep],b=b,l=l,t=t,io=len(b)-2,lb=lb,kap=kap,d=8*d,om=8*om,nm=nm,gw=256),**w)
B7=[18]*6+[20];EA=[119.5,125,119.7,120.7,115.6,116,111.5];EW=[119.46,125,119.7,120.7,115.6,113.2,110.95];CH=(.5,2**-10,2**-20,2**-30)
W=mk(EW,B7,62,59,60,134,l=63488,nm=254);A=mk(EA,B7,59,59,60,133)
def cells(nm,S,op,ld='caps',rds='RYMD',rts=('key','read'),ch=CH):   # levels by chance and reading, best route; lg floor by reading
    L={**LOADS,**XL}[ld];f=lambda rd,s:max([v for rt in rts for v in[level(S,L,rd,rt,op,s)] if v!='-'] or['-'])
    return J_([nm,op,ld,rds,'|',' | '.join('2^%d: '%lg(s)+J_(f(rd,s) for rd in rds) for s in ch),'| floor',J_(r1(min(total(S,z,L,rd,rt,op) for z in(20,30,38,46) for rt in rts)) for rd in rds)])
def layers(nm,S,op):   # lg of queries times depth at depths 2^32, 2^40, 2^48; readings P, N at 1/2, 2^-10
    return J_([nm,op,'layers',*[[floor(20*level(S,LOADS['caps'],r,'key',op,c,dep=d)+1e-9)/10 for d in(32,40,48)] for r in'PN' for c in(.5,2**-10)]])
def job(a): return a[0](*a[1:])
def show(J):
    from multiprocessing import Pool
    with Pool(int(os.environ.get('JOBS',2))) as p:
        for r in p.imap(job,J): print(r,flush=True)
