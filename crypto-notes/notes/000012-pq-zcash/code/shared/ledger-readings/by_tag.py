# The bound of flat_bound.py with calls of the hash counted by tag: ideal query readings R, Y, M; no time.
# A cost is (runs, readers, calls of Seek); n(c,k) counts the queries that can ask part k. Route dev: approvals by a device that proves, 2^40 accounts.
# Load: N lg forms, u units a call, mu factor on honest work, W lg scanning addresses, A lg approvals, dev signer, Y lg other work, union: no tags.
from math import *
import os
from flat_bound import lg,P,SETS,bp,show
RD=os.environ.get('RD','RYM')
ad=lambda *a:tuple(map(sum,zip(*a)));mul=lambda k,a:(k*a[0],k*a[1],k*a[2]);X={}
DEV={'sha2':P(7),'sha2x16':P(10.5),'shake16':P(16.9),'s16':P(10.5)}   # blocks of one approval; those for 16 inputs are counted in quantum-ledger-reductions-memos/readings/tag_counts.py
def setload(S,x,L):
    key=(id(S),x,tuple(sorted(L.items())))
    if X.get('key')==key: return
    g=L.get;N=P(L['N']);mu=g('mu',1);u=g('u',1);W=P(g('W',-99));A=P(g('A',-99));dev=g('dev','sha2');c=8 if dev[-2:]=='16' else 1;q=P(x)+P(g('Y',-99));b,l,t=S['b'],S['l'],S['t'];tr=sum(P(v) for v in b)
    H={i:N*mu*(P(v)+16) for i,v in enumerate(b)};H.update({('l',j):N*mu*(l/2**j+8*t) for j in range(S['lb'])})
    H.update(cm=N*(mu*128+W)+4*c*A,nm=N*mu*P(13)+2*A,st=N*mu*8,all=N*(mu*(tr+P(18.2))+7*W)+32*c*A)
    if S.get('dev'): H.update({i:A*P(v)*g('tm',1)+N*16 for i,v in enumerate(b)});H.update({('l',j):A*l/2**max(j-1,0)+N*8*t for j in range(S['lb'])});tr,l=P(21.32),P(16);H['all']+=N*tr
    pa=g('pa',(0,0));H['oth']=H['all']-N*mu*tr+A*3*S['l']*bool(S.get('dev'));H['all']+=A*pa[0]   # oth: tags compared on 64 B, less st (no digest tag)
    H['x1']=H['oth']
    if g('union'): H={k:H['all'] for k in H}
    cap=N*(mu*(tr+46*l+P(19))+26*W)+A*(DEV[dev]+pa[1])
    X.clear();X.update(key=key,H=H,q=q,u=u,cap=cap,R=N*P(11),Rc=N*P(13.3),seek=g('seek'),mu=mu,Y2=2*P(g('Y',-99)),off=A*(P(16.9)-P(11.2))*bool(g('wire')),once=g('once'),pin=g('pin'),lf=bool(S.get('dev')))
def n(c,k,rd):
    h=X['H'][k]+P(17);sk=c[2] if k=='st' or X['seek'] else 0
    if rd=='M': return nc((c[0],c[1],sk))-(0 if lng(k) else X['u']*c[0]*X['off'])   # off: the signer's one-block calls, wired off one-block parts
    return X['u']*(c[0]*(X['q']+h)+c[1]*X['R']+sk)+2
lng=lambda k:not(k in('st','x1') or k=='cm' and not X['pin'] or type(k) is tuple and k[1]>X['lf'])   # parts with long inputs; others take the one-block bound
nc=lambda c:X['u']*(c[0]*(X['q']+X['cap'])+c[1]*X['Rc']+c[2])
a2=lambda c,s,rd,k:P(lg(4/3)+3*lg(n(c,k,rd))-s) if rd!='M' else 1.34*(P(1.5*lg(n(c,k,rd))-s/2)+P(1.5*lg(nc(c))-256)*lng(k))**2   # M: only Seek wired
col=a2
find=lambda c,s,rd:(a2(c,s,rd,'cm') if s<512 else 0)+a2(c,512,rd,'oth')+(a2(c,512,rd,'st') if c[2] else 0)
def clp(c1,c2,s,rd,k):
    if rd=='R': return P(1.5*lg(n(c1,k,rd)+n(c2,k,rd))-s/2)
    if X['once']: c1=c2=ad(c1,c2)   # one time for both stages
    b=sqrt(a2(c1,s,rd,k)+2*P(-s));u=3.03*n(c2,k,rd)*P(-s/2) if rd!='M' else 1.74*n(c2,k,rd)*(P(-s/2)+P(lg(nc(c1)+nc(c2))/2-256)*lng(k));return b*b+6*b*u+3*u*u
amp=lambda y,t,s,rd,k:y*col(t,s,rd,k)
def run(S,x,L):
    setload(S,x,L);N=P(L['N']);Y=P(L.get('Y',-99));return N,P(x),(1,0,0),(1,1,0),(P(L['A'])*L.get('tm',1) if S.get('dev') else X['mu']*N)*sum(P(b) for b in S['b'])+Y,(5,5,pi/2*P(128))
def lev(S,x,L,rd,op):
    N,Q,T,Tp,qc,tK=run(S,x,L);om=S['om'];two=amp(16*N,mul(2,tK),512,rd,'st');x2=amp(4*N,mul(2,tK),om,rd,'cm');x1=min(amp(N*N/2,mul(2,tK),512,rd,'x1'),amp(4*sqrt(N),mul(2.5*sqrt(N),tK),512,rd,'x1'))
    return x2+two+x1
def rest(S,x,L,rd,rt,op=''):
    N,Q,T,Tp,qc,tK=run(S,x,L);p=P(-S['gw']);h=N*X['mu']*P(22.5);qn=2*Q+X['Y2']+h;h+=X['Y2']/2
    return ((2*Q+sqrt(h))*P(-S['kap']/2)+4*((2*Q+X['Y2']+N*X['mu']*16)*P(6.5)+h)*sqrt(p*(Q+h)))**2+3.6*qn**3*p,min(col(Tp,S['nm'],rd,'nm'),1.34*(P(1.5*lg(n(Tp,'x1',rd))-S['nm']/2)+P(1.5*lg(n(Tp,'x1',rd)*nc(Tp))-256))**2 if rd=='M' else 9)+(col(Tp,S['om'],rd,'all') if rt=='pins' else lev(S,x,L,rd,op))
def eng(S,x,L,rd,par,rt,op=''):
    y,e,de,z,C,bb,l0,J,dl=par;N,Q,T,Tp,qc,tK=run(S,x,L);ep,b,l,t,io,lb,d,om=(S[k] for k in('ep','b','l','t','io','lb','d','om'));Tc=mul(2,T)
    E=rt not in('key','dev');N0=1 if rt=='dev' else N;Lam2=(2*P(x)+sqrt(qc+len(b)*N))**2;pin=rt=='pins';res=16*(N if pin else 1)*P(-S['gw'])*(2*Q+X['Y2']+N*X['mu']*P(22.5 if pin else 5))**2*(Q+qc);dl=P(-max(dl,9))
    def psi(nu):
        a=[1+sqrt(nu*v/(1+l0)) for v in ep];eb=max(P(-k)*((sqrt(v)+sqrt((1+l0)/nu))**2+E*(i==io)/nu) for i,(v,k) in enumerate(zip(ep,b)));tm=min(P(k)*eb/u for k,u in zip(b,a));K0=1.25/sqrt(tm)+3
        g=lambda u,v:(rt=='dev')*sum(a)*clp(u,v,512,rd,'cm')+N0*sum(a[i]*clp(u,v,d,rd,i)+sum(a[i+1:])*clp(u,v,512,rd,i) for i in range(len(b)));p0=Lam2*eb+max(a)*res
        tg=mul(K0+1 if 'K' in op else 1.25*sqrt(nu)+4,Tc);v=1.0274*p0+g(mul(2,Tp),tg)
        return 1.002*v
    nu=y/max(zip((v*P(-k) for v,k in zip(ep,b)),ep))[1];e1=e+P(-10);e2=e1+de
    u0=1.63**-J;z1=t*u0;F,G=J*J*l,J*l
    z0=1-e2-z1-z-P(-9);fl=3.55*F/z+P(12)*(J+2);Np=N0*(1+e/l0)
    if e>3*l0 and rt in('key','dev') or z0<.004 or de<.002 or nu<P(40) or z/2.25/G>u0/1000 or not io and sqrt(nu)*ep[0]/l>P(-10): return 9e99
    cut=lambda n_,dd,u,v:mul(9/16*(sqrt(n_)*log(36/dd)/(sqrt(v)-sqrt(u))+16)+2,Tc);fw=om if rt=='pins' else 512
    def prog(n_,ent,W,k=1,fw=fw,ft=Tp):   # Fill and Find after an entry of cost ent, weight 1/W; route dev adds honest work at the caps, 2^38 forms of 2^29 units
        te=ad(ent,mul(fl*sqrt(n_),Tc));t2=mul(12.7*G/z*sqrt(n_),Tc)
        return (1.63*J*sum(clp(te,t2,512,rd,('l',j)) for j in range(lb))+k*find(ad(te,ft),fw,rd)+(4/3*C*4*P(40)*(P(-511)+P(2*lg(te[0]*(Q+P(38+29)+P(L['A'])*(P(14)+4096*sum(map(P,b)))))-428)) if rt=='dev' else 0))/W
    def lin(n_,yy,U,ex=0,fw=fw):
        yy=max(yy,4);v=max(min(bb,.25),1/yy);m=sqrt((3*v*yy+1)/4)
        if yy<1e4: m=ceil(sqrt(3*yy+4)/4);yy=4*(4*m*m-1)/3;v=.25
        W=z0*-expm1(C*log1p(-bp(v)))*(1-dl);return prog(n_,mul(2*C*m,ad(cut(n_,dl,e1,e2),U)),W,fw=fw)+C*v*yy*(dl+ex)/W
    ps=psi(nu)
    lk=lin(nu,1+e/l0,mul(2,Tp),fw=om) if 'L' in op else 0
    if rt=='key': v=max(min(bb,.25),1/N);W=z0*-expm1(C*log1p(-bp(v)))*(1-dl)/(1+e/l0);return ps/e+prog(nu,ad(mul(2*C*sqrt((3*v*N+1)/4),tK),cut(nu,dl,e1,e2)),W,4,ft=tK)+dl/W+lk
    o=ps/e+lin(nu,Np,mul(2,Tp))
    if pin: o+=P(-63)+lin(nu,2*(1+e/l0),mul(2,Tp),P(-63))
    return o+lk
#  y, e, e2-e1, zeta, C, b, l, J, -lg delta
def opt(S,x,L,rd,rt,op=''):
    f=lambda p:eng(S,x,L,rd,p,rt,op);j=bool(S['io'])
    v,p=min((f(s),s) for s in([P(c),*s[:4],g,s[4],s[5]-j,90] for c in range(12,-68,-4) for s in((.8,.05,.06,3,1,20),(.55,.04,.25,1,.3,18),(.3,.1,.3,1,.5,16)) for g in((.25,P(-12),P(-24),P(-40)) if rt=='key' else(.25,))))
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
def total(S,x,L,rd,rt,op=''):
    r=sum(rest(S,x,L,rd,rt,op))
    return r if r>1 else r+opt(S,x,L,rd,rt,op)[0]
def level(S,L,rd,rt,op='',s0=.5):
    hi=ceil((S['kap']-2+lg(s0))/2);st=1
    while hi>30 and total(S,hi,L,rd,rt,op)>s0: hi-=st;st=min(st+1,3)
    if hi<=30: return '-'
    lo,hi=hi,hi+3
    for _ in range(8): m=(lo+hi)/2;lo,hi=(lo,m) if total(S,m,L,rd,rt,op)>s0 else (m,hi)
    return floor(lo*10)/10
J_=lambda l:' '.join(map(str,l));r1=lambda v:round(lg(v),1)
