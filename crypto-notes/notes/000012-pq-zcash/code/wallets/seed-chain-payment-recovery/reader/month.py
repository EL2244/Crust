# month.py RATE DAYS ACTS : a generated chain; restore from seed, then the same days as 4 Syncs a day.  Real feed, rows and tests; rows are rebuilt on demand (ideal box), their bytes are the private read's sizes on whole-epoch tables
from sync import *
import sync as sy,random,collections
r,D,acts=float(sys.argv[1]),int(sys.argv[2]),float(sys.argv[3]); Real(); rd=sy.rd; setup(ledger=int(os.environ.get('LEDGER',2))); C.c_int.in_dll(L,'SP').value=910; H0=8704; B0=H0-128; NU=144*D; rn=random.Random(2); U=random.Random(7).randbytes; E=r*307200; RR=dict(zip('AFH',{1:(2048,2048,2048),10:(8192,4096,4096),30:(16384,8192,4096)}[r])); NB={t:-(-int(x)//RR[t]) for t,x in (('A',E*(1.25,1.353)[P.ledger-1]),('F',E*(.4,.42)[P.ledger-1]),('H',E*4.2/24))}; RR['R']=2048; NB['R']=-(-int(E*4.2/24)//(2048*router_width(int(E*4.2/24))))
A=[d.Acct(b'reader',i) for i in range(8)]; oth=d.Acct(b'other'); inj={}; T_=d.Rec(A[0])
class St:
    rt=lambda s,b:H(1,N(b)); anc=lambda s,b:(ep(b),H(1,N(b)),Z,Z)
def fake(a): J=N(rn.getrandbits(50),0,0,1); ps,rc=U(32),U(32); return dict(J=J,psi=ps,rcm=rc,v=10**8,cm=d.cmv(rc,a.own(J)[2],ps,10**8))
def line(to,ks,v):
    if not ks or rn.random()<.2: return dict(v=v,text=b'f',s=to.addr(rn.getrandbits(56))[0],i=rn.randrange(32))
    return dict(v=v,text=b't',**rn.choice(ks))
for i,h in enumerate(sorted(rn.sample(range(H0+1,H0+8*NU),int(2*acts*D)))):
    b=(h-11)//8*8; ns=sorted((y for m,y in T_.notes.items() if m not in T_.spent and y['h']<b),key=lambda y:y['h']); two=rn.random()<.05
    if rn.random()<.5 and len(ns)>1: p=d.plan(A[0],St(),b,ns[:1]+ns[-1:]*(len(ns)>8),[line(oth,[dict(ch=c,ph=p) for c,p in T_.out.items()],40000) for _ in range(1+two)],U(8))
    else: a=d.Acct(b'p%d'%i); p=d.plan(a,St(),b,[fake(a)],[line(A[0],[dict(ch=c,ph=v[2]+d.hrof(A[0].addr(I(v[1][:8]))[0])) for c,v in T_.keys.items()],10**7)],U(8),c=1+two)
    y=inj[h]=d.form(p,b)[0]; T_.block(h,[(0,[d.View(y,j) for j in range(len(y.A))])])
bl=S(int(8*(75*r*1000+60000))); nc=int(700*r+300)
def blob(k):
    L.seed(C.c_uint64(k)); q=random.Random(k); p=0; pub=b''; n=C.c_uint32()
    for h in range(8*k,8*k+8):
        x=b''.join(B(len(z),4)+y.pin+z for y in [inj[h]] for z in [y.bytes()]) if h in inj else b''; C.memmove(C.byref(bl,p+4),x,len(x)); l=L.gen_block(C.byref(bl,p+4+len(x)),h,C.c_double(75*r),0,I8(0),1,C.byref(n)); m=n.value+bool(x); C.memmove(C.byref(bl,p),B(m,4),4); p+=4+len(x)+l
        g=-(-m//910); C.memmove(C.byref(bl,p),B(g,4)+q.randbytes(32*g)+B(0,4),8+32*g); p+=8+32*g; pub+=b''.join(B(h%8,1)+B(10**5,8)+q.randbytes(8)+bytes(4)+q.randbytes(64) for _ in range(3+int(.75*r+q.random())))
    return pub
class Big:
    def __init__(s):
        s.u={}; s.h={}; s.fr={}; s.tip=H0+8*NU+3; sw=int(E*4.2); z=S(32*(sw+48)); L.sorted_words(C.byref(z,32),I8(sw)); s.f=mkfile(z,sw,Z,0,1); del z; s.c={-1:Z}
        for f in range(s.tip>>12): L.cap_check(I8(sw),s.f['cap'],s.c[f-1],f,Z); s.c[f]=bytes((C.c_char*32).in_dll(L,'CF'))   # one file's words serve every epoch
        fr=S(U(1056),1056); st=V(L.st_new()); o=S(32); s.o={}; z=dict(F=0,A=0)
        for k in range(B0//8,H0//8+NU+1):
            s.fr[8*k]=fr.raw; u=s.u[k]=build(st,bl,k,blob(k),nc,rows=0); pa,pf=(C.c_uint32*nc)(),(C.c_uint32*nc)(); L.places(u['c'],u['n'],pa,pf); z=dict(F=0,A=0) if k%512==0 else z; s.o[k]=z; z=dict(F=z['F']+pf[u['n']],A=z['A']+pa[u['n']]); del u['c']
            for i,h in enumerate(range(8*k,8*k+8)):
                if h==B0: L.fr_root(fr,C.c_uint64(h),o); prev=s.h[h-1]=Z+H(17,N(ep(h)),o.raw,*s.anc(h)[2:])+Z+N(h-1)
                L.fr_push(fr,C.c_uint64(h),u['roots'][32*i:32*i+32]); L.fr_root(fr,C.c_uint64(h+1),o); prev=s.h[h]=H(62,prev)+H(17,N(ep(h+1)),o.raw,*s.anc(h+1)[2:])+u['heads'][32*i:32*i+32]+N(h)
        MINED.update(s.h.values()); TRUE.update(s.h[8*k+7]+dig(u['pub']) for k,u in s.u.items())
    def rows(s,k):
        pv=[]
        for j in range(k-15,k): l=s.u[j]['list']; c=(Cut*nc)(); pv.append((c,L.dec(l+bytes(16),I8(len(l)),j,c,nc,(C.c_int*3)())))
        st=flagst(pv,k); u=build(st,bl,k,blob(k),nc,cap=int(nc*1.5)); L.st_free(st); assert u['list']==s.u[k]['list']; return u
    unit=lambda s,k:s.u[k]; anc=lambda s,n:(ep(n),0,s.c[ep(n)-1],N(n)); file=lambda s,f:s.f; rec=lambda s,f:s.c[f]; hdrs=lambda s,a,b:[s.h[h] for h in range(a,b)]; front=lambda s,a:[s.fr[a][32*i:32*i+32] for i in range(32)]; __len__=lambda s:s.tip
class Srv(Server):
    off=lambda s,k:s.n.o[k]
    def ask(s,t,pl):
        t0=time.time(); f=s.n.f
        if t[0]=='H': o=[f['H'][p*RW:p*RW+RW] for p in pl]
        elif t[0]=='R': o=[f['rt'][5*f['m']*p:min(5*f['m']*(p+1),5*f['nr'])].ljust(5*f['m'],b'\xff') for p in pl]
        else:
            ks=range(max(512*t[1],B0//8),min(512*t[1]+512,s.tip//8)); u={}; o=[]
            for p in pl: k=ks[bisect.bisect(ks,p,key=lambda k:s.n.o[k][t[0]])-1]; u[k]=u.get(k) or s.n.rows(k)[t[0]]; p-=s.n.o[k][t[0]]; o.append(u[k][p*RW:p*RW+RW])
        s.sec+=time.time()-t0; return o
class Box:
    def read(s,srv,t,pl,z): k=len(pl); x=t[0]; return (srv.ask(t,pl),)+(rd.L.gt_up(RR[x],NB[x])*k,rd.L.gt_down()*k+8192+NB[x])
n=Big(); print('ledger',P.ledger,'rate',r,'days',D,'acts',acts,'notes',len(T_.notes),'unspent',len(T_.notes)-len(T_.spent),'links',len(T_.keys),'tables',RR,NB,flush=True); R=Reader(A,Box(),U(32*25))
def show(nm,tr,dn,up,tm,ok): c=collections.Counter((x[0][0],x[1]) for x in tr if isinstance(x[0],tuple)); print(nm,'exact',ok,'passes',sum(isinstance(x[0],int) for x in tr),'trips',sorted(c.items()),'\n  MB',{k:round((dn[k]+up[k])/1e6,2) for k in dn},'sum %.1f, a day %.2f, a year %.2f GB'%((sum(dn.values())+sum(up.values()))/1e6,(sum(dn.values())+sum(up.values()))/1e6/D,(sum(dn.values())+sum(up.values()))/1e9*365/D),flush=True); print(nm,'client s',{k:round(v,2) for k,v in tm.items()},file=sys.stderr)
c,tr,st=R.sync(blank(H0),Srv(n)); show('restore '+st,tr,R.dn,R.upb,R.t,R.recs(c)[0].state()==T_.state()); import pickle; print('  cache KB',{k:round(len(pickle.dumps(v))/1e3) for k,v in c.items() if k in('ends','roots','rows','ev','fr','hh')},'keys at 48 B',sum(48*v[1] for v in c['keys'].values())//1000)
c=R.sync(blank(H0),Srv(n,H0+3))[0]; TR=[]; z=[collections.Counter() for _ in range(3)]; tip=H0+3; S_=collections.Counter()
while tip<n.tip:
    tip=min(n.tip,tip+rn.randint(96,480)); c,tr,st=R.sync(c,Srv(n,tip)); TR+=tr; S_[st]+=1
    for a,b in zip(z,(R.dn,R.upb,R.t)): a.update(b)
show('syncs %s'%dict(S_),TR,*z,R.recs(c)[0].state()==T_.state())
