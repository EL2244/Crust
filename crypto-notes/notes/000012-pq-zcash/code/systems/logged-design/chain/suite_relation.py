# clauses of the relation, Tie, phi: honest provers on false inputs
ins=lambda X,re=1:[i for w in X for i in w['in'] if i['re']==re]; zo=lambda:owf(rb(32),to(dz)['pk'])
def Rv(n,rule,p,ed,H=Zh,w=W,lb='l',fit={},**k):
    def e(f,X):
        r=ed(f,X); r=r if type(r) is Form else f; r=r if fit is None else refit(r,X,**fit)
        for i in ins(X)*(rule=='r.path'): i['rd']=[w.F.file(y).read(name(yf(1,i['kx'],i['c'],y))) for y in range(i['b'],ix(f.l))]      # true reads for the new name
        return r
    Pv(n,rule,lambda:ways(w,zrel(H,p,w.F,e,**k)),lb)
p2,p1,p4,p6,pd=zp(NZ[:2]),zp(NZ[:1]),zp(NZ[:3],n=4),zp(NZ[:2],n=6),zp([],tin=[cz])
pos('twin: refit with no change',lambda:all(not ways(W,zrel(Zh,p,S,refit)) for p in(p1,p4,pd)))
def up(X,g,j,d): X[g]['vo'][j]=(X[g]['vo'][j]+d)%2**64; X[g]['w']=(X[g]['w']+d*(j<1))%2**64
Rv('mint: output raised','r.sm',p2,lambda f,X:up(X,0,1,50)); Rv('mint: in group 1','r.sm',p4,lambda f,X:up(X,1,0,50)); Rv('mint: sums not chained','r.sm',p4,lambda f,X:up(X,1,1,50),fit=dict(sm=0))
def lie(f,X,a,b,g=0): f=refit(f,X); X[g]['thp']=X[g]['thp'][:a]+b+X[g]['thp'][a+len(b):]; return f
Rv("mint: false sm' at the ring link",'t.ap',p4,lambda f,X:(up(X,1,1,50),lie(f,X,32,le(0)))[1],fit=None); Rv("mint: false sm', one group",'t.ap',p2,lambda f,X:(up(X,0,1,50),lie(f,X,32,le(0)))[1],fit=None)
Rv('mint: negative output','r.vout',p4,lambda f,X:(up(X,0,1,-50),up(X,1,1,50))); Rv('mint: output of 2^51','r.vout',zp(NZ[:1],[(to(dz),LIM-1,b'')],tin=czb,tout=[(dz.tkey(4),V0+9)]),lambda f,X:(up(X,0,1,1),up(X,0,0,-1)))
Rv('mint: negative w at g > 0','r.w r.vout',p4,lambda f,X:(up(X,1,0,-50),up(X,1,1,50))); Rv('mint: dummy with value','r.dv',p1,lambda f,X:(ins(X,0)[0].update(v=50),up(X,0,1,50)))
Rv('mint: input value + 2^51','r.vin',p4,lambda f,X:(ins(X)[0].update(v=V0+LIM),up(X,0,1,LIM//2),up(X,1,1,LIM//2))); Rv('mint: input value raised','r.path',p1,lambda f,X:(ins(X)[0].update(v=V0+9),up(X,0,1,9)))
Rv('mint: note off chain','r.path',p1,lambda f,X:ins(X)[0].update(rcm=rb(32))); Rv('mint: other place','r.path',p1,lambda f,X:ins(X)[0].update(pos=ins(X)[0]['pos']^1)); Rv('mint: fee not paid','r.v0',p1,lambda f,X:X[0]['vo'].__setitem__(0,X[0]['w']))
for x in range(4): Rv('mint: cm %d on another value'%x,'r.cm%d'%(x%2),p4,lambda f,X:f.but(cm=[cmf(zo(),f.al[x//2],x%2,99) if i==x else c for i,c in enumerate(f.cm)]),fit=None)
Rv('cm under another al','r.cm1',p4,lambda f,X:f.but(cm=f.cm[:3]+[cmf(X[1]['ow'][1],f.al[0],1,X[1]['vo'][1])]),fit=None); Rv('value into the off slot','r.cm1',zp(NZ[:1],n=3),lambda f,X:(up(X,1,1,5),up(X,0,0,-5)))
Rv('cap above w','r.cap',p1,lambda f,X:X[0].update(cap=X[0]['w']+1)); Rv('birth 4,096','r.b r.path',p1,lambda f,X:ins(X)[0].update(b=4096,rd=[])); Rv('lmax 2^56','r.lm',p1,lambda f,X:X[0].update(lm=2**56))
po=zp([old]); bo=era(old['t']); nfo=Zh.nf(old,bo); near=lambda d:S.file(bo).read(le(num(nfo)+d,32)); rd=lambda X,r:ins(X)[0]['rd'].__setitem__(0,r)
Rv('double: gap above the name','r.lo',po,lambda f,X:rd(X,near(1))); Rv('double: gap below the name','r.hi',po,lambda f,X:rd(X,near(-1))); Rv('double: read of the empty file','r.top',po,lambda f,X:rd(X,IDLE[1])); Rv('double: read marked idle','r.top',po,lambda f,X:rd(X,IDLE[0]))
Rv('double: reads left out','r.read',po,lambda f,X:ins(X)[0].update(rd=[])); Rv('double: late birth','r.path',po,lambda f,X:ins(X)[0].update(b=ix(f.l),rd=[])); Rv('double: file without the name','r.top',po,lambda f,X:rd(X,File([],bo).read(nfo)))
Rv('double: other nk','r.path',zp([now]),lambda f,X:(ins(X)[0].update(nk=rb(32)),refit(f,X),[rd(X,S.file(bo).read(name(yf(1,i['kx'],i['c'],bo)))) for i in ins(X)]))
fake=lambda f,d:f.but(nf=[[name(rb(64)) for y in x] if k==d else x for k,x in enumerate(f.nf)])
Rv('double: names not the ports','t.y0',zp([now]),lambda f,X:fake(f,0),fit=None); Rv('double: second names not the ports','t.y1',zp(NZ[:1],w=W2),lambda f,X:fake(f,1),w=W2,fit=None); Rv('names swapped','t.y0',p2,lambda f,X:f.but(nf=[f.nf[0][::-1]]),fit=None)
def offin(f,X): i=ins(X)[0]; a=[y for w in X for y in w['in'] if y is not i][:2]; X[0]['in'],X[1]['in']=a,[dict(a[0],s=rb(32)),i]
Rv('double: real input in the off slot','t.y0',zp([now],n=3),offin)
# theft: the adversary holds the victim's view (file, vr, Y, uw) and other keys
pa,pa4,pa6=[A.plan(S,[(to(dz),V0//2,b'')],rb(32),ins=NA[:1],n=n) for n in(2,4,6)]; Tv=lambda n,rule,p,ed,H=A,own=(),**k:Rv('theft: '+n,rule,p,ed,H=H,own=own,**k); no=lambda f,X:0; sa=lambda X,pl,st=None,H=A:seats(X,pl,H.a,H.key,st)
Tv('approval by another key (phi)','s.ap',pa,no,lb='n'); Tv('approval of another m, same k','vcover.ap',pa,lambda f,X:X[0].update(k=HP[0][1].k[0]),aps={0:HP[0][1].ap[0]},lb='n'); Tv('approval beside an unrelated leaf','vcover.ap',pa,no,aps={0:HP[1][1].ap[0]},lb='n')
Tv('filler approval moved to the seat','vcover.ap',pa4,no,aps={0:pa4.ap[1]},lb='n'); Tv('own key in the seat','r.seat',pa,lambda f,X:X[0].update(Y=Fz(pa.zs[0]))); Tv('other uw','r.seat',pa,lambda f,X:X[0].update(uw=rb(64)),own=None)
def unseat(X,p): X[0]['Y']=Fz(p.zs[0])
Tv('no seat on','r.end',pa,lambda f,X:(sa(X,[None]),unseat(X,pa))); Tv('no seat on, ring','r.end',pa4,lambda f,X:(sa(X,[None]*2),unseat(X,pa4))); Tv('no seat, state says done','t.a',pa,lambda f,X:(sa(X,[None],{0:(0,0)}),unseat(X,pa)))
Tv("no seat, false rem'",'t.ap',pa4,lambda f,X:(sa(X,[None]*2),unseat(X,pa4),lie(f,X,40,le(0)))[2],fit=None); Tv('seat past R','r.R',pa6,lambda f,X:(sa(X,[None,None,0]),unseat(X,pa6)))
def ownfile(X,gs):
    for g in gs: X[g].update(rp=Zh.a.rp,hv=Zh.a.hv)
Tv('own file over the note','r.path',pa,lambda f,X:(ownfile(X,[0]),X[0].update(Y=Fz(pa.zs[0]),uw=Z,**dict(zip(('rp','pp'),(lambda t:(t[0],t[1][0]))(ptree({0:kleaf(Fz(pa.zs[0]),Z)}))))),refit(f,X),[rd(X,S.file(bo).read(name(yf(1,i['kx'],i['c'],bo)))) for i in ins(X)]))
def link(f,X):
    i=ins(X)[0]; a=ins(X,0); X[0]['in'],X[1]['in'],X[2]['in']=a[:2],a[2:4],[i,a[4]]; t=ptree({0:kleaf(Fz(pa6.zs[0]),Z)}); X[0].update(Y=Fz(pa6.zs[0]),uw=Z,pp=t[1][0],rp=t[0]); X[1]['rp']=t[0]
Tv('two files in one ring','t.ap',pa6,link); pos('a dummy on the victim key names nothing',lambda:(lambda r:not ways(W,r) and A.nf(NA[0],ix(r.f.l)) not in r.f.nf[0])(zrel(Zh,pd,S,lambda f,X:(X[0]['in'][0].update(s=NA[0]['kx']),refit(f,X))[1])))
for Q,Nq,zi in(Q2,N2,z2),(Q3,N3,z3):
    t=Q.a.t; T_=2**t-1; u=[i for i in range(len(Q.devs)) if i!=zi]; ow_=[zi]+u[:t-2]; q=Q.plan(S,[(to(dz),9,b'')],rb(32),ins=Nq[:1],sg=ow_+u[-1:],n=2*t+2); Qv=lambda n,r,ed,**k:Tv('%d of %d, '%(t,len(Q.devs))+n,r,q,ed,H=Q,own=ow_,**k); e=sum(1<<i for i in ow_); fl=lambda X:X[t-1].update(Y=Fz(q.zs[0]))
    pos('twin: quorum with all keys',lambda:not ways(W,zrel(Q,q,S,refit))); Qv('t - 1 approvals','s.ap',no,lb='n'); Qv('a place twice','r.new',lambda f,X:sa(X,ow_+[zi,None],H=Q)); Qv('t - 1 seats','r.end',lambda f,X:(sa(X,ow_+[None]*2,H=Q),fl(X)))
    Qv('acc cleared','t.a',lambda f,X:sa(X,ow_+[zi,None],{t-2:(0,1)},H=Q)); Qv('rem skips','t.a',lambda f,X:(sa(X,ow_+[None]*2,{t-2:(e,0)},H=Q),fl(X))); Qv("false acc'",'t.ap',lambda f,X:(sa(X,ow_+[zi,None],{t-1:(1<<zi,0)},H=Q),lie(f,X,40,le(1<<16),t-1))[1],fit=None)
    Qv('last seat past R','r.R',lambda f,X:(sa(X,ow_+[None,u[-1]],H=Q),fl(X))); Qv('outsider on a place','r.seat',lambda f,X:fl(X)); Qv('threshold lowered','r.path',lambda f,X:([w.update(tw=T_//2) for w in X],sa(X,ow_+[None]*2,H=Q),fl(X)))
Rv('even threshold word (no note)','r.odd',pd,lambda f,X:(X[0].update(tw=0),seats(X,[None],0,0)))
def two(f,X): t=ptree({1:kleaf(X[0]['Y'],Z)}); X[0].update(rp=t[0],pp=t[1][1],pe=3,th=X[0]['th'][:40]+le(3))
Rv('two places in one seat (no note)','r.one',pd,two)
# a hostile host with a pressed plan: nothing the user saw may move
hp=HP[0][1]; hd_=A.ask(A.plan(S,[(to(db),7,b'')],rb(32),ins=NA[:1],tin=[ca],tout=[(db.tkey(0),5)])); Dv=lambda n,r,ed,p=hp,**k:Tv('pressed plan, '+n,r,p,ed,aps=p.ap,ts=p.ts,**k)
Dv('fee above cap','r.fee',no,fee=hp.q['cap']+1,fit=None); Dv('anchor past lmax','r.lm',no,w=W2,fit=None); ch=lambda f,X:(X[0]['ow'].__setitem__(0,zo()),f.but(cm=[cmf(X[0]['ow'][0],f.al[0],0,X[0]['vo'][0])]+f.cm[1:]))[1]
Dv('change moved, a kept','t.a',ch,fit=None); Dv('change cm alone','r.cm0',lambda f,X:f.but(cm=[cmf(zo(),f.al[0],0,1)]+f.cm[1:]),fit=None); Dv('cap raised, a kept','t.a',lambda f,X:X[0].update(cap=X[0]['w']),fee=hp.q['w'],fit=None); Dv('lmax raised, a kept','t.a',lambda f,X:X[0].update(lm=9999999),w=W2,fit=None)
def other(f,X): X[0]['in']=A.job(HP[1][1],S,b'')[3][0]['in']; return f.but(nf=H[1].f.nf)
Dv('other inputs, a kept','t.a',other,fit=None)
for n,ed in dict(change=ch,cap=lambda f,X:X[0].update(cap=X[0]['w']),inputs=other,payee=lambda f,X:X[0]['ow'].__setitem__(1,zo()),part0=lambda f,X:f.but(parts=[flip(f.parts[0],3),f.parts[1]]),part1=lambda f,X:f.but(parts=[f.parts[0],f.parts[1][:-1]]),k=lambda f,X:X[0].update(k=rb(32)),th=lambda f,X:X[0].update(th=rb(32)+X[0]['th'][32:]),expiry=lambda f,X:f.but(exp=99999),withdrawal=lambda f,X:(up(X,0,0,-9),f.but(vbal=9,tp=tpb([],[(Z32,9)])))[1]).items(): Dv(n+' moved, old approval','vcover.ap',ed,lb='n',fee=hp.q['cap'])
Dv('R raised','vcover.ap',lambda f,X:(X[2].update(Y=Fz(g6.zs[2])),f.but(R=3))[1],p=g6,lb='n',fee=g6.q['cap']); Dv('approvals swapped','vcover.ap',no,lb='n',p=type('p',(),dict(g4.__dict__,ap={0:g4.ap[1],1:g4.ap[0]})),fit=None)
Dv('transparent payee moved','vcover.ap tr.sig',lambda f,X:f.but(tp=tpb([ca[1]],[(dz.tkey(4),5)])),p=hd_,lb='n',fit=None); Rv('id moved, a kept','t.a',zp([],tin=[cz]),lambda f,X:f.but(tp=tpb([cz2[1]],[(Z32,1)])),fit=None,fee=pd.q['cap'])
