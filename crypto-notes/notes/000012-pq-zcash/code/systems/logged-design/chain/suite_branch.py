# a branch at BR[1]: old forms, approvals, nodes, seals die; notes live
OFF.add('h.tail'); t1=BR[1][0]; assert t1>W.F.t+2; U=fork(W); K0=BR[0][3]; full=ix(t1-2)>K0
if full: x=fork(U); x.mine(n=(K0+1)*E+LAG+1-x.F.t); V('era past the type','',lambda:forge(x.F,[H[0]],fs=[H[0].f.but(l=x.F.t-1)],seals=[b'x']),x); U.mine(n=(K0+1)*E+LAG-1-U.F.t)
else: U.mine(n=t1-1-U.F.t)
Ho=[ap(i,U,far=t1+99) for i in range(3)]; Ro=[x[0] for x in Ho]; Oo=merge(U.F,ob(Ro)) if Mq else ob(Ro); so=seal(U.F,Oo,U.F.t); pos('last blocks of the old branch',lambda:good(U,Oo,seals=[so])); zs=Zh.pay(U.F,[],rb(32),ins=NZ[:1])[0]; U.mine([ob(zs)]); full and U.mine(n=t1-U.F.t); P2=lib(2); F_=U.F
if U.F.t<Ro[0].f.l+LA:
    Pv('old form in the pool','vform.br',lambda:why(native,F_,[Ro[0].f])); nb=lambda r:Rel(r.f.but(br=2),r.b,r.ab); V('old release read on the new branch','',lambda:forge(F_,[nb(Ro[0])]),U); V('old seal','vseal',lambda:forge(F_,[list(map(nb,Ro))],seals=[so]),U,also=('vform.floor',))
    if Mq: m={r.f.wid:nb(r).f for r in Ro}; t=Oo.tops[0]; V('old node','',lambda:forge(F_,[Obj({f.wid:f for f in m.values()},[Nd(t.ty,t.om,t.r,[k and(m[k[0]].wid,0) for k in t.s],t.body)],{})],seals=[so]),U,also=('vseal',))
with off('h.br'): early=ap(1,br=2)[0]
A.out=[]; p=Ho[0][1]; Pv('old approval on a new proof','vcover.ap',lambda:ways(U,zrel(A,p,F_,lambda f,X:f.but(br=2),own=(),aps=p.ap,fee=p.q['cap'])),'n'); Pv('new form before the branch','vform.br',lambda:why(native,W.F,[early.f]))
def live(): Rn=[ap(i,U)[0] for i in range(5)]+[Q3.pay(F_,[],rb(32),ins=N3[:2],sg=(0,1,2))[0]]; w=fork(U); w.mine([ob(Rn) if P2.Q else merge(F_,ob(Rn))]); w.mine(n=E); return B.bal(w.F)==B.bal(F_)+510 and good(w,ap(9,w,n=18)[0])
pos('notes live, on an anchor of the old branch',live); V('spent before the branch','vname.0 vname.1',lambda:forge(F_,[zrel(Zh,zp(NZ[:1],w=U),F_)]),U)
def back(): w=fork(U); w.mine([ob(ap(4,w)[0])]); w.back(2); w.mine([(Oo,so)] if not full else []); w.mine(n=2); return True
pos('reorg across the branch',back)
OFF.discard('h.tail'); x=Twin(); [x.add(b.B.raw) for b in U.F.b[:t1-TAIL-1-T0]]; pl=lambda w,**k:A.plan(w.F,[],rb(32),ins=NA[:1],**k); p0=pl(x); x.mine(); Pv('host: a plan in the last blocks','h.tail',lambda:why(pl,x)); Pv('host: a press in the last blocks','h.tail',lambda:why(A.ask,p0,S=x.F)); Pv('host: a plan for another branch','h.br h.tail',lambda:why(pl,U,br=1))
if not full: Pv('host: an old plan past t0','h.br',lambda:why(A.prove,p,F_,rb(32),l=t1-1)); Pv('host: an old release past t0','h.br',lambda:why(A.release,p,(Ro[0].f,Ro[0].b),F_))
Pv('device: a branch outside its image','',lambda:(lambda d:(setattr(d,'brs',BD[:1]),why(d.approve,A.req(pl(U),0)))[1])(Device(da.seed))); pos('names digest all rules',lambda:len(set(BD))==2 and P.ty!=P2.ty and P.tya!=P2.tya and H[0].f.m!=H[0].f.but(br=2).m)
def twice(lost,**k):      # a try dies at t0, the host plans anew, a reorg mines the first
    a=Host(da,4); w=Twin(); [w.add(b.B.raw) for b in U.F.b[:t1-TAIL-1-T0]]; py=[(to(db,8),4242,b'')]; r=a.pay(w.F,py,rb(32),ins=NA[:1])[0]; w.mine(n=TAIL+1); a=Host(da,4) if lost else a; n=0; k0=k; k=dict(k,ts=t1-BACK-1) if lost else k
    while why(a.plan,w.F,py,Z32,**k)=='h.retry' and n<2: w.mine(); n+=1
    q,pq=a.pay(w.F,py,Z32,**k); assert good(w,q) is True; w.back(n+1); w.mine([ob(r)]); n and w.mine(n=n); assert not pq.r0 or all(Host(da,4).plan(w.F,py,Z32,**k0,**j).f.m!=q.f.m for j in({},dict(ts=t1-BACK-1,seen=1))) and why(Host(da,4).plan,w.F,py,Z32,ts=t1-BACK-1,**k0)=='h.paid'; return guard(lambda:tr(w,forge(w.F,[q]))) and guard(lambda:tr(w,forge(w.F,[a.release(pq,a.prove(pq,w.F,rb(32)),w.F)])))
if not full:
    for lost in 0,1: Pv('retry at t0 on other notes, cache lost %d'%lost,'h.retry',lambda:twice(lost,ins=NA[1:2]))
    Pv('retry at t0, lent: waits','h.retry',lambda:twice(0,ins=NA[1:2],lent=1)); Pv('retry at t0 on a shared note','',lambda:twice(0,ins=NA[:2]))
pos('the screen shows the branch; coins read it',lambda:A.ask(pl(U)) and da.log[-1][3]['br']==BD[1])
def row(): o=RU[1].NC; RU[1].NC=7000*LAG; x=type('',(),dict(cnt=lambda f:5)); v=[ctm(x,t) for t in(16,48,49)]; RU[1].NC=o; return v==[-(-5*((400,7000*LAG)[t>=t1]+250*(P2 if t>=t1 else P).Q)//(1000*LAG)) for t in(16,48,49)]
pos("the close row is the block's branch's",row)
if not full:
    def ex2(k,**a): h_=Host(da,4); w=Twin(); [w.add(b.B.raw) for b in U.F.b[:t1-TAIL-1-T0]]; o=[(db.tkey(0),9)]; h_.pay(w.F,[],rb(32),ins=NA[:1],tout=o); w.mine(n=TAIL+1+k); return bool((Host(da,4) if a else h_).plan(w.F,[],rb(32),ins=NA[1:2],tout=o,**a).r0)
    pos('withdrawals are tries; tries end; a wiped retry needs t*',lambda:[ex2(1),ex2(LA),why(ex2,0),why(ex2,1,retry=1),ex2(1,ts=t1-BACK-1),why(ex2,1,ts=t1-BACK),why(ex2,1,ts=t1-BACK-1,lent=1)]==[True,False,'h.retry','h.again',True,'h.retry','h.retry'])
    def newtry(**k): py=[(to(db,8),4243,b'')]; r=Host(da,4).pay(F_,py,rb(32),ins=NA[:1])[0]; assert r.f.l==t1-BACK; w=fork(U); w.mine(n=BACK); return guard(lambda:tr(w,forge(w.F,[[r,Host(da,4).pay(w.F,py,rb(32),ins=NA[1:2],**k)[0]]])))
    Pv('wiped retry, the try is of the new branch','h.again',lambda:newtry(retry=1)); Pv('the same with its t*','h.seam',lambda:newtry(ts=t1-BACK))
    def old2(h_,N_,lent,**k): w=Twin(); [w.add(b.B.raw) for b in U.F.b[:t1-TAIL-1-T0]]; py=[(to(db,8),4244,b'')]; p=h_.ask(h_.plan(w.F,py,rb(32),ins=N_[:1],lent=lent,**k)); h_.lend(p,w.F,Z32) if lent else h_.release(p,h_.prove(p,w.F,Z32)); w.mine(n=TAIL+1+BACK); return why(h_.plan,w.F,py,rb(32),ins=N_[1:2],**k)
    Pv('retry at t0 of a lent try','h.retry',lambda:old2(Host(da,4),NA,1)); Pv('retry at t0 on a shared file','h.retry',lambda:old2(Host(0,R2,D2),N2,0,sg=(0,1))); pos('twin: solo, unlent',lambda:old2(Host(da,4),NA,0)=='')
if RU[0].PRC!=RU[1].PRC:      # a branch that moves price and caps
    r2=[ap(i,U)[0] for i in range(3)]; pos('new price',lambda:r2[0].f.floor==RU[1].PRC*len(r2[0].f.pack) and good(U,r2[:2],r2[2],to=Z32)); V('old price','vform.floor',lambda:forge(F_,[zrel(A,pl(U),F_,fee=4000)]),U); V('new cap','vcap.seals',lambda:forge(F_,r2),U); pos('old cap below t0',lambda:good(W,*H[:3]))
if P.Q and not P2.Q: V('a zid past the branch','',lambda:forge(F_,[],hdr=lambda b:b[:132]+Z32+b[132:]),U)
