# paying once in the host; cases for the host, device and wallet mutants
dc=Device(rb(32)); nw=lambda x=4:Host(Device(dc.seed),x); U=fork(W); U.mine(mint=[dc.addr(4,rb(12))+(V0,) for i in range(4)]); U.mine(n=MD+1); U.mine([ob(nw().pay(U.F,[(dc.addr(1,1),V0//2,b'')],rb(32))[0])]); U.mine(); U.mine(n=LF-(U.F.t-BACK)%LF); t_=U.F.t-BACK; NC=sorted(nw().notes(U.F),key=lambda o:-o['v']); py=[(to(db,3),77,b'debt')]; Lw=2*LF+LA
def at(t,w=U): w=fork(w); t>w.F.t and w.mine(n=t-w.F.t); return w
def dbl(x,u,back=0,pay=py,o={},**k):      # account x lends a try; wipe; the retry is made as soon as the host allows; the borrower mines at height u, after a reorg of 'back'; '' if both are mined
    a=nw(x); p=a.ask(a.plan(U.F,pay,rb(32),ins=NC[:1] if x==4 else None,lent=1,**o)); j=a.lend(p,U.F,Z32); w=fork(U); a=nw(); put=lambda:not why(lambda:must(not w.add(forge(w.F,[borrow(j,w.F,rb(32))])))); c=0
    while 1:
        c=c or w.F.t==u and not back and put(); y=why(a.plan,w.F,pay,Z32,ts=t_,**o,**k)
        if y!='h.retry': break
        w.mine()
    if y: return y
    q,pq=a.pay(w.F,pay,Z32,ts=t_,**o,**k); back and w.back(back); c=c or put(); back>1 and w.mine(n=back-1); return 'late' if not c else guard(lambda:tr(w,forge(w.F,[q]))) and guard(lambda:tr(w,forge(w.F,[a.release(pq,a.prove(pq,w.F,rb(32)),w.F)])))
i1=dict(ins=NC[1:2]); Pv('pay once: the wait, one block of reorg','h.wait',lambda:dbl(4,0,BACK,**i1)); Pv('pay once: no wait','h.retry',lambda:dbl(4,0,**i1)); Pv('pay once: a deep fork holds the try','',lambda:dbl(4,0,BACK+1,**i1)); pos('pay once: waits 2 LF + Lam and BACK, then pays',lambda:[why(nw().pay,at(t_+Lw+BACK-j).F,py,Z32,ts=t_) for j in(1,0)]==['h.retry',''])
for x in 4,1: Pv('pay once: the try of account %d was mined'%x,'h.paid',lambda:dbl(x,t_+Lw-1,**i1))
Pv('pay once: the transparent withdrawal was mined','h.paid',lambda:dbl(4,t_+3,pay=[],o=dict(tout=[(db.tkey(0),9)]),**i1)); pos('pay once: a false count of debts pays twice (unclaimed)',lambda:dbl(4,t_+3,seen=1,**i1)=='')
pos('pay once: wiped, NO word: pays twice (unclaimed)',lambda:good(U,[nw().pay(U.F,py,rb(32),ins=NC[j:j+1])[0] for j in(0,1)])); pos('pay once: a false t* pays twice (premise)',lambda:good(U,[nw().pay(U.F,py,rb(32),ins=NC[:1])[0],nw().pay(U.F,py,rb(32),ts=t_-Lw,**i1)[0]]))
Pv('Sweep: a note of another account','h.sweep',lambda:dbl(1,0,sweep=1)); Pv('Sweep: no t*','h.sweep',lambda:why(nw().plan,U.F,py,Z32,sweep=1)); U0=U; U=Twin(); [U.add(b.B.raw) for b in U0.F.b[:W.F.t+MD+2-T0]]; t_=U.F.t-BACK; NC=nw().notes(U.F); assert len(NC)==4
Pv('Sweep: a note left out','h.sweep',lambda:dbl(4,0,sweep=1,ins=NC[1:])); Pv('Sweep: all notes, no wait','',lambda:dbl(4,0,sweep=1)); pos('twin: Sweep alone',lambda:good(U,nw().pay(U.F,py,Z32,ts=t_,sweep=1)[0])); Pv('Sweep: a coin left out','h.sweep',lambda:why(Host(da,4).plan,S,py,Z32,ts=S.t-BACK,sweep=1))
def chain3(): a=nw(); a.pay(U.F,py,rb(32),ins=NC[:2]); w=fork(U); w.mine([ob(a.pay(U.F,py,rb(32),ins=NC[1:3],retry=1)[0])]); return why(a.pay,w.F,py,rb(32),retry=1)
def race(): a=nw(); a.pay(U.F,py,rb(32),ins=NC[:1]); p=a.ask(a.plan(U.F,py,rb(32),ins=NC[1:2])); o=a.plan(U.F,[],Z32); a.pay(U.F,py,rb(32),retry=1); assert not why(a.ask,o); return why(a.prove,p,U.F,Z32)
def wait2(): a=nw(); why(a.plan,U.F,py,Z32,ts=t_); w=at(t_+Lw+BACK); o=a.pay(w.F,[],Z32)[1]; a.pay(w.F,py,Z32,ts=t_); return why(a.prove,o,w.F,Z32)=='' and why(a.plan,w.F,py,MX,ts=t_)=='h.ts' and not why(nw().plan,w.F,py,MX,ts=t_)
Pv('cache: a pressed, unreleased try is erased by the retry','h.void',race); pos('other debts go on in the wait; a KEPT t* is refused by the cache, taken wiped (premise)',wait2)
def void(j): a=nw(); p=a.plan(U.F,[],rb(32),far=999); j and a.ask(p); r=j>1 and a.prove(p,U.F,Z32); why(a.plan,U.F,py,Z32,ts=U.F.t); return why(*[(a.ask,p),(a.prove,p,U.F,Z32),(a.release,p,r)][j])
Pv('cache: the second try was mined','h.paid',chain3); [Pv('a doubt voids cached plans %d'%j,'h.void',lambda:void(j)) for j in(0,1,2)]; Pv('t* under a cached try','h.ts',lambda:(lambda a:a.pay(U.F,py,rb(32)) and why(a.plan,U.F,py,Z32,ts=t_-1,sweep=1,ins=NC))(nw())); Pv('pay once on a shared file','h.retry',lambda:why(Q2.plan,S,py,Z32,ins=N2[:1],sg=(0,1),ts=0))
def late2(): a=nw(); r=a.pay(U.F,py,rb(32),ins=NC[:1])[0]; w=fork(U); w.mine([ob(nw().pay(U.F,[],rb(32),ins=NC[:1])[0])]); w.mine(n=BACK); return why(nw().plan,w.F,py,Z32,ts=U.F.t,sweep=1)
def root2(): w=at(t_+Lw); w.mine([ob(nw().pay(w.F,[],rb(32))[0])]); w.mine(n=BACK); return good(w,nw().pay(w.F,py,Z32,ts=t_)[0])
def rows2(j): x=nw().plan(U.F,[(py[0][0],77+j,b'')],rb(32),ins=[],tin=[cz]); r=zrel(nw(),x,U.F,lambda f,X:f.but(parts=[f.parts[0],flip(f.parts[1],40,j==0)])); w=fork(U); w.mine([ob(Rel(r.f.but(ts=Zh.evid(x,dz.sig(4,r.f.m))),r.b,r.ab))]); return nw().paid(w.F,py,())==0
def ts2(lent): a=nw(); p=a.ask(a.plan(U.F,py,rb(32),ins=NC[:1],lent=lent)); a.lend(p,U.F,Z32) if lent else a.release(p,a.prove(p,U.F,Z32)); return why(a.plan,U.F,py,Z32,ts=t_,sweep=1)==''
Pv('Sweep: a note spent above rho','h.sweep',late2); pos('pay once holds the root at rho',root2); pos('a planted row that fails its rebuild, a row of another value',lambda:rows2(0) and rows2(1)); pos('t* at its edge, cached tries, lent too',lambda:ts2(0) and ts2(1))
# every byte is read
a_,s_,r_=A.a,to(db),rb(RB); al_=rb(32); ev_=lambda f,x:len({f(y) for y in[x]+[flip(x,i) for i in range(len(x))]})==len(x)+1; ct_,k_=KM.enc(s_['ek'],Z32); p4=A.plan(S,[(s_,5,b'')],rb(32),ins=NA[:2],n=4); cv_=A.cview()
pos('r, lb, sa, fr: every byte moves keys, coins, masks',lambda:all([ev_(lambda x:a_.keys(k,x),rb(n)) for k,n in(('u',LB),('c',RB),('h',12))]+[ev_(lambda x:a_.rc0(x,1,b''),r_),ev_(lambda x:a_.part(s_,1,bytes(24),x,1,al_)[0][31:99],r_),ev_(lambda x:Kf(dict(s_,lb=x),ct_,k_),s_['lb']),ev_(lambda x:Kf(dict(s_,sa=x),ct_,k_),s_['sa']),ev_(lambda x:a_.g1('sl',x,9),r_),ev_(lambda x:A.addr(x,12),Z32)]))
pos('r, lb are drawn whole; fillers differ',lambda:all(len({x[i] for x in y})>1 for y in([A.plan(S,[],rb(32),ins=NA[:1]).q['r'] for _ in range(6)],[B.addr(rb(32))['lb'] for _ in range(6)]) for i in range(len(y[0]))) and all(len({f(o) for o in p4.q['out'] if not o[0]})==2 for f in(lambda o:o[1],lambda o:o[2][:31],lambda o:o[2][31:99],lambda o:o[2][-3-LB:])))
pos('clear words by hand',lambda:all(J(cwords(cv_,i)[:2])==G('cb',cv_[0],le(1,12),x,1,n=64) for i,x in((20,PID),(28,b''))))
def bd_(): f=lambda:A.plan(S,[],Z32,ins=NA[:1]).q['r']; o=P.bd; x=f(); P.bd=flip(o,31); y=f(); P.bd=o; return x!=y
def zeros(j):
    o=Acct.part; Acct.part=lambda s,a,v,tx,r,x,al:(lambda p,w,K:(lambda p:(p,owf(h('ch',K+al,lam(p),x)[:32],a['pk']),K))(flip(p,len(p)-1,j)))(*o(s,a,v,tx,r,x,al))
    try: return len(B.a.scan(A.plan(S,[(s_,5,b'')],rb(32),ins=NA[:1]).f))
    finally: Acct.part=o
def held(): a=nw(); p=a.ask(a.plan(U.F,[],Z32,ins=NC[:1],lent=1)); a.lend(p,U.F,Z32); return a.held=={NC[0]['c']:p.q['lm']+LA}
pos("the plan's coins read the digest",bd_); pos('a part without its zeros is no note',lambda:[zeros(0),zeros(1)]==[1,0]); pos('a loan holds its notes to lmax + Lam',held)
is2=lambda n,v,f,*a,**k:pos(n,lambda:(lambda y:y==v or y or 'TAKEN')(why(f,*a,**k))); p1=HP[0][1]; pd=A.plan(S,[],rb(32),ins=[],tin=[ca]); sw=lambda d:(lambda a:(a.devs.__setitem__(0,d),a)[1])(Host(da,4))
is2('Check at release','check',A.release,p1,(H[0].f,[flip(H[0].b[0],len(H[0].b[0])//2)]),S); is2('false signature in a reply','reply',sw(type('D',(Device,),dict(sig=lambda s,x,m:flip(Device.sig(s,x,m),99)))(da.seed)).ask,pd); is2('key of another device','key',sw(db).key,0); is2('a request past its pad','pad',pad,bytes(9),12); is2('deposit with no press','approvals',lambda p:A.release(p,A.prove(p,S,Z32)),A.plan(S,[],rb(32),ins=[],tin=[ca]))
Pv('host: past the expiry','h.old',lambda:why(A.prove,A.plan(S,[],rb(32),ins=NA[:1],exp=S.t),at(S.t+1,W).F,Z32)); is2('rebuild under another text','par',A.rebuild,0,1,b'',dict(s_,par=Z32[:8])); Pv('view of account 5','d.acct',lambda:why(da.view,5)); is2('a member shown another word','words',found,'x',2,[da,type('D',(Device,),dict(join=lambda s,x:(Z32,Z32)))(db.seed)])
def f3():
    T=P.T; P.T={}
    try:
        with off('ftab'): return why(A.job,p1,type('L',(Full,),dict(recs=lambda s,e:Full.recs(s,e)[:-1]+[File([],e-1).rec]))(S.b),b'')
    finally: P.T=T
Pv('host fed a false record, its own test','h.tab',f3,'l')
def dq(n,rule,p,H=A,**k): Pv('device: '+n,rule,lambda:why(H.devs[p.sg[0]].approve,enc(dict(dec(H.req(p,0))[0],**k))))
O4,I4,w4=p4.q['out'],p4.q['in'],p4.q['w']; eo=lambda t,f:[f(o) if bool(o[0])==t else o for o in O4]; ei=lambda f:{'in':[i and f(list(i)) for i in I4]}; pos('twin: the request as planned',lambda:not why(da.approve,A.req(p4,0)))
for n,t,f in(('filler part',0,lambda o:[None,o[1],o[2][1:]]),('filler ow',0,lambda o:[None,o[1][1:],o[2]]),('text',1,lambda o:[*o[:2],o[2][1:]]),*[(k,1,lambda o,k=k:[dict(o[0],**{k:o[0][k][1:]}),*o[1:]]) for k in('pk','lb','sa')]): dq(n+' a byte short','',p4,out=eo(t,f))
dq('string of another text','',p4,out=eo(1,lambda o:[dict(o[0],par=Z32[:8]),*o[1:]])); dq('string with a field more','',p4,out=eo(1,lambda o:[dict(o[0],x=b''),*o[1:]])); dq('payee of 2^51','',p4,out=eo(1,lambda o:[o[0],LIM,o[2]]),w=LIM-2,**ei(lambda i:i[:3]+[LIM-1]+i[4:])); dq('input of 2^51','',p4,w=LIM-5,**{'in':[i and i[:3]+[LIM*(i==next(filter(None,I4)))]+i[4:] for i in I4]})
for j in 1,2,4: dq('input field %d a byte short'%j,'d.len',p4,**ei(lambda i:i[:j]+[i[j][1:]]+i[j+1:]))
dq('input of an unknown kind','',p4,**ei(lambda i:['U',bytes(LB)]+i[2:])); dq('a coin twice','d.dist',A.plan(S,[],rb(32),ins=[],tin=[ca,ca])); dq('blank on a filler','d.bk d.blank',p4,bk=[next(j+1 for j,o in enumerate(O4) if not o[0])]); x_2=[(db.tkey(0),LIM//2)]*2; dq('vbal of 2^51','d.bal',A.plan(S,[],rb(32),ins=[dict(o,v=LIM-1,o=o['o'][:3]+[LIM-1]+o['o'][4:]) for o in NA[:2]],tout=x_2))
dq('r a byte short','',p4,r=p4.q['r'][1:]); dq('an input more','',p4,**{'in':I4+[None]}); dq('a seat more','',p4,seat=p4.q['seat']+[None]); dq('expiry 2^32','',p4,exp=2**32); dq('negative expiry','',p4,exp=-1); pos('edges: pad, cap',lambda:len(pad(bytes(8),12))==12 and not any(why(da.approve,enc(dict(dec(A.req(p4,0))[0],cap=c))) for c in(w4,P.ru.PRC*size(4,2,p4.f.br,1))))
for t,n in(1,2),(3,2),(2,17): Pv('Join %d of %d'%(t,n),'d.file'*(n<17),lambda:(lambda e:why(da.join,[['y',t,e],e.index(da._pair('y'))]))(sorted([da._pair('y')]+[[rb(64),rb(32)] for _ in range(n-1)])))
