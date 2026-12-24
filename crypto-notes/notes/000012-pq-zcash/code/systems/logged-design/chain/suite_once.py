# loans, and paying once at toy windows: 2 LF + LA for 6,144, LA for 4,096
dc=Device(rb(32)); Cw=Host(dc,4); U=fork(W); U.mine(mint=[dc.addr(4,rb(12))+(V0,) for i in range(3)]); U.mine(n=MD+1); U.mine(n=LF-(U.F.t-BACK)%LF); ts_=U.F.t-BACK; NC=Cw.notes(U.F); st=to(db,3); assert ts_%LF==0
p=Cw.ask(Cw.plan(U.F,[(st,77,b'debt')],rb(32),ins=NC[:1],lent=1)); jb=Cw.job(p,U.F,rb(32)); job=dec(enc([jb[3],p.ap[0]]))[0]; f0=jb[0]
def lend(w,l,fee,ed=None):      # the borrower has the form, the witness, the approval and the chain; no vr
    X,a=copy.deepcopy(job); S_=w.F; e=ix(l); X[0]['vo'][0]=X[0]['w']-fee
    for i in X[0]['in']: i.update(dict(path=S_.path(i['pos']>>DB,i['pos']%2**DB,l),rd=[S_.file(y).read(name(yf(1,i['kx'],i['c'],y))) for y in range(i['b'],e)]) if i['re'] else dict(b=e,s=rb(32)))
    ed and ed(X); f=refit(f0.but(l=l,fee=fee,nf=[0]*(1+pb(l))),X); A_=S_.anchor(l); P_=lib(f.br); r=P_.sheaf(f.heads(A_[0],A_[1],A_[2]),contents(S_,f.but(stubs=[b''],aps=[b''],ts=[]))[0].tab,X,rb(32),1); return Rel(f.but(stubs=[r[0]],aps=[a[0]],ts=[]),r[1],[a[1]])
def at(t,w=U): w=fork(w); t>w.F.t and w.mine(n=t-w.F.t); return w
lm,cap=p.q['lm'],p.q['cap']; shown=lambda w,l:[o for o in Host(Device(dc.seed),4).rows(w.F,l) if Cw.rebuild(*o,st)]
def loan(): w=at(lm+1); r=lend(w,lm,cap); w.mine([ob(r)]); return r.f.m==f0.m and len(dc.log)==1 and Cw.bal(w.F)==3*V0-77-cap and B.bal(w.F)==B.bal(U.F)+77 and len(Cw.sent(w.F))==1
pos('loan: re-proof at lmax, fee at cap, new dummies, no press',loan); w=at(lm+2); Pv('loan: past lmax','r.lm',lambda:ways(w,lend(w,lm+1,cap)),'l'); Pv('loan: fee past cap','r.fee',lambda:ways(U,lend(U,ts_,cap+1)),'l')
for j in 0,1: Pv('loan: output %d taken'%j,'vcover.ap',lambda:ways(U,lend(U,ts_,cap,lambda X:X[0]['ow'].__setitem__(j,rb(64)))),'n')
def once(mk,wait,us):      # p is mined at height u if it can be; q is drawn at rho iff p is not shown; '' if both are mined
    rho=ts_+wait-(not on('o.wait'))
    for u in us:
        w=at(min(u,rho)); put=lambda:not why(lambda:must(not w.add(forge(w.F,[mk(w)])))); a=u<rho and put(); w=at(rho+BACK*(u<rho),w)
        if shown(w,rho): assert a; continue
        assert not a; q=Cw.ask(Cw.plan(w.F,[(st,77,b'debt')],rb(32),ins=NC[1:2])); q=Cw.release(q,Cw.prove(q,w.F,rb(32),l=rho)); w=at(u,w)
        if put() and good(w,q) is True: return ''
    return 'once'
Lw=2*LF+LA; ed_=lambda k:range(ts_+k-2,ts_+k+1) if RE else range(ts_+BACK,ts_+k+3); Pv('once: lent plan, long wait','o.wait',lambda:once(lambda w:lend(w,min(lm,w.F.t),cap),Lw,ed_(Lw)))
r0=Cw.pay(U.F,[(st,77,b'debt')],rb(32),ins=NC[:1])[0]; Pv('once: unseen release, short wait','o.wait',lambda:once(lambda w:r0,LA,ed_(LA))); pos('control: the short wait fails on a loan',lambda:once(lambda w:lend(w,min(lm,w.F.t),cap),LA,[ts_+LA])=='')
def forkq(): a=at(ts_+Lw+1); q=Cw.pay(a.F,[(st,77,b'')],rb(32),ins=NC[1:2])[0]; b=fork(U); b.mine([ob(r0)]); b=at(a.F.t,b); assert good(a,q) is True; return tr(b,forge(b.F,[q]))
Pv('once: q dies on a fork that holds p','',forkq)
def sweep():
    q=Cw.pay(U.F,[(st,77,b'')],rb(32),ins=NC[not on('o.all'):])[0]; v=[]
    for a,b in(q,r0),(r0,q): w=fork(U); w.mine([ob(a)]); v.append(guard(lambda:tr(w,forge(w.F,[b]))))
    return ' / '.join(v) if all(v) else ''
Pv('once: Sweep spends every note','o.all',sweep)
def plant(): x=Cw.plan(U.F,[(st,77,b'')],rb(32),ins=[],tin=[cz]); r=zrel(Cw,x,U.F,lambda f,X:f.but(parts=[f.parts[0],flip(f.parts[1],40)])); w=fork(U); w.mine([ob(Rel(r.f.but(ts=Zh.evid(x,dz.sig(4,r.f.m))),r.b,r.ab))]); return len(Cw.rows(w.F,w.F.t))==1 and not shown(w,w.F.t) and not Cw.sent(w.F)
pos('a planted record is marked and fails its rebuild',plant)
