# founding read against an intent: honest members press only on the meant name, t, N, all meant members compare words and see places differ; payers read name and fp. u.*: rules of people. '' = the theft is mined
def reads(v,me): need('u.name',v[0]==me[0]); need('u.t',v[1]==me[1]); need('u.N',v[2]==me[2]); return True
def member(seed,me): return Device(seed,lambda v:v[1]==me[0] if type(v) is tuple and v[0]=='pair' else reads(v['who'] if type(v) is dict else v[2],me))
def sit(me,xs):      # xs: (seed, stored X, place) of each meant honest member; corrupt members say 'equal' to anything. Screens first, then presses; taus
    sc=[]; pl=[]
    for s_,X_,p_ in xs: v=[]; why(Device(s_,lambda y:v.append(y)).join,[X_,p_]); sc.append(v and v[0][1]); pl+=[y[3] for y in v]
    need('u.all',all(x and x==sc[0] for x in sc)); need('u.place',len(set(pl))==len(pl)); return [member(s_,me).join([X_,p_])[1] if x else None for(s_,X_,p_),x in zip(xs,sc)]
def take(nm,d,x,tau,swap=None,u=1): a=d.addr(x,u,tau); a=swap or a; need('u.str',d.shown[0][0]==nm); need('u.fp',d.shown[1]==afp(a)); return a      # what the payer gets passes the host; the screen does not
hs,zs_=[Device(rb(32)) for _ in range(2)],[Device(rb(32)) for _ in range(3)]
def ros(nm,t,ds): ds=sorted(ds,key=lambda d:d._pair(nm)); return [nm,t,[d._pair(nm) for d in ds]],ds
at_=lambda R,ds,m=hs:[(d.seed,R,ds.index(d)) for d in m]
def paid(a): w=fork(W); w.mine([ob(Host(da,4).pay(S,[(a,V0//2,b'')],rb(32),ins=NA[:1])[0])]); w.mine(n=BACK); return w
def steal(a,R,ds):      # an honest payer pays a; only corrupt members' devices are present
    w=paid(a); q=Host(0,R,[d if d in zs_ else None for d in ds]); b=B.bal(w.F); w.mine([ob(q.pay(w.F,[(to(db,5),V0//4,b'')],rb(32),sg=tuple(i for i,d in enumerate(ds) if d in zs_)[:R[1]])[0])]); w.mine(); must(B.bal(w.F)==b+V0//4 and not any(d.log for d in hs),'no theft')
def false(me,R,ds,xs=None,nm=None): xs=xs or at_(R,ds); t=sit(me,xs); steal(take(nm or me[0],hs[0],[R,xs[0][2]],t[0]),R,ds)
ME=('fund',3,4); Pv('founding: t lowered','u.t',lambda:why(false,ME,*ros('fund',2,hs+zs_[:2]))); Pv('founding: a line added','u.N',lambda:why(false,ME,*ros('fund',3,hs+zs_)))
Rc,dc_=ros('club',2,hs[:1]+zs_[:2]); Pv('founding: a sitting for bar (2 of 3, two corrupt) run under the name club','u.name',lambda:why(false,('bar',2,3),Rc,dc_,at_(Rc,dc_,hs[:1]),'club'))
Rf,df_=ros('fund',3,hs[:1]+zs_); Rt,dt_=ros('fund',3,hs+zs_[:2])
for n_,y in[('the true roster',at_(Rt,dt_)[1])]+[('X at place %d'%i,(hs[1].seed,Rf,i)) for i in range(4)]: Pv('founding: a meant member left out, shown '+n_,'u.all u.place',lambda:why(false,ME,Rf,df_,at_(Rf,df_,hs[:1])+[y]))
Rb,db_=ros('bar',2,hs[:1]+zs_[:2]); Pv('string for club drawn under bar, founded as meant','u.str',lambda:why(false,('bar',2,3),Rb,db_,at_(Rb,db_,hs[:1]),'club'))
tt=sit(ME,at_(Rt,dt_)); x0=[Rt,dt_.index(hs[0])]; Pv('string swapped past the screen','u.fp',lambda:why(lambda:steal(take('fund',hs[0],x0,tt[0],shared(Rb).string(1)),Rb,db_))); Pv('handle swapped past the screen','u.fp',lambda:why(take,'fund',hs[0],x0,tt[0],shared(Rb).handle(1),rb(12)))
def meant():
    w=paid(take('fund',hs[0],x0,tt[0])); ds=[member(d.seed,ME) if d in hs else d for d in dt_]; sg=tuple(i for i,d in enumerate(dt_) if d is not hs[1]); b=B.bal(w.F); w.mine([ob(Host(0,Rt,ds).pay(w.F,[(to(db,5),9,b'')],rb(32),sg=sg)[0])]); w.mine()
    return B.bal(w.F)==b+9 and ds[x0[1]].log[0][3]['who']==ME
pos('founded as meant: paid, spent on one honest press',meant); Pv('Key on a roster of another t','u.t',lambda:why(member(hs[0].seed,ME).key,[['fund',2,Rt[2]],x0[1]])); Pv('Approve under another name','u.name',lambda:why(member(D2[0].seed,('x',2,3)).approve,Q2.req(Q2.plan(S,[],rb(32),ins=N2[:1],sg=(0,1)),0)))
pos('solo screens: account and fp',lambda:all((afp(da.addr(x,u)),x)==da.shown[1::-1] for x,u in((0,1),(3,rb(LB)),(4,rb(12)))) and(da.tkey(12),4)==da.shown[1::-1] and A.ask(A.plan(S,[],rb(32),ins=NA[:1])) and da.log[-1][3]['who']==4)
def twice(bl):      # a payment, a wipe, a true t* and the full wait; '' if the payee holds the debt twice
    nw=lambda:Host(Device(da.seed),4); py=[(to(db,77),77,b'debt')]; w=fork(W); t_=w.F.t; w.mine([ob(nw().pay(w.F,py,rb(32),blank=bl)[0])]); w.mine(n=2*LF+LA+BACK); w.mine([ob(nw().pay(w.F,py,rb(32),ts=t_)[0])]); w.mine(); must(B.bal(w.F)-B.bal(S)==154,'paid once')
Pv('true record: the retry stops','h.paid',lambda:why(twice,())); BLANK or Pv('blank record: paid twice','d.blank',lambda:why(twice,(0,)))
# retries, pads, screens, false rosters
def anew(u,v,x=4):      # as twice, the retry on string u, value v; the user knows the debt by its text
    py=[(to(db,77),77,b'debt')]; w=fork(W); t_=w.F.t; w.mine([ob(Host(da,4).pay(w.F,py+[(da.addr(1,1),V0//2,b'')],rb(32))[0])]); w.mine(n=2*LF+LA+BACK); a=Host(Device(da.seed),x); a.look=lambda R:not any(len(r)==7 and r[3:]==(77,fp(py[0][0]),z(b'debt',19),True) for r in R); w.mine([ob(a.pay(w.F,[(to(db,u),v,b'debt')],rb(32),ts=t_)[0])]); w.mine(); must(B.bal(w.F)-B.bal(S)==77+v,'paid once')
Pv('pay once: retry on a new string','h.rows',lambda:why(anew,78,77)); Pv('pay once: retry on a new value','h.rows',lambda:why(anew,77,78)); Pv('pay once: new string, from another account','h.rows',lambda:why(anew,78,77,1))
def rowsx(): w=fork(W); t_=w.F.t; o=(db.tkey(1),9); r=Host(da,4).pay(w.F,[(to(db,2),0,b'nil')],rb(32),tout=[o])[0]; w.mine([ob(r)]); w.mine(n=2*LF+LA+BACK); a=Host(Device(da.seed),4); v=[]; a.look=lambda R:v.append(R) or 1; a.plan(w.F,[(to(db,3),5,b'')],rb(32),ts=t_); return v==[[(4,t_,r.f.m,0,fp(to(db,2)),z(b'nil',19),True),(4,r.f.m,9,([],[o]))]]
pos('pay once: rows hold value 0 and withdrawals; another debt goes on',rowsx); px=Zh.plan(S,[],rb(32),ins=[],tin=[cz]); V('sig with no expiry','tr.exp',lambda:forge(S,[zrel(Zh,px,S,lambda f,X:f.but(exp=0))])); pos('twin: sig under an expiry',lambda:good(W,zrel(Zh,px,S)))
def padx(j): e=sorted([hs[0]._pair('p'),[h('pp',b'',b'',j),Z32]]); return why(hs[0].join,[['p',2,e],e.index(hs[0]._pair('p'))])
Pv("a leaf equal to another place's pad",'d.pad',lambda:padx(15) and padx(7))
def burn_(): d=Device(da.seed,lambda v:type(v) is tuple or need('u.in',v['taken']<=V0) or 1); a=Host(d,4); a.ask(a.plan(S,[],rb(32),ins=[],tin=[ca]))
Pv('value taken in is read','u.in',lambda:why(burn_)); pos('value taken in: two coins, ring; none',lambda:[Zh.ask(p) and dz.log[-1][3]['taken'] for p in(zp([],tin=[cz,cz2],rt=1),zp(NZ[:1]))]==[2*V0+5,0])
M2=('fund',2,3); R1,d1_=ros('fund',2,hs[:1]+zs_[:2]); p1=d1_.index(hs[0]); Rz,dz_=ros('fund',2,zs_); R2t,d2t=ros('fund',2,hs+zs_[:1])      # one corrupt member, who may bring several lines
for q_ in range(3): Pv('founding: two meant members on one seed, places %d, %d'%(p1,q_),'u.place' if q_==p1 else 'u.all',lambda:why(false,M2,R1,d1_,[(hs[0].seed,R1,p1),(hs[0].seed,R1,q_)]))
for q_ in 3,14: Pv('founding: three foreign lines, places %d, %d'%(q_,q_+1),'d.place',lambda:why(hs[0].join,[Rz,q_]) or why(false,M2,Rz,dz_,[(hs[0].seed,Rz,q_),(hs[1].seed,Rz,q_+1)]))
for q_,t_ in(p1-3,2),(True,2),(p1,2.0): Pv('Join at place %r, t %r'%(q_,t_),'d.place'*(type(t_) is int),lambda:why(d1_[q_].join,[['fund',t_,R1[2]],q_]))
Pv('the tag of the true sitting beside a false roster','d.tau',lambda:why(lambda:steal(take('fund',hs[0],[R1,p1],sit(M2,at_(R2t,d2t))[0]),R1,d1_)))
