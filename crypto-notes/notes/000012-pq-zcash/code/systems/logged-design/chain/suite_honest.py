import itertools
def mined(w,*L,**k): w=fork(w); r=w.add(forge(w.F,L,**k)); must(not r,r); return w
def orders(): fr=rb(32); x=[A.pay(S,[(to(db),5,b'')],fr,first=i,ins=NA[:2])[0].wire() for i in(0,1)]; return x[0]==x[1] and good(W,rrel(x[0]))
pos('both orders, equal bytes',orders)
def again():
    n=len(da.log); r,p=ap(0,far=S.t+99); w=till(fork(W2),LAG+3); x=[A.release(p,A.prove(p,y.F,rb(32),fee=f),y.F) for y,f in((W,p.q['cap']),(W1,None),(W2,None),(w,None))]
    return len(da.log)==n+1 and len({y.f.m for y in x+[r]})==1 and all(good(a,b) is True for a,b in zip((W,W1,W2,w),x)) and ix(x[3].f.l)>ix(r.f.l) and A.bal(mined(W,x[0]).F)==A.bal(S)-100-p.q['cap']
pos('bump, p = 1, past the seam, next era: one press',again)
for Q,Nq,nm in(Q2,N2,'2 of 3'),(Q3,N3,'3 of 5'):
    U=list(itertools.permutations(range(len(Q.devs)),Q.a.t)); U=rnd.sample(U,2 if RE else min(12,len(U)))
    def quo(sg,k): r,p=Q.pay(S,[(to(db),9,b'')],rb(32),first=k&1,ins=Nq[:1+k%3],sg=sg); w=mined(W,r); return B.bal(w.F)==B.bal(S)+9 and Q.bal(w.F)==Q.bal(S)-9-r.f.fee
    for k,sg in enumerate(U): pos('%s, signers %s'%(nm,sg),lambda:quo(sg,k))
def ring(n,R=0,mg=1):
    r,p=A.pay(S,[(to(db,i),i+1,b'') for i in range(min(n-1,20))],rb(32),ins=NA[:min(n,30)],n=n,R=R); o=ob(rrel(r.wire())); o=robj(merge(S,o).wire()).check(S) if Mq and mg else o; w=mined(W,o); k=min(n-1,20); return B.bal(w.F)-B.bal(S)==k*(k+1)//2==A.bal(S)-A.bal(w.F)-r.f.fee and len(A.sent(w.F))==k
for n in(3,4,5,17,32) if RE else range(2,34): pos('ring n %d'%n,lambda:ring(n,mg=n&1 or n>30))
pos('ring n 9, R 5',lambda:ring(9,5)); BIG=ev('BIG',0 if RE else 1024 if Mq else 900)
if BIG: pos('ring of %d groups'%BIG,lambda:ring(2*BIG))
def dep(ins,tin,out): r,p=A.pay(S,[(to(db),7,b'')],rb(32),ins=ins,tin=tin,tout=out); w=mined(W,r); return A.bal(w.F)-A.bal(S)==-r.f.vbal-7-r.f.fee and w.F.pool==S.pool-r.f.vbal-r.f.fee and all(w.F.coin(r.f.m+le(i,2)+le((S.t+1)*(not tin),4))==c+(0,) for i,c in enumerate(out))
pos('deposit',lambda:dep([],[ca],[])); pos('deposit with change out',lambda:dep([],[ca],[(db.tkey(0),50)])); pos('mixed deposit',lambda:dep(NA[:1],[ca],[])); pos('withdrawal',lambda:dep(NA[:2],[],[(db.tkey(0),V0)]))
def chainx(): r=A.pay(S,[],rb(32),ins=NA[:2],tout=[(dz.tkey(4),V0)])[0]; return good(W,[r,zrel(Zh,zp([],tin=[(4,r.f.m+le(S.t+1<<16,6),V0)]),S)])
pos('a coin made and taken in one block',chainx)
def mints():
    w=fork(W); hd=da.addr(4,rb(12)); w.mine(mint=[hd+(5,)]*300); w.mine(n=MD-1); a=A.bal(w.F); w.mine(n=2); x=[o for o in A.notes(w.F) if o['v']==5]; return a==A.bal(S) and len({o['c'] for o in x})==300 and good(w,A.pay(w.F,[],rb(32),ins=x[255:257]+NA[:1])[0])
pos('300 mints on one handle, due after the delay',mints)
def restore():
    w=mined(W,H[:3]+[G4,Q2.pay(S,[(to(da),4,b'')],rb(32),sg=(0,1))[0]]); w.mine(n=E); a=Host(Device(da.seed),4); q=Host(0,R2,[None]+[Device(d.seed) for d in D2[1:]]); b=Host(Device(db.seed))
    ok=a.bal(w.F)==A.bal(w.F) and sorted(x[1] for x in a.sent(w.F))==[100,101,102,106] and b.bal(w.F)==B.bal(S)+409 and found('two',2,[Device(d.seed) for d in D2[::-1]])[0]==R2 and all(x[3]==fp(to(db,x[1]-100)) for x in a.sent(w.F))
    ch=[o for o in a.notes(w.F) if o['o'][0]!='h']; w2=mined(w,[a.pay(w.F,[],rb(32),ins=ch)[0],q.pay(w.F,[],rb(32),ins=q.notes(w.F)[-3:],sg=(2,1))[0]]); return ok and len(ch)==5
pos('restore from seeds, records, sweep; file from t seeds and R, R from N seeds',restore)
def clones():
    fr=rb(32); p=A.plan(S,[(to(db),3,b'')],fr,ins=NA[:3]); q=A.req(p,0); x=da.approve(q); a=Host(Device(da.seed),4); r=[y.pay(S,[(to(db),3,b'')],f,ins=NA[:3])[0] for y,f in((A,fr),(a,fr),(a,rb(32)))]
    return x==Device(da.seed).approve(q)==da.approve(q) and r[0].wire()==r[1].wire() and r[2].f.m!=r[0].f.m and good(W,r[2]) is True and why(forge,S,[[r[0],r[2]]])=='vname.blk'
pos('clones and rollbacks: equal bytes, rivals clash',clones)
def reorg():
    w=mined(W,H[0]); o=A.pay(w.F.upto(w.F.t),[],rb(32),ins=NA[8:9]); w.mine(); x,p=A.pay(w.F,[],rb(32),ins=NA[9:10]); w.back(2); a=A.bal(w.F)==A.bal(S); w.mine([ob(H[1])]); w.mine(); v=guard(lambda:tr(w,forge(w.F,[x])))
    w.mine([ob([H[0],o[0],A.release(p,A.prove(p,w.F,rb(32)),w.F)])]); w.mine(n=DL); w.back(DL); return a and bool(v) and why(w.P.undo)=='depth'
pos('reorg: forms on lost anchors die, others are mined again, re-proof, depth cap',reorg)
def grief(): r,p=ap(0,k=1); s=next(i['s'] for i in A.job(p,S,rb(32))[3][0]['in'] if not i['re']); w=mined(W,zrel(Zh,zp([],tin=[cz]),S,lambda f,X:(X[0]['in'][0].update(s=s),refit(f,X))[1])); return why(native,w.F,[r.f])=='vname.0' and good(w,A.release(p,A.prove(p,w.F,rb(32)),w.F))
pos('a dummy name taken by a host is redrawn, no press',grief)
pos('lone, and 6 lists',lambda:good(W,H[0]) is True and good(W,*H)); pos('forms out of tree order',lambda:good(W,H[:3],fs=[r.f for r in H[2::-1]]))
def split(o,k): return Obj(o.fs,o.tops[:k],o.x),Obj(o.fs,o.tops[k:],o.x)
pos('a ring over two seals',lambda:good(W,*split(ob(G6),1)))
if Mq:
    O=merge(S,ob(H[:5])); pos('heads in another seal',lambda:good(W,O,H[5],mv=[(0,1),(3,1)])); pos('one-slot node',lambda:good(W,node(S,O,O.tops,T1(P))))
    pos('a ring half merged, two trees',lambda:good(W,(lambda o:(lambda u:node(S,u,u.tops[1:2]+u.tops[3:]))(node(S,o,o.tops[:1]+o.tops[3:4])))(ob([G6,H[0],H[1]]))))
    def recut():
        w=mined(W,[H[1],H[4]]); o=robj(O.wire()).check(S).cut(lambda f:not fits(w.F,f)); o=robj(o.wire()).check(w.F); assert not any(type(x) is tuple for x in o.x.values()); u=merge(w.F,join([o,robj(merge(S,ob([G4,H[5]])).wire()).check(w.F)])); return good(w,o) is True and good(w,robj(u.wire()))
    pos('rival block, cut, re-merge without leaf bodies',recut); pos('batches of one',lambda:good(W,merge(S,ob(H),batch=1)))
    def irr():
        a,b=node(S,ob(H[:2]),ob(H[:2]).tops),node(S,ob(H[2:4]),ob(H[2:4]).tops); x=b.tops[0]; x.r=[(0,rb(64),0,5) for i in range(7)]+a.tops[0].r[-1:]; c=b.ct(S); x.body=pf.tok(1,P.noderec(x,[(P.leafrec(c[k]),8) if k else(None,0) for k in x.s],1).name); return good(W,robj(join([a,b]).wire()))
    if 'n' not in RE: pos('irregular roots',irr)
def stm(r,w):
    A_=w.F.anchor(r.f.l); o=buf(P.nstm); R=w.F.recs(ix(r.f.l)); P.l.pay_stm.argtypes=[cp,cp,cp,sz,C.c_uint,cp,cp]+[C.c_uint]*4
    return all(P.l.pay_stm(o,P0,r.f.core,len(r.f.core),c.g,A_[0]+z(A_[2],32),J(map(row,R))+Z,len(R),E,LAG,LA)==0 and o.raw==c.hd+c.tab.b.raw[784:P.nstm] for c in r.fill(w.F))
if 'l' in RE: pos('heads equal pay_stm',lambda:all(stm(r,W) for r in H+[G4,G6,A.pay(S,[],rb(32),ins=[],tin=[ca],n=3,exp=99999)[0]]) and stm(ap(1,W1,n=5)[0],W1))
