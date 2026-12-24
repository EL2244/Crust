# smoke.py : a short run through minting, paying, merging, clear coins, a quorum, columns and a reorg
from parties import *
W=Twin(); a,b=Device(b'a'*32),Device(b'b'*32); A,B=Host(a,4),Host(b); fr=lambda i:G('fr',i)
W.mine(mint=[A.addr(fr(99+i),12)+(10**7,) for i in range(40)],to=a.tkey(4)); W.mine(n=MD+1); print(A.bal(W.F))
N=A.notes(W.F); R=[A.pay(W.F,[(b.addr(0,i),1000+i,b'hi')],fr(i),first=i&1,ins=N[2*i:2*i+2])[0] for i in range(6)]; R=[rrel(r.wire()) for r in R]; print(len(R[0].wire()),len(R[0].f.pack),R[0].f.floor,R[0].f.fee)
o=robj(merge(W.F,join(R[:5])).wire()).check(W.F) if not isQ(W.F.t) else join(R[:5]); print(len(o.wire()),len(o.log())); x=W.mine([o,join(R[5:])]); print(len(x),A.bal(W.F),B.bal(W.F),len(A.sent(W.F)),[[A.rebuild(*y,b.addr(0,i)) for i in range(6)].count(True) for y in A.rows(W.F,None)])
W.mine(n=20)
if 'l' in pf.REAL:      # a spoiled cached table stops the prover
    p=A.plan(W.F,[],fr(20),ins=N[30:31]); T=A.job(p,W.F,fr(21))[2].b; T[784+80]=bytes([T[784+80][0]^1])
    try: A.prove(p,W.F,fr(21)); print('spoiled table RELEASED')
    except AssertionError: print('spoiled table refused')
    T[784+80]=bytes([T[784+80][0]^1]); A.prove(p,W.F,fr(21))
r,p=A.pay(W.F,[(b.addr(0,i),5,b'') for i in range(18)],fr(9),ins=N[12:30]); W.mine([join([r])]); print(B.bal(W.F))
c=A.coins(W.F); r,p=A.pay(W.F,[(b.addr(0,1),7,b'')],fr(10),ins=[],tin=c,rt=1,tout=[(a.tkey(28),10**6)]); W.mine([join([r])]); W.mine(); r2=A.pay(W.F,[],fr(14),ins=[],tin=A.coins(W.F))[0]; W.mine([join([r2])]); print('ring, sig',len(r.f.pack),len(r2.f.pack)); print(B.bal(W.F),A.bal(W.F),W.F.pool)
R0,ds,tau=found('q',3,[Device(bytes([i])*32) for i in range(5)]); Q=Host(0,R0,ds); r,p=A.pay(W.F,[(ds[1].addr([R0,1],5,tau[1]),10**6,b'')],fr(11)); W.mine([join([r])]); W.mine(n=2); print(Q.bal(W.F))
r,p=Q.pay(W.F,[(b.addr(0,1),70,b'')],fr(12),sg=(4,0,2),tout=[(b.tkey(1),9)]); W.mine([join([r])]); print(Q.bal(W.F),B.bal(W.F),r.f.n,r.f.R); V=Cols(); [V.add(Cols.serve(x.B)) for x in W.F.b]; x=Host(b); print('columns',x.bal(V)); W.mine([join([Host(a,4).pay(V,[],fr(13))[0]])]); W.back(4); W.mine(n=4); print(Q.bal(W.F),B.bal(W.F),W.n,W.P.peak,{k:(len(v),round(1e3*min(v),1)) for k,v in pf.CNT.items()},TM)
