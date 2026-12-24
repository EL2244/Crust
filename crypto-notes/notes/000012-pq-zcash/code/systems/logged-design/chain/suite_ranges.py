# requests that break one range and are otherwise in order, and honest steps at the end of a range
p1=A.plan(S,[(to(db),5,b'')],rb(32),ins=NA[:2]); q1=dec(A.req(p1,0))[0]; q2=dec(Q2.req(Q2.plan(S,[],rb(32),ins=N2[:1],sg=(0,1),n=6),0))[0]; note=lambda i,v:[*q1['in'][i][:3],v,*q1['in'][i][4:]]; fill=[None,Z,bytes(LP)]
def ask(s,rule='',d=da,q=q1,**k): Pv('device: '+s,rule,lambda:why(d.approve,enc(dict(q,**k))))
takes=lambda **k:bool(da.approve(enc(dict(q1,**k))))
ask('one action',n=1,out=[],w=10**9,**{'in':[note(0,10**9)]})
ask('4,096 actions',n=4096,R=2,out=[fill]*4095,w=10**9,cap=10**9,th=[Z32]*2048,seat=[0]+[None]*2047,**{'in':[note(0,10**9)]+[None]*4095})
ask('change of 2^51',w=LIM,**{'in':[note(0,LIM-1),note(1,6)]}); pos('change of 2^51 - 1',lambda:takes(w=LIM-1,**{'in':[note(0,LIM-1),note(1,5)]}))
import signal; signal.alarm(30); ask('a place of 2^40',seat=[2**40]); ask('a threshold of 2^40',t=2**40); signal.alarm(0)      # refused at once, before 2^t is computed
ask('the place after the last','d.seat',D2[0],q2,seat=[0,len(R2[2]),None]); Pv('join at the place after the last','d.place',lambda:why(D2[0].join,[R2,len(R2[2])]))
with off('d.blank'): ask('blank record of the change','d.bk',bk=[0]); pos('blank record of a payee',lambda:takes(bk=[1]))
pos('coin on key 0',lambda:bool(Host(da,0).ask(Host(da,0).plan(S,[],Z32,ins=[],tin=[(0,bytes(38),10**6)]))))
def ripe(k): w=fork(W); w.mine(to=da.tkey(4),more=V0-lg.SUB); c=[y for y in A.coins(w.F) if y not in A.coins(S)]; w.mine(n=k); return why(lambda:must(not tr(w,forge(w.F,[A.pay(w.F,[],Z32,ins=[],tin=c)[0]]))))
pos('a coin in the block where it ripens',lambda:ripe(ru(S.t).RIPE-1)==''); Pv('a coin one block before','h.deep tr.ripe',lambda:ripe(ru(S.t).RIPE-2))
def later():
    d=Device(rb(32)); w=fork(W); mint=lambda:(w.mine(mint=[d.addr(4,rb(12))+(V0,)]),w.mine(n=MD+2)); mint(); ts=w.F.t-BACK; old={o['c'] for o in Host(d,4).notes(w.F)}; mint()
    r,p=Host(d,4).pay(w.F,[(to(db,3),77,b'debt')],Z32,ts=ts,sweep=1); return len(Host(d,4).notes(w.F))==2 and p.us==old and good(w,r)
pos('Sweep leaves a note that came after t*',later)
