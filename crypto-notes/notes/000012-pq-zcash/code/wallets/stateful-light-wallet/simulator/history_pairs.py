# two-world comparison on joint_wallet: history asks, epoch turns and the payment pairs that apply
import sys,collections
from pairs import *
HO=lambda s,ad,m,v=20:W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=v,off=False,ad=ad)[0]
def held(k):
    def g(w,sd):
        s,A,B,C,b,c=base(sd); a=A.issue(); X=[A,C][w]
        for _ in range(k): s.pay(X,B.issue())
        s.go(4*P.E); return dict(serverA=server(s,'w0'))
    return g
def mined(w,sd): s,A,B,C,b,c=base(sd); s.paid([A,C][w],B.issue()); s.go(3*P.E); return dict(serverA=server(s,'w0'))
def at_turn(d):
    def g(w,sd):
        s,A,B,C,b,c=base(sd)
        while (s.tip.l+1)%P.E!=P.E-1: s.go()
        f=s.pay(A,[b,c][w])[1]; s.mine([f])
        for _ in range(d): s.mine()
        s.go(2*P.E); return dict(serverB=server(s,'w1'))
    return g
def edge(w,sd): s,A,B,C,b,c=base(sd); x=[B,C][w].issue(); [ (s.mine([HO(s,x,m)]),s.go(1)) for m in range(8)]; s.go(2*P.E); return dict(serverB=server(s,'w1'))
def copy_stretch(w,sd):
    s,A,B,C,b,c=base(sd); p,f=s.pay(A,[b,c][w]); e=W.parse(f)[0][[t[0] for t in f.plan.sl].index('out')]; s.mine(); s.mine(); s.sync(B); s.tip=s.tip.path[s.tip.l-2]; B.head=s.tip
    s.mine([f,W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk([e,bytes(16)],[],b''),1)]); s.mine()
    for _ in range(P.E): s.mine(); s.mine(); s.mine(); s.mine(); s.sync(B)
    return dict(serverB=server(s,'w1'),stretch=B.c['stretch'])
def old_young(w,sd): # a refused main ask; the input is old or young
    s,A,B,C,b,c=base(sd); a=A.issue()
    while xl(s.tip.l+1-W.R.b)==xl(s.tip.l-W.R.b) or s.tip.l<2*P.E+5:
        if s.tip.l%P.E==1 and s.tip.l>2*P.E: s.mine([HO(s,a,0,900)]); s.sync()
        else: s.go()
    s.srv.refuse=1; s.go(); keep=[x[0].cm for x in A.live() if (x[0].v==900)==w and x[0].v>100][0]; only(s,A,keep); return dict(mempool=s.pay(A,b)[1] is None)
def reproof(w,sd): s,A,B,C,b,c=base(sd); X=[A,C][w]; p,f=s.pay(X,B.issue()); s.go(end(f.e)-s.tip.l+1); g=X.form(p,3); s.go(1); g=g or X.form(p,3); s.mine([g]); s.go(3*P.E); return dict(serverA=server(s,'w0'),ok=g is None)
PA=dict(who=who,mined=mined,held1=held(1),held4=held(4),held5=held(5),reproof=reproof,turn0=at_turn(0),turn_asleep=at_turn(12),edge=edge,copy_stretch=copy_stretch,old_young=old_young,hit1=hits(1),hit3=hits(3),copied=copied,fork=fork_,spoil2=spoil(2),copy_ack=copy_ack,ack_2addr=ack(2,4),ack_first=ack_first,own_send=own_send,hot=hot,retry_named=retry_named,cancel_next=cancel_next,lent=lent,lent_busy=lent_busy,drop_next=drop_next,void_or_pay=void_or_pay)
for n,g in PA.items():
    for fl in ['']+dict(held1='tight',turn_asleep='echo').get(n,'').split():
        d=collections.Counter()
        try:
            for sd in range(1,7):
                v=[]
                for w in (0,1): W.setR(**({fl:0} if fl else {})); v.append(g(w,sd))
                for k in v[0]: d[k]+=v[0][k]!=v[1][k]
            print(n,fl and '[-%s]'%fl,' '.join('%s:%s'%(k,'same' if not c else 'DIFF%d/6'%c) for k,c in d.items()),flush=True)
        except Exception as e: print(n,'ERR',repr(e)[:80],flush=True)
