# a number mined above a seen number eight or more higher awaits Audit; an honest number after a fork is credited
from scenes import *
from collections import Counter as C
HO=lambda s,ad,m,v=20:W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=v,off=False,ad=ad)[0]
def plant(sd,gap,wipe):
    s=S(sd); A,B=s.w; s.go(sd); x=B.issue()
    for ms in ((0,2),(4,),(6,),(8,),(10,)): s.mine([HO(s,x,m) for m in ms]); s.go(1)
    s.go(gap); f=HO(s,x,1,21); s.mine([f]); s.go(5); c=f.pairs[0][0]; r=c in B.notes
    if wipe: B=s.wipe(1); s.go(3)
    r2=c in B.notes; s.aud(B,True); return r,r2,c in B.notes
def forked(sd): # 9 is seen, forked out; honest 1.. : number 1 voided, fork drops the void and 9, mines 1
    s=S(sd,mints=4); A,B=s.w; a=B.issue(); s.paid(A,a,gap=P.fin+2); W.R.b=0; W.R.lagT=0; s.go(1+sd); p,f=s.pay(A,a,debt=91); s.paid(A,a,7,gap=1); r,fr=s.pay(A,None,0,debt=91); s.mine([fr]); s.sync(); q,fq=s.pay(A,a); m=q['m']; s.mine([fq]); s.sync(); s.go(2); s.fork(4); s.mine(); s.mine(); s.mine([f]); s.go(4); return m,s.cm(p) in s.tip.leaf,s.cm(p) in B.notes
for o in ({},dict(belowtop=0),dict(retest=0)):
    for gap in (4,2*P.E):
        d=C()
        for sd in range(8): W.setR(**o); d[plant(sd,gap,1)]+=1
        print(o,'plant',gap,'blocks on; credited before wipe, after, after Audit',dict(d),flush=True)
    for oo in ({},dict(cut=0)):
        d=C()
        for sd in range(8): W.setR(**o,**oo); d[forked(sd)]+=1
        print(o,oo,'fork drops number 9: m, 1 mined, 1 credited',dict(d),flush=True)
