# aims: repeated presses, parts that open on another cm, large sweeps, a node twice, tight caps
from moves import *
def play(seed):
    s=Run(seed); s.why=''; R=s.R; s.hans=s.hans[:2]+[mkhan(solo(s.rev[0],HAC),'pA',new()),mkhan(solo(s.hon[0],HAC),'pA',new())]*2
    for i in range(7): s.mine(s.tip)
    for i in range(6): s.pay(s.tip,('s',s.rev[0],HAC),22); s.pay(s.tip); s.inflate(s.tip,0)
    s.mine(s.tip); t=s.tip; s.pool=[]
    for i in range(12): s.restore(t)
    for e in w.log[-4:]:
        for q in (e.q._replace(k=new()),e.q._replace(cap=e.q.cap-1),e.q._replace(bid=e.q.bid._replace(nm='b9')),e.q._replace(seats=e.q.seats[::-1],g=len(e.q.seats)-1-e.q.g)): Approve(e.sd,q)
    for i in range(10): s.pay(t,R.choice([('s',s.rev[0],HAC),('s',s.hon[0],HAC)])); s.chainpay(t)
    for i in range(14): s.frz(t,None,15)
    for i in range(3):
        R.shuffle(s.pool); s.rivals(t,True); s.rivals(t,True)
        for j in range(12): s.ops(t)
    s.win|=events(s.tip); return s
