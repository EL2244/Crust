# open_merge_cases.py: cases of open_merge.py, stage 2.
import os
os.environ['ONLY']='none'
import pool_cases as tc
from pool_cases import *
from open_merge import Open,tid
tc.Node=Open; tc.ONLY[0]=''; R=RH[:120] or many(hon,range(10,46)); srt_=lambda R:sorted(R,key=lambda r:r.f.wid)
def go(T,R,k=1,pre=lambda x:0):      # a stranger shows trees to a relay that the miner chose
    def g(): n,(x,y,z_)=net(('x',1,1,'merge'),('y',1,1),('z',1,1)); x.link(y); z_.link(y); [y.submit(r.wire()) for r in R]; n.run(); pre(x); [z_.show(o,[y]) for o in T]; n.run(); a=x.n['tree'],z_ in y.ban; v=run(x,R,k); return dict(v,taken_banned=a,merged=x.n['merged'],B=x.got['tree'])
    return g
ok=lambda g,a,m:lambda:(lambda v:dict(v,good=v['good'] and v['taken_banned']==a and v['merged']==m))(g())
@case('1 a stranger merges, a relay passes it on, the miner only joins and seals',real=1)
def _(): return ok(go([merge(S,join(srt_(R)))],R),(1,0),0)
@case('2 wrapped to the depth cap, 40 trees','o.shape o.log')
def _():
    X=many(lambda i:ring(i,0,0),range(80)); T=[]
    for i in range(0,80,2):
        o=merge(S,join(srt_(X[i:i+2])))
        for _ in range(13): o=merge(S,o,ty=3)
        T.append(o)
    return ok(go(T,X),(0,1),8)
@case('3 two bands in a tree','o.band',real=1)
def _(): X=R+[frm(0,2,0,2)]; return ok(go([merge(S,join(srt_(X)))],X),(0,1),1)
@case('4 members already under a tree, or not pooled: no ask, no ban','o.bare',real=1)
def _(): return ok(go([merge(S,join(srt_(R[1:]))),merge(S,join(srt_(R[:-1]))),merge(S,join(srt_(R+[frm(0,2,0,0)])))],R),(1,0),0)
@case('5 a false top',real=1)
def _(): o=merge(S,join(srt_(R))); o.tops[0].body=flip(o.tops[0].body,9); return ok(go([o],R),(0,1),1)
@case('6 a caller\'s private payments ride last in a thin block; its rivals of seals yield','o.last',real=1)
def _():
    X=[frm(i,2,0,0) for i in range(8)]; o=merge(S,join(X)); s_=lone(frm(0,2,0,0,Wt()//60+1))
    def g(): n,(x,h_,z_)=net(('x',0,1),('h',1,1,'merge'),('z',1,1)); x.link(h_); x.from_=[h_]; z_.lst.add(x); z_.out=[(o,None)]; x.submit(s_,1); [h_.submit(r.wire()) for r in R8]; h_.put(h_.make()); x.hear(z_,('c',S.hd,0)); b=x.found(); return dict(good=len(b.fs)==16 and len(b.seals)==2,forms=len(b.fs))
    return g
@case('7 a tree padded with roots to the edge','o.log')
def _(): return ok(go([merge(S,join(srt_(R)),batch=3)],R),(0,1),1)
@case('8 another order','o.shape',real=1)
def _(): X=srt_(R); return ok(go([merge(S,join([merge(S,join(X[:3]))]+X[3:]))],R),(0,1),1)
print('open','FAILED' if C_[1] else 'OK',RE,C_)
if C_[1]: raise SystemExit(1)
