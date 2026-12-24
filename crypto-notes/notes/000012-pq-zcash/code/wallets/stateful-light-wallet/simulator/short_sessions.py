# two-world comparison: does a short session before a send move credits; does one receipt below W show to the server
from scenes import *
HO=lambda s,ad,m,v=20:W.hostile(None,[0],s.tip,s.g,m=m,i=0,z=0,v=v,off=False,ad=ad)[0]
def tick(s,n=1):
    for _ in range(n): s.mine(); s.mine(); s.mine(); s.sync()
def pair(w,sd,k): # timed sessions 3 blocks apart, every phase of the epoch; the payee or a stranger sends
    s=S(sd,n=3); A,B,C=s.w; s.go(P.E+sd); x=B.issue(); s.mine([HO(s,x,0)]); tick(s,2); fs=[HO(s,x,m) for m in range(1,k+1)]; s.mine(fs); s.mine(); s.mine(); X=[B,C][w]; X.sync(s.srv,s.tip,extra=True); g=s.pay(X,A.issue())[1]; s.mine([g]); s.sync(); sh={}
    for t in range(12):
        for n in B.shown_bal(): sh.setdefault(n.cm,t)
        tick(s)
    return [B.credit[f.pairs[0][0]][0] for f in fs],[sh.get(f.pairs[0][0]) for f in fs],g and (len(g.pairs),g.e,g.anc.l)
def one_below(w,sd): s=S(sd,n=3); A,B,C=s.w; b,c=B.issue(),C.issue(); s.paid(A,b); s.paid(A,c,gap=7); B=s.wipe(1,0); n=len(s.srv.log); s.paid(A,[b,c][w]); s.go(6); return [z for z in s.srv.log[n:] if z[0]==B.name]
for o in ({},dict(ownonly=0)):
    for k in (1,5):
        d=[0,0,0]; u=0
        for sd in range(16):
            v=[]
            for w in (0,1): W.setR(**o); v.append(pair(w,sd,k))
            d=[x+(y!=z) for x,y,z in zip(d,*v)]; u+=sum(not x[2] for x in v)
        print(o,k,'notes: read, shown, form differ',d,'of 16; unsent',u,flush=True)
for o in ({},dict(twoW=0)):
    d=0
    for sd in range(6):
        v=[]
        for w in (0,1): W.setR(**o); v.append(one_below(w,sd))
        d+=v[0]!=v[1]
    print(o,'one receipt below W: server differs',d,'of 6')
