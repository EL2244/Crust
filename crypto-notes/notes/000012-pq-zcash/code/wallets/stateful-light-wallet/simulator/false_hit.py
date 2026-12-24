# a lying server files a pending form's nullifiers as a hit and spoils the row: does any server's view show the owner
from scenes import *
class Liar(W.Server):
    at=None; fm=None
    def index(s,b,last=False):
        ix=W.Server.index(s,b,last)
        if s.fm and b.l==s.at:
            ix=dict(ix); y=(b.l-1)//P.E
            for n,c,l,i in W.stubs(s.fm,y):
                if n[0]=='w': ix[n]=[(c,l,s.fm,i)]
        return ix
def hit(w,sd,lie,old=1):
    W.setR(); s=S(sd,n=3,mints=3); A,B,C=s.w; b=B.issue(); c=B.issue(); s.paid(A,b); s.paid(C,c,gap=P.fin+1)
    while s.tip.l%P.E!=P.lag+4: s.go()
    fa=s.pay(A,b)[1]; fc=s.pay(C,c)[1]; s.go(8)
    L=Liar(); s.mine()
    if lie: L.fm=[fa,fc][w]; L.at=s.tip.l-(W.R.TR-1 if old else 0); L.spoil={L.fm.txid}
    A.sync(L,s.tip); n0=len(s.srv.log); s.go(3,A)
    return [z[1:] for z in L.log],[z[1:] for z in s.srv.log[n0:] if z[0]=='w0']
for lie,old in ((1,1),(1,0),(0,1)):
    v=[(hit(0,sd,lie,old),hit(1,sd,lie,old)) for sd in range(1,9)]
    print('false hit',lie,'oldest block',old,': liar differs',sum(a[0]!=b[0] for a,b in v),'next server differs',sum(a[1]!=b[1] for a,b in v),'/8')
