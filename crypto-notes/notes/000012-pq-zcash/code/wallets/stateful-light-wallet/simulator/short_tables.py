# a table that ends below the last tip: cut back to it, or leave the session unanswered
from pairs import *
def st(w,sd,k,cp):
    s,A,B,C,b,c=base(sd); fs=[s.pay(A,[b,c][w])[1] for _ in range(k)]
    if cp: es=W.parse(fs[0])[0]; fs.append(W.advb(s.g,s.tip,lambda pl:[],lambda pl:W.mk(es+[bytes(16)],[],b''),len(es)))
    s.mine(fs); bal=[]
    for t in range(8): s.srv.lag=[0,3][t%2]; s.sync(B); bal.append(len(B.live())); s.mine()
    del s.srv.lag; return server(s,'w1'),bal
def snd(w,sd): # does a send right after a short table wait iff the wallet's last send is cut?
    s,A,B,C,b,c=base(sd); d=B.issue(); s.paid(A,d,gap=3); s.srv.lag=[0,4][w]; s.mine(); s.sync(A); q,f=s.pay(A,d); del s.srv.lag; return (len(f.memo),s.tip.l-f.anc.l) if f else q
for cl in (1,2):
    for k,cp in ((1,0),(2,0),(1,1),(2,1)):
        d=0
        for sd in range(1,7):
            v=[]
            for w in (0,1): W.setR(cutlow=cl); v.append(st(w,sd,k,cp))
            d+=v[0][0]!=v[1][0]
        print('cut' if cl==1 else 'unanswered',k,'notes, copy',cp,'servers differ',d,'of 6; notes held',v[0][1],flush=True)
    W.setR(cutlow=cl); x=snd(0,1); W.setR(cutlow=cl); print('repeat after a full / short table',x,snd(1,1))
