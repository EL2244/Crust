# shared key sets under a replayed coin: two caches that differ in trip 2's needs only.  Counts slots of trip 2 with equal key bytes and unequal uploads (one secret, one matrix, two rows: the difference shows both)
from sync import *
setup(lgE=6,lag=15,lgL=8,ledger=1); Q.small=0; Q.share=1; L.seed(C.c_uint64(3)); n=Node(); a=d.Acct(b'a'); k=H(1,Z); box=Real()
for h in range(44):
    j=junk(h+10,4) if h>12 else []
    if h==30: y=[x for x in j if len(x.memo)==128][0]; dt=d.cut(d.View(y,0))[0]; y.memo=y.memo[:2]+d.tag(29,k,dt,0,y.A[0])+y.memo[10:]
    n.add(raw=j)
class Tape(Server):
    def answer(s,t,up): s.tape.append((t[0],up)); return Server.answer(s,t,up)
for off in (('bind',),()):
    T=[]
    for ex in (b'',k):
        R=Reader([a],box,ex,off); c=R.sync(blank(24),Server(n,27))[0]; s=Tape(n); s.tape=[]; st=R.sync(c,s,Z)[1:]; u=dict(s.tape)['A']; w=len(u)//4; T.append([u[i*w:i*w+w] for i in range(4)])
    print('cache bound' if not off else 'cache not bound',st,'slots with one secret, two uploads:',sum(x[-40960:]==y[-40960:] and x!=y for x in T[0] for y in T[1]))
