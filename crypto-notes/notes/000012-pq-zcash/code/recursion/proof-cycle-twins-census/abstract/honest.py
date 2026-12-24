# honest chains and doublings: flags, (accepted, new calls), nodes, fault, calls, events
from twin import *
for f in [{},{'com':1}]:
    w=World(48,2**61-1,1,**f)
    a=w.leaf(2); b=w.leaf(4); m=w.mg(a,b); v=w.mv(m)
    for i in range(200): v=w.mv(v)
    r=w.verify(v); n,why=w.extract(r[2]); print(f,r[:2],len(n or ()),why,w.t,w.ev)
    d=a
    for i in range(40): d=w.mg(d,d)
    r=w.verify(d); n,why=w.extract(r[2]); print(f,r[:2],len(n or ()),why,w.t,w.ev)
    (x,dl,n,pi),acc,vm=a      # false paths behind a short list of salts, and a short cap
    print(f,'malformed proofs accepted',[w.verify(((x,dl,n,{**pi,**e}),acc,vm))[0] for e in (dict(sib=(0,)*T,salt=()),dict(pc=pi['pc'][:1],root=w.O((x[0],'root'),pi['pc'][:1])[0]))])
