# true loops: the verifier accepts cyclic structures; each needs an event. usage: loops.py RUNS DIGEST_BITS PRIME TWO_NODES [com]
from provers import *
import sys,collections
R,s,p,two=map(int,sys.argv[1:5]); f=dict((k,1) for k in sys.argv[5:]); c=collections.Counter(); Q=0
for r in range(R):
    w=World(s,p,r+int(s)*10**6,nofold=1,**f)
    try: ob=h_loop(w,two)
    except (Rej,AssertionError): ob=[]
    Q+=w.t
    for o in ob:
        c['tries']+=1; ok,fr,top=w.verify(o)
        if ok:
            c['accepted']+=1; c['why_'+str(w.extract(top)[1])]+=1; e=sorted({x[0]+x[2] for x in w.ev}); c['noevent']+=not e
            c['late leaf fill or guessed row']+=any(x[2]=='leaf' and w.D and x[1]>w.t-12 for x in w.ev)
            if len(e)<=2: c['ev_'+'+'.join(e)]+=1
print(sys.argv[1:],dict(c),'mean calls',Q/R,'2^-s * tries',c['tries']/2**s)
