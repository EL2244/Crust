# Tests that every failure has an event. usage: hostile.py RUNS DIGEST_BITS PRIME [com]
# The flag com runs the game on the log in place of the hashed twin. The game has no records, so the three
# attacks on records (h_vl, h_ship, h_listcol) do not apply to it, and their rows are zero.
from provers import *
import sys,collections
R=int(sys.argv[1]); s,p=int(sys.argv[2]),int(sys.argv[3]); f=dict((k,1) for k in sys.argv[4:])
print('flags',f,'s',s,'p',p,'runs',R)
print('prover acc fail fail_no_event ev_rate realised_bound closed_bound maxQ maxfresh_offev unstable only')
for H in HS+['mix']:
    acc=fl=fn=ev=un=mq=mf=0; bd=cb=0; only=collections.Counter()
    for r in range(R):
        w=World(s,p,r*977+13,**f); keep=[]; bad=[]; fr=0
        for G in ([H] if H!='mix' else w.r.sample(HS,3)):
            try: ob=G(w)
            except (Rej,KeyError,ValueError): ob=[]      # the attacker could not finish a proof; verifier and extractor run below, outside this handler
            a,b,x=tally(w,ob,keep); acc+=a; bad+=b; fr=max(fr,x)
        e={x[0]+x[2] for x in w.ev}; ev+=bool(e); bd+=min(1,w.bound()); Q=w.t; mq=max(mq,Q)
        cb=max(cb,w.S/max(Q,1)**2)
        if bad:
            fl+=1; fn+=not e
            if len(e)==1: only[min(e)]+=1
        if not e:
            mf=max(mf,fr); un+=any(w.extract(t)[0]!=nd for t,nd in keep)
    print(getattr(H,'__name__',H),acc,fl,fn,round(ev/R,3),round(bd/R,3),'S/Q^2<=%.3f'%cb,mq,mf,un,dict(only),flush=True)
