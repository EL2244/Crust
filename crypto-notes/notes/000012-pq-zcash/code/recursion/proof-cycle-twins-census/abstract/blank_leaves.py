# hostile provers in the sampler game. usage: TA=4 blank_leaves.py RUNS DIGEST_BITS PRIME [free]
from releases import *
R,s,p=map(int,sys.argv[1:4]); f={k:1 for k in sys.argv[4:]}; tot=collections.Counter()
for B in BS+['mix']:
    c=collections.Counter(); only=collections.Counter()
    for r in range(R):
        w=world(s,p,r,**f); keep=[]; bad=[]
        try:
            if B=='mix': a,b,x=tally(w,w.r.choice(HS)(w),keep); c['acc']+=a; bad+=b      # work before the first request
            rel=sim(w,w.O((0,'sn'),w.ab)[0]); c['simok']+=w.verify(rel[0])[0]
            for G in ([B] if B!='mix' else w.r.sample(BS,2)+['again']):
                if G=='again': rel=sim(w,rel[0][0][0][2]); G=w.r.choice(BS)
                a,b,x=tally(w,G(w,rel),keep); c['acc']+=a; bad+=b
        except (Rej,KeyError,ValueError,AssertionError): c['abort']+=1; c['abort_noev']+=not w.ev
        e={x[0]+x[2] for x in w.ev}; c['stop']+=sum(any(n[0] is None for n in nd.values()) for t,nd in keep)
        if bad:
            c['fail']+=1; c['fail_no_event']+=not e
            if len(e)==1: only[min(e)]+=1
        if not e: c['unstable']+=any(w.extract(t)[0]!=nd for t,nd in keep)
    print(getattr(B,'__name__',B),dict(c),dict(only),flush=True); tot+=c
print('total',s,p,f,dict(tot))
