# loop: loops in the committed twin at short digests; abort: where runs of the sampler game stop (TA=4)
import sys,collections,traceback
if sys.argv[1]=='loop':
    from committed import *
    for two in (False,True):
        c=collections.Counter()
        for r in range(6000):
            w=CS(8,251,r,nofold=1)
            try: ob=h_loop(w,two)
            except (Rej,KeyError,ValueError): ob=[]
            a,b,x=tally(w,ob); c['acc']+=a; c['fail']+=bool(b); c['noev']+=bool(b) and not w.ev
            if b: c[b[0]]+=1
        print('loop two=%s'%two,dict(c),flush=True)
else:
    from releases import *
    for s,p in ((11,521),(13,2039)):     # the runs of blank_leaves.py; key: exception, calls down to it, whether an event has fired
        c=collections.Counter()
        for B in BS+['mix']:
            for r in range(2000):
                w=world(s,p,r); keep=[]
                try:
                    if B=='mix': tally(w,w.r.choice(HS)(w),keep)
                    rel=sim(w,w.O((0,'sn'),w.ab)[0]); w.verify(rel[0])
                    for G in ([B] if B!='mix' else w.r.sample(BS,2)+['again']):
                        if G=='again': rel=sim(w,rel[0][0][0][2]); G=w.r.choice(BS)
                        tally(w,G(w,rel),keep)
                except (Rej,KeyError,ValueError,AssertionError) as e:
                    tb=traceback.extract_tb(e.__traceback__); c[(type(e).__name__,)+tuple(f.name for f in tb[1:])+(bool(w.ev),)]+=1
        print(s,p,'stops',sum(c.values()),dict(c),flush=True)
