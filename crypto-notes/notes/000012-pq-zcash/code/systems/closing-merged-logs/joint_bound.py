# Bits of the joint bound on supply and theft, each alone, extractor times and log bytes a payment.
import os,sys; sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/merge-bound'))
from merge_bound import *
A=six()
def emin(T,**kw):
    D=kw.get('Delta',0); b=9e9
    for a0 in ([y/D for y in (.1,.2,.3,.4,.5,.6,.7,.8)] if D else [2.**(-i/2) for i in range(14,28)]):
        for de in ([0] if D else [y/64 for y in (0,.125,.25,.5,1)]):
            for x,s in SH: b=min(b,err(T,A,64,a0,de,x,s,8190,64,use=64,**kw))
    return b
tot=lambda T:T*2.**-132+T*T*2.**-257+emin(T)+2*emin(T,Delta=65)+T*T*2.**-256+T/wf(32)
for goal in (.5,2.**-20):
    lo,hi=90,120
    for _ in range(12):
        m=(lo+hi)/2
        if tot(2.**m)<=goal: lo=m
        else: hi=m
    print('joint, error',goal,'bits',lo,'all',float(emin(2.**lo)),'path',float(emin(2.**lo,Delta=65)),flush=True)
p={}; e=err(2.**116,A,64,2.**-10,2.**-8,(16,8,2),(.16,.2,.64),8190,64,use=64,parts=p); print(float(e),{a:float(c) for a,c in p['any two'].items()},p['wb'])
print(sorted(((round(float(v),3),a) for a,v in p['ch'].items()),reverse=True)[:5])
print('log a payment',12*64+4+433+64+128)
for lab,f in (('theft',lambda T:T*2.**-132+T*T*2.**-257+2*emin(T,Delta=65)+T*T*2.**-256+T/wf(32)),('supply',lambda T:T*2.**-132+T*T*2.**-257+emin(T))):
    lo,hi=110,120
    for _ in range(11):
        m=(lo+hi)/2
        if f(2.**m)<=.5: lo=m
        else: hi=m
    print(lab,lo,flush=True)
