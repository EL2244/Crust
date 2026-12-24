# era_close.py N.. : name set and close of an era at size. ns a name; G = top bytes ground to zero
import sys; from ledger import *
import numpy as np
def names(k,n,g): a=np.random.default_rng(k).integers(0,2**64,(n,4),dtype=np.uint64); a[:,3]>>=np.uint64(8*g); return a
for n,g in(3<<19,0),((3<<19)-1,3),((3<<20)+2,0): v=[x.tobytes() for x in names(n,n,g)]; s=NS(); s.add(v); assert Close(s,7,P4).out()==(File(v,7).rec,zfl(P4,7,v)); print('C = Python on',n,'names')
for n in map(int,sys.argv[1:]):
  for g in(0,3)[:1+ev('G')]:
    s=NS(); B=1<<14; ta=th=mx=0; T=time.perf_counter
    for k in range(n//B): a=names(k,B,g); p=a.ctypes.data; t=T(); K_.ns_any(s.h,p,B); u=T(); K_.ns_add(s.h,p,B); mx=max(mx,T()-u); ta+=T()-u; th=u-t
    n=len(s); o=[]
    for w in 0,P4:
        c=Close(s,5,w); st=[]; d=0
        while not d: t=T(); d=c.step(n//512+1); st.append(T()-t)
        o.append('%s %.0f ns (%.1f s, %d steps, longest %.0f ms)'%('Q' if w else 'M',1e9*sum(st)/n,sum(st),len(st),1e3*max(st))); r=c.out(); del c
    t=T(); zlc(P4,1,[Z]*B); print(n,'names, ground bytes',g,'tops',len(r[0])//64-2,'| file %.0f (longest block of 2^14 %.0f ms), test (full) %.0f | close'%(1e9*ta/n,1e3*mx,1e9*th/B),*o,'| zl %.0f ns a leaf'%(1e9*(T()-t)/B),flush=True); del s
