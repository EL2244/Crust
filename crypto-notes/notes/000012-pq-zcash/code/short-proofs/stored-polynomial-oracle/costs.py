# Cost tables of pages, and the lower bound (printed as 'floor') on the number of pins s.
from model import *
import verify_cost as w
R=lambda x:{k:(round(v,1) if isinstance(v,float) else v) for k,v in x.items()}
print('tables')
for nm,p in(('P1',P1),('P2',P2)):
    for lK in range(9,19):
        X={m:opt(p,lK,m) for m in 'ELCJ'}
        print(nm,lK,'rehash',ceil((2**lK*p['F']+p['tag'])/p['blk']),[(m,x['calls'],round(x['all']),'st',x['stc'],round(x['st']),'m',x['m'],'s',x['s']) for m,x in X.items()])
        if lK==13:
            for m,x in X.items(): print('   ',m,R(x))
        Y={m:opt(p,lK,m,key=lambda x:x['all']+x['st']) for m in 'LJ'}; print('     best st+ld',[(m,round(x['all']+x['st']),x['m']) for m,x in Y.items()])
        if nm=='P1':
            for u in(.1,.02):
                Y={m:opt(p,lK,m,key=lambda x:(x['all']+x['st'])*u+x['ld']+x['sm']) for m in 'LJ'}
                print('     ms',u,'fixed shape ld, st+ld',[(m,round(X[m]['all']*u+X[m]['ld'],1),round((X[m]['all']+X[m]['st'])*u+X[m]['ld']+X[m]['sm'],1)) for m in 'LJ'],'best shape',[(m,round((x['all']+x['st'])*u+x['ld']+x['sm'],1),x['m']) for m,x in Y.items()])
print('grinding 16 (+2 calls)',[(m,x['t'],x['c'],x['calls']+2,round(x['all']+2),round(x['eld']-16,1)) for m in 'ELJ' for x in [opt(P1,13,m,16)]])
print('bit gates',[(m,round(x['all']),round(x['st']),x['m']) for m in 'ELJ' for x in [opt(P1,13,m,mulbits=6561)]], R(plan(P1,13,3,34,24,mulbits=6561)))
print('leaf verification',[('P1',lb,[w.units(lb,r,g) for r,g in((6,20),(4,20),(4,16),(3,20))]) for lb in(22,23,26,28)])
print('step verification, 2^26 bits at rate 2^-8 and 2^30 at rate 2^-2',[w.units(lb,r,g) for lb,r,g in((26,8,24),(30,2,22))])
print('list floor; G = largest group, or 1 for uniform positions')
def amax(n,k,K,m,s,b0,G):
    "largest a, multiple of G, with C(n/G,a/G)^G q0^-(a-k) >= 2 q^s; None if none"
    best=None;a=ceil(k/G)*G
    while G*lC(n//G,a//G)-(a-k)*b0>=256*s+1: best=a;a+=G
    return best
def err(n,k,K,m,s,b0,G,t):
    a=amax(n,k,K,m,s,b0,G); mu=((K-s-1)//m)//G*G
    return max(t*log2(mu/n), (t*log2(a/n)-1) if a else -1e9),a
for b0 in(16,32,64,256):
  for grouped in(0,1):
    out=[]
    for lm in range(0,7):
        k=2**(13-lm);n=16*k
        if log2(n)>b0: continue
        for s in range(1,120):
            t=1
            while err(n,k,8192,2**lm,s,b0,min(2**int(log2(t)),n) if grouped else 1,t)[0]>-135: t=max(t+1,30)
            x=plan(P1,13,lm,t,s); out.append((round(x['all']),round(x['all']+x['st']),2**lm,s,t))
    G=32 if grouped else 1
    print(b0,'grouped',grouped,'s=1,t=34',err(16384,1024,8192,8,1,b0,G,34),'least t',[o[4] for o in out if o[2]==8 and o[3]==1],'least s at 34',min(o[3] for o in out if o[2]==8 and o[4]<=34),'floor ld',min(out),'floor st+ld',min(out,key=lambda o:o[1]),flush=True)
print('cited list bounds: first order', R(min((plan(P1,13,lm,62,1) for lm in(1,2,3)),key=lambda x:x['all'])), 'd_delta bits',[(d,round(ceil(exp(1.5/d))*14)) for d in(.1875,.15,.1)])
for lm in range(2,8):
    f=2**lm; al=min((f/16/(f-j+1)+1/j,j) for j in range(2,f)); t=ceil(135/-log2(al[0])); print(' folded',f,al,t,plan(P1,13,lm,t,1)['calls'])
