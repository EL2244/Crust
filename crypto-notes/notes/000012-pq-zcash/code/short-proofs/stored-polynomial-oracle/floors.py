# Crossovers with a free threshold, lower bounds ('floors') on the hash calls of any checker, and the subfield thresholds in exact arithmetic.
from fractions import Fraction as Fr
from model import *
# 1 crossovers when the threshold a is free (counting list)
def free(lK,key):
    o=[]
    for lm in range(1,8):
        k=2**(lK-lm);n=16*k;per=256-log2(2**lK-1)
        for t in range(34,60):
            a=max(k,floor(n*2**(-135/t)*(1-1e-12))+1); B=lC(n,k)-lC(a,k)
            x=plan(P1,lK,lm,t,ceil((135+B)/per)); o.append((round(key(x),1),2**lm,t,x['s']))
    return min(o)
K={'ld':lambda x:x['all'],'sl':lambda x:x['all']+x['st'],'ms100':lambda x:(x['all']+x['st'])*.1+x['ld']+x['sm'],'ms20':lambda x:(x['all']+x['st'])*.02+x['ld']+x['sm']}
for lK in range(13,19):
    for nm,f in K.items(): print(lK,nm,'a=k',round(f(opt(P1,lK,'L',key=f)),1),'free a',free(lK,f),'J',round(f(opt(P1,lK,'J',key=f)),1))
# 2 lower bounds on the hash calls of any checker at depth top and below, by branch and bound in exact arithmetic
be=lambda m,n,r: Fr(comb(m,r),comb(n,r)) if r<=m else Fr(0)
def floor_calls(top,lam,budget,grid,start):
    "budget: one total budget (union over all attacks), else a fixed cap on each layer; grid: ratio between values of M; start: the search looks below this value"
    N=[2**j for j in range(top,15)]+[2**14]*3; n=len(N)
    mu=[(8192-25)//(8*2**(14-j)) for j in range(top,15)]+[(2*b*1024-25)//(2*b) for b in(3,2,1)]
    Ms=sorted({ceil(grid**e) for e in range(ceil(14/log2(grid))+1)})
    A={(i,j):[M for M in Ms if M<N[i] and M*N[j]//N[i]>mu[j]] for i in range(n) for j in range(i+1,n)}
    cnt=sum(map(len,A.values()))+n; th=Fr(cnt if budget else 1,2**lam)
    lb=[next(r for r in range(200) if be(mu[j],N[j],r)<=th) for j in range(n)]; g={}
    for i,j in A:
        for r in range(lb[i],min(N[i],60)+1):
            b=0
            for M in A[i,j]:
                f=be(M,N[i],r)
                while f*be(mu[j],M*N[j]//N[i],b)>th: b+=1
            g[i,j,r]=b
    best=[start,None]
    def dfs(j,l,s,p):
        if s+sum(l[j:])>=best[0]: return
        if j==n: best[:]=[s,p]; return
        for r in range(l[j],min(N[j],60)+1):
            if s+r+sum(l[j+1:])>=best[0]: break
            dfs(j+1,l[:j+1]+[max(l[x],g[j,x,r]) for x in range(j+1,n)],s+r,p+[r])
    dfs(0,lb,0,[]); return cnt,best
for lam,s in ((135,340),(128,324)): print('depth 7 and below, any budget, error 2^-%d: attacks, floor'%lam,*floor_calls(7,lam,1,2,s),flush=True)
for lam,s in ((135,363),(128,345)): print('depth 7 and below, a cap on each layer, error 2^-%d: attacks, floor'%lam,*floor_calls(7,lam,0,1.1,s),flush=True)
print('binary top, a cap on each layer, error 2^-135: attacks, floor',*floor_calls(0,135,0,1.1,430),flush=True)
print('leaf layer, 33 queries',log2(be(1020,2**14,33)))
# 3 points in a subfield: log2 q0, s, agreement b, whether the pigeonhole family is large enough, log2 error
for q0,s,b in((16,1,1408),(16,1,1440),(64,1,1088),(16,18,1088),(16,19,1088),(64,6,1088),(64,7,1088)):
    print(q0,s,b,comb(512,b//32)**32>=2**(256*s+1+(b-1024)*q0),34*log2(b/16384)-1)
print('agreement 1056',34*log2(1056/16384)-1)
# 4 factors gained over rehashing; v is the cost of verifying a separate proof (0 in the in-step regime)
import verify_cost as w
V=lambda lb:sorted(w.units(lb,r,g) for r,g in((6,20),(4,20),(4,16),(3,20)))
L=opt(P1,13,'L'); ld,un,ms=L['all'],2*L['all']+L['st'],MEASURED['load']
print('work outside the circuit, in units: %.0f at 100 us, %.0f at 20 us; with 12 ms for the coefficients %.0f'%(ms/.1,ms/.02,(ms+12)/.02))
for nm,a,b,lb in(('union',un,12288,23),('union, inputs only',un,4900,23),('load',ld,4096,22),('load, 100 us',ld+ms/.1,4096,22),('load, 20 us',ld+ms/.02,4096,22),('load from a list, 20 us',ld+(ms+12)/.02,4400,22)):
    print(nm,round(a),b,'in-step %.2f'%(b/a),'separate %.2f to %.2f'%(b/(a+V(lb)[-1]),b/(a+V(lb)[0])))
# rehashing against a load at the next power of two: the number of elements at which the two cost the same
for nm,p,v in(('P1',P1,0),('P2',P2,0),('P1, separate, cheapest',P1,V(22)[0]),('P1, separate, dearest',P1,V(22)[-1])):
    print('break-even',nm,next(N for N in range(256,2**14) if (N*p['F']+p['tag'])/p['blk']>=opt(p,max(9,(N-1).bit_length()),'L')['all']+v))
G=opt(P1,13,'L',16); print('16 bits of grinding: units saved %.1f, ms %.2f, break-even us per unit %.1f'%(ld-G['all']-2,2**16*COMP,2**16*COMP*1e3/(ld-G['all']-2)))
print('share of a step: %.1f%% to %.1f%%'%tuple(100*(ld-128)/w.units(*a) for a in((30,2,22),(26,8,24))))
