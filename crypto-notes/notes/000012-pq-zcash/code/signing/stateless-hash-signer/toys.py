# toy checks, exact or exhaustive
import itertools as it, math
from fractions import Fraction as F
from collections import Counter
# cover bound: all lists of Q digests
def cover(M,k,t,Q,N):
    ds=list(it.product(range(M),*[range(t)]*k)); dist=Counter()
    for L in it.product(ds,repeat=Q):
        f=F(0)
        for I in range(M):
            y=F(1)
            for i in range(k): y*=F(len({d[1+i] for d in L if d[0]==I}),t)
            f+=y/M
        dist[f]+=1
    tot=sum(dist.values()); B=lambda g: math.comb(Q,g)*F(1,M)**g*(1-F(1,M))**(Q-g)
    e1=lambda g:1-(1-F(1,t))**g; e2=lambda g:1-2*(1-F(1,t))**g+(1-F(2,t))**g
    X=sum(B(g)*e1(g)**k for g in range(Q+1)); X2=sum(B(g)*(e1(g)/t+(1-F(1,t))*e2(g))**k for g in range(Q+1))
    m=sum(f*c for f,c in dist.items())/tot; v=sum((f-m)**2*c for f,c in dist.items())/tot
    fs=sorted(dist); ok=True
    for x in (X*F(11,10),X*2,X*3):
        cum=F(0); e=F(0)
        for f in fs:
            n=cum+F(dist[f],tot); e+=max(x,f)*(n**N-cum**N); cum=n
        ok&= e<=x+N*X2/M/(4*(x-X))
    return m==X, v<=X2/M, ok
print('cover (mean, variance, maximum)',[cover(*a) for a in ((2,2,2,3,3),(3,2,2,4,2),(2,2,3,4,5),(4,1,3,4,9),(2,3,2,4,4))])
# routing rows: free hash; v chains, d rows, window w; all digests and selectors; tags and values are forced by the rows
def route(v,d,w,drop=None):
    b=[min(max(v*(2*j+1)//(2*d)-w//2,0),v-w) for j in range(d)]; bad=sat=0; miss=0
    for a in it.product(range(4),repeat=v):
        if sum(a)!=d: continue
        s_=0; win=True
        for i,x in enumerate(a):
            s_+=x
            if x and not 0<=i-b[s_-1]<w: win=False
        some=False
        for s in it.product(range(w+1),repeat=d):
            c=[int(x==w) for x in s]+[1]; e=[c[j]*c[j+1] for j in range(d)]+[1]
            if c[d-1] or any(c[j]*e[j+1] for j in range(d)): continue
            g=[0]*d; walk=[None]*d
            for j in reversed(range(d)):
                g[j]=g[j+1] if c[j] else b[j]+s[j]; walk[j]=[c[j]+e[j]]+(walk[j+1] if c[j] else [])
            x=[0,0,0]
            for j in range(d): x[c[j]+e[j]]^=1<<g[j]
            if any(x[p]!=sum(1<<i for i in range(v) if a[i]>p) for p in range(3) if drop!=p): continue
            sat+=1; some=True
            if not all(a[i]==0 or any(g[j]==i and walk[j]==list(range(a[i]-1,-1,-1)) for j in range(d)) for i in range(v)): bad+=1
        miss+= win and not some
    return sat,bad,miss
print('routing (solutions, unsound, windowed without solution)',[route(*a) for a in ((3,4,2),(4,5,2),(4,6,3),(5,6,2))],' mask dropped',[route(4,5,2,p)[1] for p in range(3)])
