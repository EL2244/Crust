# Honest steps pass: lifts, sync, update and val on a lazy oracle. A step that the box would refuse fails an assertion.
import random
from collections import Counter
def cell(seed,bits):
    R=random.Random(seed); T={}; H=lambda *p:T.setdefault(p,R.getrandbits(bits))
    lg=R.choice([0,1,2]); E=1<<lg; L=R.randrange(E); ep=lambda l:max(l-1-L,0)//E; n=7*E
    def tr(t,l,d): return 0 if not l else l[0] if d==0 else H(t,tr(t,l[:1<<d-1],d-1),tr(t,l[1<<d-1:],d-1))
    def path(t,l,d,i):
        if d==0: return []
        h=1<<d-1; return path(t,l[:h],d-1,i)+[(0,tr(t,l[h:],d-1))] if i<h else path(t,l[h:],d-1,i-h)+[(1,tr(t,l[:h],d-1))]
    def climb(t,x,p):
        for b,s in p: x=H(t,s,x) if b else H(t,x,s)
        return x
    F=[sorted({R.getrandbits(bits) for _ in range(R.randrange(5))}|({0} if R.random()<.3 else set())) for _ in range(9)]
    gaps=lambda f:list(zip([0]+F[f],F[f]+[0])); fl=lambda f:[H('gap',*g) for g in gaps(f)]; roots=lambda e:[tr('hn',fl(f),3) for f in range(e)]
    an=[];op=[];two=[]
    for l in range(n+1):
        a=[an[k] for k in range(l) if ep(k)==ep(l)-1]; b=[an[k] for k in range(l) if ep(k)==ep(l)]; assert max(len(a),len(b))<=2*E
        two.append((a,b)); w=H('lt',tr('lt',a,lg+1),tr('lt',b,lg+1)) if l else 0; op.append((ep(l),l,tr('hn',roots(ep(l)),4),w)); an.append(H('an',*op[-1]))
    def lift(k,l):
        a,b=two[l]; s=int(ep(k)==ep(l)); lst=(a,b)[s]; i=[x for x in range(l) if ep(x)==ep(k)].index(k)
        p=path('lt',lst,lg+1,i)+[(s,tr('lt',(b,a)[s],lg+1))]; assert len(p)==lg+2 and climb('lt',an[k],p)==op[l][3] and H('an',*op[l])==an[l]
    def read(q,f,l):
        i=[i for i,(x,y) in enumerate(gaps(f)) if x<q and (y==0 or q<y)][0]
        assert climb('hn',fl(f)[i],path('hn',fl(f),3,i)+path('hn',roots(ep(l)),4,f))==op[l][2]
    first=lambda e:min(l for l in range(n+1) if ep(l)==e)
    def sync(k,l,f0,x):
        lift(k,l); [read(H('nf',x,f),f,l) for f in range(f0,ep(l))]; return (an[k],an[l],[(f0,ep(l),x)])
    def upd(new,old,join):
        assert old[1] in new[:2]
        if join: (a,b,x),(c,d,y)=old[2][0],new[2][0]; assert x==y and c<=b; return (old[0],new[1],[(a,d,x)])
        return (old[0],new[1],new[2]+old[2])
    l=R.randrange(1,n+1); e=ep(l); notes=[(R.getrandbits(60),R.randrange(l)//E) for _ in range(4)]; old=[(x,b) for x,b in notes if b<e]
    if any(H('nf',x,f) in F[f]+[0] for x,b in old for f in range(b,e)): return 'refused'
    if not old: return 'pay'
    c=None
    for x,b in old:
        d=None
        for f in range(b,e): s=sync(first(f),first(f+1),f,x); d=s if d is None else upd(s,d,1)
        c=d if c is None else upd(c,d,0)
    if l!=first(e): lift(first(e),l)
    assert c[1]==an[first(e)] and len(c[2])<=4 and all(any(y==x and f0<=b and f1==e for f0,f1,y in c[2]) for x,b in old); return 'val'
for bits in (6,60): print('oracle bits',bits,dict(Counter(cell(s,bits) for s in range(1500))))
