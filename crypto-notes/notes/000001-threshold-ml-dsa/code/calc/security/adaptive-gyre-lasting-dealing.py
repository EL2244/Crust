# The hiding step of the lasting dealing (proofs/adaptive-gyre.md, "The lasting dealing") over F_10007, by the counting check of
# adaptive-gyre-view-counts.py. The secret is (s1, s2), one coefficient each, and three sets of dealers
# each open t = A s1 + s2 and xi + c s1, under a fresh mask xi.
# Real: shares at degree f + a, gives to f fallen positions, revealed shares, steps 1 to 3 with streams, items, Sigma and the opened value.
# Ideal: streams are independent variables, weights and challenges are constants of F_10007, and all dealings are honest. The committee deals to
# itself. Key polynomials, leaves, the coin values behind rho and the encrypted share are left out, and binding is not tested.
# A share has two values here, so one more equation gives the key. At full size a header shows one value of the extension field.
# Rows are (N, f, a). The last figure counts the runs in which the view, solved alone, gives the true s1.
# The last sixteen rows are controls that must fail: two headers at one position, no chi, a + 1 revealed positions, no mask on the key.
# Run: python3 adaptive-gyre-lasting-dealing.py
import random
from _adaptive_gyre_counting import *
def trial(n,f,a,rnd,off=()):
    d=f+a; coin=[]
    def var(): coin.append(rnd.randrange(p)); return Lin({len(coin)-1:1})
    poly=lambda:[var() for _ in range(f+1)]
    at=lambda P,x:sum((c*pow(x,k,p) for k,c in enumerate(P)),Z())
    add=lambda *t:[sum((P[k]*c for c,P in t),Z()) for k in range(f+1)]
    ev=lambda l:sum(v*(1 if k==-1 else coin[k]) for k,v in l.items())%p
    view=[]; show=lambda l:view.append(l-ev(l)); showp=lambda P:[show(c) for c in P]
    S=list(range(1,n+1)); C=rnd.sample(S,f); V=rnd.sample([j for j in S if j not in C],a+(1 if 'reveal' in off else 0))
    twin=rnd.choice([j for j in S if j not in C and j not in V])   # an honest position that runs two copies in each row
    A=rnd.randrange(2,p); s=[poly(),poly()]; v=[[poly() for _ in range(d)] for _ in s]; chi={j:poly() for j in S}
    for P in s+v[0]+v[1]+list(chi.values()):
        for c in C: show(at(P,c))
    sh={j:[add((1,s[y]),*[(pow(j,k+1,p),v[y][k]) for k in range(d)]) for y in (0,1)] for j in S}
    L={}; tab={}; wt={}
    def keyed(*k):
        if k not in tab: tab[k]=var()
        return tab[k]
    for j in S:
        if j in C or j in V: [showp(P) for P in sh[j]]
        if j in C: showp(chi[j])
        if j in V: L[j]=[[P[0]]+[Z()]*f for P in sh[j]]; continue
        for copy in range(2 if j==twin else 1):
            seed=(j,copy if 'twice' in off else 0)   # step 2 (iv): the keys read no fresh byte, so all copies make the same bytes
            *L[j],X=[[z]+[keyed(seed,y,'c',k) for k in range(f)] for y,z in enumerate((sh[j][0][0],sh[j][1][0],chi[j][0]))]
            N=[S[(S.index(j)+k)%n] for k in range(1,f+1)]
            for y,P in enumerate(L[j]+[X] if copy or j!=twin else []):   # keys and items leave under the header in FIX alone, here the last one
                for l in S:
                    if l==j: continue
                    if l in N: st=at(P,l)
                    else: st=keyed(seed,y,'s',l); show(at(P,l)-st)
                    if l in C or j in C: show(st)
            w=wt.setdefault(seed,[rnd.randrange(1,p),rnd.randrange(1,p)])   # a function of the header
            showp(add((w[0],L[j][0]),(w[1],L[j][1]),*([] if 'chi' in off else [(1,X)])))
        showp(add((w[0],sh[j][0]),(w[1],sh[j][1]),*([] if 'chi' in off else [(1,chi[j])])))
    for _ in range(3):
        Q=tuple(sorted(rnd.sample(S,d+1))); showp(add(*[(lam(j,Q)*A%p,L[j][0]) for j in Q],*[(lam(j,Q),L[j][1]) for j in Q]))
        xi=poly(); [show(at(xi,c)) for c in C]; cc=rnd.randrange(1,p)
        if 'xi' in off: showp(add(*[(lam(j,Q)*cc%p,L[j][0]) for j in Q]))
        else: showp(add((1,xi),*[(lam(j,Q)*cc%p,L[j][0]) for j in Q]))
    t=(A*ev(s[0][0])+ev(s[1][0]))%p
    def expo(x):   # the rank of the equations on the coins for this key, or 'no' if no coins give the view
        E=Sys(); E.add(s[0][0]-x); E.add(s[1][0]-(t-A*x)%p); n0=len(E.r)
        for l in view:
            if not E.add(l): return 'no'
        return len(E.r)-n0
    key=ev(s[0][0]); e=expo(key); assert e!='no'
    E=Sys(); [E.add(l) for l in view]
    return all([expo((key+rnd.randrange(1,p))%p)==e for _ in range(3)]),E.val(s[0][0])==key
rnd=random.Random(3)
for o in ((),('twice',),('chi',),('reveal',),('xi',)):
    for c in ((4,1,1),(7,2,2),(10,3,3),(7,3,0)):
        r=[trial(*c,rnd,o) for _ in range(20)]
        print(c,o,"one distribution in",sum(x for x,_ in r),"of 20 | the view gives s1 in",sum(y for _,y in r),flush=True)
