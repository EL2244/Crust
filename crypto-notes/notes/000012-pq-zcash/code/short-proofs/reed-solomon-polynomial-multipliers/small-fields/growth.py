# Growth: every subspace K of F_q[X]_{<rho} with dim > rho-l has span(K * F[X]_{<l}) containing D' F[X]_{<rho}, deg D' < l. All subspaces.
import itertools
def rref(A,q):
    A=[r[:] for r in A]; r=0
    for c in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][c]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]; iv=pow(A[r][c],-1,q); A[r]=[x*iv%q for x in A[r]]
        for i in range(len(A)):
            if i!=r and A[i][c]: f=A[i][c]; A[i]=[(x-f*y)%q for x,y in zip(A[i],A[r])]
        r+=1
    return A[:r]
def subs(n,d,q):
    for piv in itertools.combinations(range(n),d):
        free=[(i,c) for i in range(d) for c in range(piv[i]+1,n) if c not in piv]
        for v in itertools.product(range(q),repeat=len(free)):
            A=[[int(c==piv[i]) for c in range(n)] for i in range(d)]
            for (i,c),x in zip(free,v): A[i][c]=x
            yield A
for q,R in ((2,6),(3,5),(5,4)):
    ok=bad=edge=ebad=0
    for rho in range(1,R+1):
        for l in range(1,rho+1):
            L=rho+l-1; sh=lambda f,j:[0]*j+list(f)+[0]*(L-len(f)-j)
            for d in range(max(rho-l,1),rho+1):
                for A in subs(rho,d,q):
                    W=rref([sh(f,j) for f in A for j in range(l)],q)
                    hit=any(len(rref(W+[sh(D,j) for j in range(rho)],q))==len(W) for D in itertools.product(range(q),repeat=l) if any(D))
                    if d>rho-l: ok+=hit; bad+=not hit
                    else: edge+=1; ebad+=not hit
    print(f"q={q} rho<={R}: holds {ok}, fails {bad}; at dim = rho-l: {edge} cases, {ebad} fail",flush=True)
