# Explicit examples with exact counts: thresholds, denominators, unscaled seeds, several provers, offsets under short multipliers.
import itertools
from math import comb
from second_polynomial import GF, interp, sum_el
def rank(K,A):
    A=[r[:] for r in A]; r=0
    for c in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][c]!=K.zero),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]; iv=K.I[A[r][c]]; A[r]=[K.Mu[x][iv] for x in A[r]]
        for i in range(r+1,len(A)):
            f=K.N[A[i][c]]
            if f!=K.zero: A[i]=[K.A[x][K.Mu[f][y]] for x,y in zip(A[i],A[r])]
        r+=1
    return r
def pw(K,x,j):
    o=K.one
    for _ in range(j): o=K.Mu[o][x]
    return o
def syn(K,S,W,d):  # coefficients of degree >= d of the interpolant
    p=interp(K,S,W); p=p+[K.zero]*(len(S)-len(p)); return tuple(p[d:])
def common(K,S,Ws,k,r): return rank(K,[sum((list(syn(K,S,{x:K.Mu[pw(K,x,j)][W[x]] for x in S},k+r)) for W in Ws),[]) for j in range(r+1)])<=r
def prob(K,S,U,N,e,cs):  # Pr[Dom consistent], monomials, block vectors cs, by convolution
    d={tuple([K.zero]*(len(S)-N)):1}
    for j in range(e):
        col=[syn(K,S,{x:K.Mu[pw(K,x,j)][W[x]] for x in S},N) for W in U]; h={}
        for c in cs:
            v=[K.zero]*(len(S)-N)
            for ci,co in zip(c,col): v=[K.A[a][K.Mu[ci][b]] for a,b in zip(v,co)]
            h[tuple(v)]=h.get(tuple(v),0)+1
        nd={}
        for a,x in d.items():
            for b,y in h.items():
                t=tuple(K.A[u][v] for u,v in zip(a,b)); nd[t]=nd.get(t,0)+x*y
        d=nd
    return d.get(tuple([K.zero]*(len(S)-N)),0)/len(cs)**e
frac=lambda K,S,P,D:{x:K.Mu[K.ev(P,x)][K.I[K.ev(D,x)]] for x in S}
add=lambda K,S,Ws,a:{x:sum_el(K,[K.Mu[c][W[x]] for c,W in zip(a,Ws)]) for x in S}
for q,k,r in [(11,1,2),(13,2,2),(11,1,3)]:
    K=GF(q,[0,1]); S=list(range(1,k+3*r)); Z=[1]
    for x in S: Z=K.pmul(Z,[K.N[x],1])
    U=[frac(K,S,Z[:r],[0]*r+[1]),frac(K,S,Z[2*r:],[1])]
    a=all(common(K,S,[add(K,S,U,c)],k,r) for c in [(1,0)]+[(t,1) for t in range(q)])
    p=prob(K,S,U,k+r,r+1,[(y,y*t%q) for y in range(q) for t in range(q)])
    print(f"k+3r-1 points, q={q} k={k} r={r}: each combination has D {a}, common D {common(K,S,U,k,r)}, Pr={p:.6f} q^-r={q**-r:.6f} eps1={(2/q)**(r+1)*comb(k+3*r-1,r-2)/comb(k+2*r-2,r-2):.6f}")
for q,k,r,d in [(7,1,2,1),(7,1,2,2),(11,1,2,3)]:
    K=GF(q,[0,1]); S=list(range(1,k+r+d+1)); U=[frac(K,S,[1],[0]*d+[1]),{x:0 for x in S}]
    print(f"pole of order d, q={q} r={r} d={d}: Pr(I)={prob(K,S,U,k+r,r+1,list(itertools.product(range(q),repeat=2))):.6f} Pr(pow)={prob(K,S,U,k+r,r+1,[(y,y*t%q) for y in range(q) for t in range(q)]):.6f} q^-d={q**-d:.6f}")
q,k,r=7,1,2; K=GF(q,[0,1]); S=list(range(1,k+2*r+1)); U=[frac(K,S,[0]*(k+r-1)+[1],[1]),frac(K,S,[1],[0]*r+[1])]
print(f"k+2r points: common D {common(K,S,U,k,r)}, Pr={prob(K,S,U,k+r,r+1,list(itertools.product(range(q),repeat=2))):.6f} q^-r={q**-r:.6f}")
for q,h,la in [(11,1,10),(19,2,4)]:
    K=GF(q,[0,1]); r=2*h-1; k=1; Ds=[[1]+[0]*(h-1)+[pow(la,i,q)] for i in (1,2)]
    S=[x for x in range(q) if all(K.ev(D,x) for D in Ds)][:k+2*r+1]; U=[frac(K,S,[1],D) for D in Ds]
    print(f"unscaled powers, q={q} rho={r+1}: sum has denominator {common(K,S,[add(K,S,U,(1,1))],k,r)}, Pr={prob(K,S,U,k+r,r+1,[(a,a*a%q) for a in range(q)]):.6f} q^-(rho/2)={q**-h:.6f} (2/q)^rho={(2/q)**(r+1):.6f}")
K=GF(2,[1,1,0,0,1]); th=K.ix[(0,1,0,0)]
for r in (2,3):
    k=1; po=[pw(K,th,2**i) for i in range(r+1)]; S=[x for x in range(16) if x not in po][:k+2*r+1]; U=[frac(K,S,[K.one],[t,K.one]) for t in po]
    print(f"unscaled powers, conjugate poles, F16 rho={r+1} w={2**r}: sum has denominator {common(K,S,[add(K,S,U,[K.one]*(r+1))],k,r)}, Pr={prob(K,S,U,k+r,r+1,[[pw(K,a,2**i) for i in range(r+1)] for a in range(16)]):.6f} 1/q={1/16:.6f}")
q,k,r=11,1,2; K=GF(q,[0,1]); S=list(range(1,7)); U=[frac(K,S,[1],[t,1]) for t in range(3)]; c=0
for z in itertools.product(range(q),repeat=3):
    W={x:sum(K.ev(list(z),(x+t)%q)*U[t][x] for t in range(3))%q for x in S}; c+=not any(syn(K,S,W,k+r))
print(f"shifted multipliers, q={q} rho=3: sum has denominator {common(K,S,[add(K,S,U,(1,1,1))],k,r)}, Pr={c/q**3:.6f} 1/q={1/q:.6f}")
q,k,r,m=11,1,1,5; K=GF(q,[0,1]); S=[0,1,2,3]; ths=[4,5,6,7,8]; c=0
for z in itertools.product(range(q),repeat=2):
    J=[t for t in ths if not any(syn(K,S,{x:(K.ev(list(z),x)-t*t)*K.I[(x-t)%q]%q for x in S},k+r))]
    c+= len(J)>0 and not common(K,S,[frac(K,S,[1],[(-t)%q,1]) for t in J],k,r)
print(f"several provers, one D, q={q} m={m} rho=2: bad z {c} = C(m,rho) = {comb(m,2)} (eps1 allows 1)")
c=0
for z in itertools.product(range(q),repeat=4):
    c+=any(not any(syn(K,S,{x:(z[0]+z[1]*x-a*(z[2]+z[3]*x))*x*x%q for x in S},k+r)) for a in range(m))
print(f"several provers, each alone: Pr={c/q**4:.6f} formula={m/q**2-(m-1)/q**4:.6f} eps1={q**-2:.6f}")
p=1048583; zs=set()
for T in itertools.combinations(range(10),4):
    Z=[1]
    for i in T:
        for x in (2**i,p-2**i): Z=[((Z[j-1] if j else 0)-x*(Z[j] if j<len(Z) else 0))%p for j in range(len(Z)+1)]
    assert Z[3]==0 and Z[7]==0 and Z[8]==1; zs.add(tuple(Z[4:7]))
print(f"offsets under short multipliers: q={p}, n=20, k=1, e=r=3, A=7: distinct z1 {len(zs)}; bound for zero offsets times q^3 = {comb(20,2)/6+comb(20,7)/p:.3f}")
