"""Numbers of proofs/lower-bounds/masked-sharing.md: parts that are averaged over several cuts into two blocks.

Run:  python3 masked_sharing_cuts.py              prints the figures and checks each against the text
      python3 masked_sharing_cuts.py --controls   changes a premise of each figure; each check must then fail
"""
import itertools
import sys
from math import comb

import numpy as np

CONTROLS = "--controls" in sys.argv
failed, count = [], 0


def check(name, holds, shown):
    global count
    count += 1
    print(("ok   " if holds else "FAIL ") + name + ": " + shown, flush=True)
    if not holds:
        failed.append(name)


def at_least(name, x, printed):
    check(name, printed <= x < 1.06 * printed, f"{x:.3g}")


def about(name, x, printed, tol=.02):
    check(name, abs(x / printed - 1) < tol, f"{x:.3g}")


def basis(n):
    sub=[[m for m in range(1<<n) if bin(m).count('1')==f] for f in range(n+1)]
    pos=[{m:i for i,m in enumerate(s)} for s in sub]
    up=[]
    for f in range(n):
        U=np.zeros((len(sub[f+1]),len(sub[f])))
        for i,m in enumerate(sub[f]):
            for x in range(n):
                if not m>>x&1: U[pos[f+1][m|1<<x],i]=1
        up.append(U)
    out={}
    for j in range(n//2+1):
        if j==0: H=np.ones((1,1))
        else:
            u,s,vt=np.linalg.svd(up[j-1].T); H=vt[np.sum(s>1e-9):].T
        V=H
        for f in range(j,n-j+1):
            out[(f,j)]=V/np.linalg.norm(V[:,0])
            if f<n-j: V=up[f]@V
    return sub,out
def run(ns,T,cuts,iters=400,tol=5e-4):
    K=len(ns); Bs=[basis(n) for n in ns]
    types=[f for f in itertools.product(*[range(n+1) for n in ns]) if sum(f)==T-1]; ti={f:i for i,f in enumerate(types)}
    cnt=np.array([np.prod([comb(n,x) for n,x in zip(ns,f)]) for f in types],float)
    sets=[t for t in itertools.product(*[range(n+1) for n in ns]) if sum(t)==T]
    # rows[t] maps each irreducible part to the Gram matrix of the products, in the mean over the signers
    rows=[]
    for t in sets:
        d={}
        for q in range(K):
            if t[q]==0: continue
            loc={}
            for c in cuts:
                blk=[b for b in c if q in b][0]; r=[x for x in blk if x!=q][0]
                Sq=(1<<t[q])-1; Sr=(1<<t[r])-1; o=[x for x in range(K) if x not in blk]
                for fq in range(ns[q]+1):
                    for fr in range(ns[r]+1):
                        if t[q]+t[r]<=fq+fr: continue
                        a=np.array(Bs[q][0][fq]); b=np.array(Bs[r][0][fr])
                        A=np.where((a&1)[:,None]==0,1.0,0.0)/np.maximum(1,np.bitwise_count(Sq&~a)[:,None]+np.bitwise_count(Sr&~b)[None,:])
                        if not A.any(): continue
                        for jq in range(min(fq,ns[q]-fq)+1):
                            L=Bs[q][1][(fq,jq)].T@A
                            for jr in range(min(fr,ns[r]-fr)+1):
                                X=(L@Bs[r][1][(fr,jr)]).ravel()
                                if np.abs(X).max()<1e-12: continue
                                j=[0]*K; j[q]=jq; j[r]=jr; j=tuple(j)
                                if q>r and jq and jr: X=(L@Bs[r][1][(fr,jr)]).T.ravel()
                                for fo in range(ns[o[0]]+1):
                                    f=[0]*K; f[q]=fq; f[r]=fr; f[o[0]]=fo; f[o[1]]=T-1-fq-fr-fo
                                    if not 0<=f[o[1]]<=ns[o[1]]: continue
                                    s=np.sqrt(comb(ns[o[0]],fo)*comb(ns[o[1]],f[o[1]]))/len(cuts)
                                    M=loc.setdefault(j,np.zeros((len(types),len(X))))
                                    M[ti[tuple(f)]]+=s*X
            for j,M in loc.items():
                G=M@M.T*t[q]/T
                d[j]=d.get(j,0)+G
        rows.append(d)
    irr=sorted({j for d in rows for j in d}); dim={j:np.prod([comb(n,x)-(comb(n,x-1) if x else 0) for n,x in zip(ns,j)]) for j in irr}
    mu=np.ones(len(sets))/len(sets); lam=cnt/cnt.sum(); low,high=0,np.inf
    for it in range(iters):
        D=np.sqrt(lam/cnt); tot=0; gam={}; each=np.zeros(len(sets)); diag=np.zeros(len(types))
        for j in irr:
            M=sum(m*d[j] for m,d in zip(mu,rows) if j in d)/dim[j]
            w,v=np.linalg.eigh(D[:,None]*M*D[None,:]); k=w>1e-13*max(w.max(),1e-300); v=v[:,k]; r=np.sqrt(w[k])
            tot+=dim[j]*r.sum(); inv=(D[:,None]*v/r)@(v.T*D[None,:])
            gam[j]=(v*r)@v.T/np.outer(D,D)
            diag+=dim[j]*np.sum(v*v*r,axis=1)/D**2/cnt
            for a,d in enumerate(rows):
                if j in d: each[a]+=np.sum(inv*d[j])
        low=max(low,tot**2)
        if each.max()*diag.max()<high: keep=(dict(gam),diag.max(),each.copy())
        high=min(high,each.max()*diag.max())
        if high<low*(1+tol): break
        mu=np.maximum(mu*(each/each.max())**1,1e-9); mu/=mu.sum(); lam=np.maximum(lam*diag/diag.max(),1e-12); lam/=lam.sum()
    gam,dm,each=keep; F1=[];lam1=[]
    for a,t in enumerate(sets):
        Js=[]
        for q in range(K):
            for x in range(t[q]):
                m=[(1<<t[y])-1 for y in range(K)]; m[q]&=~(1<<x); f=list(t); f[q]-=1; Js.append((tuple(f),m))
        G=np.zeros((T,T))
        for j in irr:
            vec=[]
            for f,m in Js:
                ok=all(j[y]<=min(f[y],ns[y]-f[y]) for y in range(K))
                vec.append([Bs[y][1][(f[y],j[y])][Bs[y][0][f[y]].index(m[y])] for y in range(K)] if ok else None)
            for u in range(T):
                if vec[u] is None: continue
                for w_ in range(u,T):
                    if vec[w_] is None: continue
                    x=gam[j][ti[Js[u][0]],ti[Js[w_][0]]]*np.prod([vec[u][y]@vec[w_][y] for y in range(K)])
                    G[u,w_]+=x
                    if w_!=u: G[w_,u]+=x
        ev=np.linalg.eigvalsh(G/dm); F1.append(np.sum(1/ev)/T); lam1.append(ev[0])
    F1=np.array(F1); a=F1.argmax()
    return low,high,F1[a],lam1[a]


def vectors(ns, T, cuts):
    """The most vectors that a party holds: for each cut, one part for each set of signers of its block that holds it."""
    def held(n, other):
        return sum(comb(n - 1, k - 1) for k in range(max(1, T - other), min(n, T) + 1))
    return max(sum(held(ns[q] + ns[[x for x in [b for b in c if q in b][0] if x != q][0]], sum(ns) - ns[q] - ns[[x for x in [b for b in c if q in b][0] if x != q][0]]) for c in cuts) for q in range(4))


CUTS = [[(0, 1), (2, 3)], [(0, 2), (1, 3)], [(0, 3), (1, 2)]]
UP = 1 if CONTROLS else 0
low, high, f1, lam = run((2, 3, 2, 3), 7 + UP, CUTS[:1])
about("control, 7 of 10 on two blocks: 2.48", high, 2.48, .003)
for r, a, v in ((1, 4.40, 3797), (2, 4.20, 7594), (3, 4.04, 11391)):
    if CONTROLS:
        low, high, f1, lam = run((2, 3, 2, 3), 7, CUTS[:r])
    else:
        low, high, f1, lam = run((6, 6, 6, 7), 17, CUTS[:r])
    check(f"17 of 25, {r} cuts: mean factor {a}", abs(low / a - 1) < .003 and abs(high / a - 1) < .003, f"{low:.2f} to {high:.2f}")
    check(f"17 of 25, {r} cuts: at most {v} vectors", vectors((6, 6, 6, 7), 17 + UP, CUTS[:r]) == v, str(vectors((6, 6, 6, 7), 17 + UP, CUTS[:r])))
    if r == 1:
        check("one cut: first level 3.11 or more at a set with least eigenvalue 0.28 or more", f1 >= 3.11 and lam >= .28, f"{f1:.2f}, {lam:.2f}")

print(f"{count - len(failed)} of {count} checks hold")
sys.exit(0 if (len(failed) == count if CONTROLS else not failed) else 1)
