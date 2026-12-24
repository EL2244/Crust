"""Fields, sharing, decoding and the two locks, for the demo. Not constant-time."""
import hashlib
import numpy as np
from _mldsa_plain import Q
rng=np.random.default_rng(2026)
def inv(a): return pow(int(a)%Q,Q-2,Q)
def lag(xs,at):   # weights w[a][j] with p(at[a]) = sum_j w[a][j] p(xs[j])
    W=np.zeros((len(at),len(xs)),np.int64)
    for j,xj in enumerate(xs):
        den=1
        for m,xm in enumerate(xs):
            if m!=j: den=den*(xj-xm)%Q
        di=inv(den)
        for a,x in enumerate(at):
            num=1
            for m,xm in enumerate(xs):
                if m!=j: num=num*(x-xm)%Q
            W[a,j]=num*di%Q
    return W
def mm(W,V):      # W (a,j) times V (j,...) mod Q
    V2=V.reshape(V.shape[0],-1)%Q; out=np.zeros((W.shape[0],V2.shape[1]),np.int64)
    for j in range(W.shape[1]): out=(out+W[:,j:j+1]*V2[j:j+1])%Q
    return out.reshape((W.shape[0],)+V.shape[1:])
def vander(xs,d): return np.array([[pow(x%Q,e,Q) for e in range(d+1)] for x in xs],np.int64)
def solve(M,b):   # one solution of M x = b mod Q, or None
    M=[list(map(int,r))+[int(y)] for r,y in zip(M,b)]; n=len(M[0])-1; piv=[]; r=0
    for c in range(n):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=inv(M[r][c]); M[r]=[x*iv%Q for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]:
                t=M[i][c]; M[i]=[(x-t*y)%Q for x,y in zip(M[i],M[r])]
        piv.append(c); r+=1
        if r==len(M): break
    if any(row[-1] for row in M[r:]): return None
    x=[0]*n
    for i,c in enumerate(piv): x[c]=M[i][-1]
    return x
def rank(M): 
    M=[list(map(int,r)) for r in M]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]; iv=inv(M[r][c]); M[r]=[x*iv%Q for x in M[r]]
        for i in range(r+1,len(M)):
            if M[i][c]:
                t=M[i][c]; M[i]=[(x-t*y)%Q for x,y in zip(M[i],M[r])]
        r+=1
        if r==len(M): break
    return r
def bw(xs,ys,d):  # Berlekamp-Welch: the points that lie on the decoded polynomial, or None
    e=(len(xs)-d-1)//2
    if e<0: return None
    M=[[pow(x,j,Q) for j in range(d+e+1)]+[(-y*pow(x,j,Q))%Q for j in range(e)] for x,y in zip(xs,ys)]
    s=solve(M,[y*pow(x,e,Q)%Q for x,y in zip(xs,ys)])
    if s is None: return None
    E=s[d+e+1:]+[1]; good=[i for i,x in enumerate(xs) if sum(c*pow(x,j,Q) for j,c in enumerate(E))%Q]
    if len(good)<d+1: return None
    fit=mm(lag([xs[i] for i in good[:d+1]],xs),np.array([[ys[i]] for i in good[:d+1]]))[:,0]
    good=[i for i in range(len(xs)) if fit[i]==ys[i]]
    return good if len(good)>=len(xs)-e else None
def fmul(a,B):    # a in F = F_q[U]/(U^9 - 10) times each element of B (...,9)
    out=np.zeros(B.shape[:-1]+(17,),np.int64)
    for i in range(9): out[...,i:i+9]=(out[...,i:i+9]+int(a[i])*B)%Q
    out[...,:8]=(out[...,:8]+10*out[...,9:])%Q
    return out[...,:9]
def X(label,*parts,n=32):
    h=hashlib.shake_256(label.encode()+b"|")
    for p in parts: h.update(len(p).to_bytes(4,"little")+p)
    return h.digest(n)
def el(a): return np.asarray(a,np.int64).astype("<u4").tobytes()
def field(label,dig,K):
    b=X(label,dig,n=27*K+300); v=[x for i in range(0,len(b)-2,3) if (x:=int.from_bytes(b[i:i+3],"little")&0x7FFFFF)<Q]
    return np.array(v[:9*K],np.int64).reshape(K,9)
class Lock:       # K + 1 polynomials of degree T - 1 in X and f in Y, dealt by the parties of the base; a move may set T apart from f
    def __init__(s,N,f,K,cheaters=(),off=None,T=None,base=None):
        s.N,s.f,s.T,s.K=N,f,T or N-f,K; P=list(range(1,N+1)); base=base or P[:s.T]; VY=vander(P,f)
        pads=rng.integers(0,Q,(K+1,s.T,f+1,9)); pts=np.array([[mm(VY,pads[k,b]) for b in range(s.T)] for k in range(K+1)])  # [k,b,l]
        if off is not None: pts[0,base.index(off[0]),off[1]-1]+=1                       # the dealer off[0] moves the point of off[1] off its polynomial
        W=lag(base,[0]+P); s.col=np.array([mm(W,pts[k]) for k in range(K+1)])           # [k, x=0..N, l] = Phi_k(x, l), held by l
        s.row=np.zeros((K+1,N,f+1,9),np.int64); s.row[:,np.array(base)-1]=pads
        for j in sorted(set(P)-set(base)):      # a party outside the base decodes its rows from the columns, beside false points
            got=s.col[:,j].copy()
            for l in cheaters: got[:,l-1]=rng.integers(0,Q,got[:,l-1].shape)
            mix=rng.integers(0,Q,(K+1,9)); y=[int(((got[:,l]*mix)%Q).sum()%Q) for l in range(N)]
            good=bw(P,y,f)[:f+1]; xs=[P[g] for g in good]
            C=np.array([solve(vander(xs,f),np.eye(f+1,dtype=np.int64)[i]) for i in range(f+1)]).T
            for k in range(K+1): s.row[k,j-1]=mm(C,got[k][good])
    def mixed(s,dig,A):
        al=field("mult",dig,s.K) if s.K else []
        out=A[0].copy()
        for k in range(s.K): out=(out+fmul(al[k],A[k+1]))%Q
        return out
    def vote(s,i,dig):
        col=s.mixed(dig,s.col[:,:,i-1]); salt=X("salt",dig,bytes([i]),el(col[0]),n=16)
        return dict(i=i,row=s.mixed(dig,s.row[:,i-1]),salt=salt,chk=chk(dig,i,col[0]),key=col[0],
                    tags=[X("tag",dig,salt,bytes([i,j]),el(col[j]),n=10) for j in range(1,s.N+1)])
def chk(dig,i,key): return X("chk",dig,bytes([i]),el(key))
def ev(row,i): return mm(vander([i],row.shape[0]-1),row)[0]
def open_lock(votes,dig,N,f):   # the search of the quorum lock; returns (phi, parties whose check passes, tests)
    T=N-f; V={v["i"]:v for v in votes}; tests=[0]
    def test(W):
        tests[0]+=1; J=sorted(W)[:T]; phi=mm(lag(J,[0]),np.array([V[j]["row"] for j in J]))[0]
        ok=[i for i in V if V[i]["chk"]==chk(dig,i,ev(phi,i))]
        return (phi,ok,tests[0]) if len(ok)>=T else None
    if len(V)<T: return None
    r=test(V)
    if r: return r
    rej={(i,j) for i in V for j in V if V[i]["tags"][j-1]!=X("tag",dig,V[i]["salt"],bytes([i,j]),el(ev(V[j]["row"],i)),n=10)}
    con=lambda a,W:{b for b in W if (a,b) in rej or (b,a) in rej}
    def trim(W):
        W=set(W)
        while len(W)>=T:
            u=next((a for a in sorted(W) if (a,a) in rej or len(con(a,W))>len(W)-T),None)
            if u is None: break
            W.remove(u)
        return W
    def fin(W):
        W2={a for a in W if not any((a,b) in rej for b in W)}
        return test(W2) if len(W2)>=T else None
    W=trim(V); rho=f//2+1
    while len(W)>=T and (u:=next((a for a in sorted(W) if sum((b,a) in rej for b in W)>=rho),None)) is not None:
        r=fin(trim(W-con(u,W)))
        if r: return r
        W=trim(W-{u})
    return fin(W) if len(W)>=T else None
