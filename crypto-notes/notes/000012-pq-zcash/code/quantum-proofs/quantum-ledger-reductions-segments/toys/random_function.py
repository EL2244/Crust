# Lemma Y for h: X -> {0,1}^L, truncated to its low s bits. First, norms on one cell as ratios to their bounds (at most 1 if the bounds hold).
import numpy as np, itertools, sys
rng=np.random.default_rng(1)
def cell(L):
    N=2**L;plus=np.zeros(N+1);plus[:N]=N**-.5;bot=np.zeros(N+1);bot[N]=1;nu=bot-plus;C=np.eye(N+1)-np.outer(nu,nu)
    O=[np.diag([(-1.)**bin(e&y).count('1') for y in range(N)]+[0.]) for e in range(N)]
    return N,C,[C@o@C for o in O]
nr=lambda A:np.linalg.norm(A,2)
w=[0,0,0,0,0]
for L in(3,4,5,6):
    N,C,Op=cell(L)
    for _ in range(60):
        m=rng.integers(1,N//2+1);S=np.zeros(N+1);S[rng.choice(N,m,replace=False)]=1;S=np.diag(S);p=m/N;I=np.eye(N+1)
        w[0]=max(w[0],max(nr(S@o@(I-S))**2 for o in Op)/(3*p));w[1]=max(w[1],nr(C@S@C-S)**2/(2*p));w[4]=max(w[4],max(nr(o) for o in Op))
    for s in range(2,L+1):
        for k in(2,3):
            B=[np.diag([1.*((y%2**s)==d) for y in range(N)]+[0.]) for d in range(k)];Z=np.eye(N+1)-sum(B);p=2.**-s
            for o in Op:
                R=o-Z@o@Z-sum(b@o@b for b in B);w[2]=max(w[2],nr(R)/((3*k*p)**.5+4*k*p))
            w[3]=max(w[3],nr((sum(B)-B[0])@C@B[0])/(k**.5*p))
print('ratios corner, CBC-B, R, wrong class, |O\'|:',np.round(w,3))
# Second, an illustration that the gap scales as p and not as its root. Lemma Y's bound is near or above 1 at these sizes, so this does not test it.
# Each line: inputs, s, and (gap, gap/p) for each t2. Best of four strategies with t2 = 0, 1, 2 random query steps, the last measurement optimal (a trace norm); first stage: query a superposition, measure the digest
def adv(nx,s,t2,trials):
    Y=2**s;best=0;H=list(itertools.product(range(Y),repeat=nx))
    for _ in range(trials):
        a=rng.normal(size=nx)+1j*rng.normal(size=nx) if _ else np.ones(nx);a=a/np.linalg.norm(a)
        dim=nx*nx*Y          # B, address, answer
        U=[np.linalg.qr(rng.normal(size=(dim,dim))+1j*rng.normal(size=(dim,dim)))[0] for d in range(t2)]
        D=np.zeros((dim,dim),complex)   # digest 0, by symmetry times Y
        for h in H:
            v=[np.kron(a[x]*np.eye(nx)[x],np.eye(nx*Y)[0]) for x in range(nx) if h[x]==0]
            if len(v)<2: continue
            V=np.array(v).T
            for u in U:
                V=u@V;V=V.reshape(nx,nx,Y,-1);V=np.stack([V[:,x][:,[y^h[x] for y in range(Y)]] for x in range(nx)],1).reshape(dim,-1)
            t=V.sum(1);D+=np.outer(t,t.conj())-V@V.conj().T
        best=max(best,np.abs(np.linalg.eigvalsh(D*Y/len(H))).sum()/2)
    p=2.**-s
    return round(float(best),4),round(float(best/p),3)
for nx,s in((2,1),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(4,2),(4,3)):
    print(nx,s,[adv(nx,s,t2,4) for t2 in(0,1,2) if nx*nx*2**s<=150]);sys.stdout.flush()
