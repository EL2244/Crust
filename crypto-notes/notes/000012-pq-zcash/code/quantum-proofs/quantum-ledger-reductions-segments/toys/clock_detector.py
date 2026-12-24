# Lemma S1.4, the read on the clock, for one point and a small field (dense matrices, Woodbury's identity over the field register)
import numpy as np, sys
def ru(n,rng,s=None):
    a=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
    if s is None: return np.linalg.qr(a)[0]
    w,v=np.linalg.eigh((a+a.conj().T)*s/np.sqrt(n)); return (v*np.exp(1j*w))@v.conj().T
def gf(n):
    poly={3:0b1011,4:0b10011}[n]
    def mul(a,b):
        r=0
        while b:
            if b&1:r^=a
            a<<=1
            if a>>n:a^=poly
            b>>=1
        return r
    q=1<<n; M=np.array([[mul(a,b) for b in range(q)] for a in range(q)])
    def tr(a):
        t=0
        for _ in range(n): t^=a; a=mul(a,a)
        return t
    return q,M,np.array([tr(a) for a in range(q)])
def run(seed,n,xb,tau,tb,noise,bad=None,lp=.25,pp=.85,one=False):
    rng=np.random.default_rng(seed); q,M,tr=gf(n); f=q-1
    sh=(2,q,q,xb); N=int(np.prod(sh)); fl,y,a,x=[g.ravel() for g in np.indices(sh)]   # flag of step 2, y, a, rest of cell
    Om=int(rng.integers(1,q)); valid={Om,int(rng.integers(0,q))}; y0=rng.integers(0,q,size=xb)[x]
    if one: valid={Om}
    if bad=='reada': y0=rng.integers(0,q,size=q)[a]
    if bad=='invalid': valid={(Om%f)+1}
    if bad=='none': valid=set()
    true=M[a,Om]^y0; lie=np.where(rng.random((q,xb))[a,x]<lp,rng.integers(0,q,size=(q,xb))[a,x],0)
    def onA(u): return np.einsum('ab,cd->acbd',u,np.eye(q*xb)).reshape(N,N)
    def qry(g):
        O=np.zeros((N,N),complex); O[np.ravel_multi_index((fl,y^g,a,x),sh),np.arange(N)]=1; return O
    ph=np.diag(np.exp(1j*noise*rng.normal(size=(q,q,xb)))[y,a,x])
    U2=np.zeros((2*q,2*q),complex); U2[:q,:q]=ru(q,rng,noise); U2[q:,q:]=ru(q,rng,noise)
    S1=onA(ru(2*q,rng,noise))@ph; S2=onA(U2)@qry(true^lie)     # step 1 unset; step 2 flagged or not
    A=[S2@S1,S2,np.eye(N)]; fr=lambda t,X:A[t]@X@A[t].conj().T
    Pb=np.kron(np.eye(2*q),np.ones((q*xb,)*2)/(q*xb)); Pa=np.kron(np.kron(np.eye(2*q),np.ones((q,q))/q),np.eye(xb))
    Lam=4+np.sqrt(2); ws=np.sqrt(2)/Lam; e=3; W=4; un=(fl==0)[:,None]; se=(fl==1)[:,None]
    def Xop(R,end):
        R0,R1,R2=fr(0,R),fr(1,R),R
        mk=[(R0+R1)/Lam,un*(R1+R2)/Lam+ws*se*R1+ws*un*R2]
        X=np.zeros((W,N,W,N),complex); I=np.eye(N)
        for j in range(e): X[j,:,j]+=I/4.05; X[j+1,:,j+1]+=I/4.05; X[j,:,j+1]-=I/4.05; X[j+1,:,j]-=I/4.05
        X[e,:,e]+=end/4.05
        for j in range(2): X[j,:,j]+=W*tau/tb*mk[j]
        return np.linalg.inv(X.reshape(W*N,W*N)+tau*np.eye(W*N)).reshape(W,N,W,N)
    Pib=rng.random(N)<pp; Piu=Pib&(rng.random((2,q))[fl,y]<(.8 if pp<.9 else 2)); ix=np.nonzero(Piu)[0]
    F=tau*Xop(Pb,np.diag(1.*~Pib)).sum(axis=(0,2))[np.ix_(ix,ix)]/W
    A11=A12=A22=0
    for g in range(1,q):
        Q=np.zeros((N,N),complex)
        for o in valid:
            d=(-1.)**tr[M[g,M[a,o]]]; Q+=d[:,None]*Pa*d[None,:]
        Gi=Xop(Q,np.eye(N)); d=((-1.)**tr[M[g,y]])[ix]; c=lambda B:d[:,None]*B[np.ix_(ix,ix)]*d[None,:]/f
        A11=A11+c(Gi.sum(axis=(0,2)))/W; A12=A12+c(Gi[:,:,e].sum(axis=0))/2; A22=A22+c(Gi[e,:,e])
    Fp=tau*(A11+A12@np.linalg.solve(4.05*np.eye(len(ix))-A22,A12.conj().T))
    Tr=np.diag(1.*(y==true)[ix]); ev=np.linalg.eigvalsh(Fp-(np.eye(len(ix))-Tr)-F).max(); s=np.sqrt(4.05*tau)*W
    eta=4/f+3/f**2+2*s+s*s; E=np.linalg.eigvalsh(np.eye(len(ix))-Fp)
    print(seed,q,xb,tau,tb,noise,bad,'| excess %.4f allowed %.4f  (Tr-F) top %.3f  E range %.1e %.3f'%(ev,eta,np.linalg.eigvalsh(Tr-F).max(),E.min(),E.max()),flush=True)
    return ev<=eta
if len(sys.argv)<2:
  ok=0;L=[(s,3,2,[1e-6,1e-7][s%2],[.01,.1,.003][s%3],[.1,.5,1.5][(s//2)%3]) for s in range(8)]+[(s,4,1,1e-6,[.01,.003][s%2],[.15,.6][s//2%2]) for s in range(8,11)]
  for a in L: ok+=run(*a)
  print('pass',ok,'of',len(L))
  print('control none','holds' if run(1,3,2,1e-6,.01,.1,'none') else 'FAILS (wanted)')   # no valid word: E is 0, and the inequality for valid words must fail
else:   # sharp regime 1/|F| << tau_b: one valid word, little noise
  ok=[run(s,4,1,1e-7,[.15,.3][s%2],[.01,.05][s//2%2],None,[.1,.3][s%2],.97,True) for s in range(3)]; print('pass',sum(ok),'of',len(ok))
  for bad in ('reada','invalid'): print('control',bad,'holds' if run(0,4,1,1e-7,.15,.01,bad,.1,.97,True) else 'FAILS (wanted)')
