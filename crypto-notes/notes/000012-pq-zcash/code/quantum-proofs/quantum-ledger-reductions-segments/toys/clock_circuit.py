# time on the clock: the circuit (stored form, counters, stop register, tail ancillas, coin, halved Test) against the abstract F
import numpy as np, scipy.sparse as sp, sys
def ru(n,rng): return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
TA=4;k=4;m=1;e=3;W=4   # head: one segment of 4 steps; tail: copy cell, then write the bit
sh=(2,2,2,2,2,3, 5, 3,2, 3); WK,CE,CZ,AN,BT,SR=4,5,6,7,8,9   # flags(1=set), work, cell | counter of set flags, copy, bit, stop
N=int(np.prod(sh)); G=[g.ravel() for g in np.indices(sh)]; st=np.cumprod((1,)+sh[::-1])[::-1][1:]; NH=96; AX=N//NH
def op(M,axes,mask=None):
    d=[sh[a] for a in axes]; sub=np.indices(d).reshape(len(d),-1); off=sum(sub[i]*st[a] for i,a in enumerate(axes))
    base=np.all([G[a]==0 for a in axes],axis=0)
    if mask is not None: base=base&mask
    b=np.nonzero(base)[0]; r,c=np.nonzero(np.abs(M)>0)
    return sp.csr_matrix((np.tile(M[r,c],len(b)),((b[:,None]+off[r]).ravel(),(b[:,None]+off[c]).ravel())),shape=(N,N),dtype=complex)
def add(ax,val):  # register ax += val (mod size)
    tgt=np.arange(N)+(((G[ax]+val)%sh[ax])-G[ax])*st[ax]; return sp.csr_matrix((np.ones(N),(tgt,np.arange(N))),shape=(N,N),dtype=complex)
D=lambda x: sp.diags(x.astype(complex)); H=lambda A:A.conj().T.tocsr()
def run(seed,q,tau,tb,a,bad=None):
    rng=np.random.default_rng(seed); bar=np.array([0,1,1])/np.sqrt(2); Pb=op(np.outer(bar,bar),[CE]); I=sp.identity(N,dtype=complex,format='csr')
    S0=[None];S=[None]
    for t in range(1,TA+1):
        O=sum(op(ru(2,rng),[WK],G[CE]==c) for c in range(3))
        U=sum(op(ru(4,rng),[t,WK],G[t-1]==f) if t<TA else op(ru(2,rng),[WK],G[t-1]==f) for f in range(2))
        S0.append((U@O).tocsr()); S.append((U@O@add(CZ,G[t-1])).tocsr())
    pred=rng.random((2,3))<.7; pred[:,0]=False; pred[0,1]=True; pred[1,2]=False
    T1=add(AN,G[CE]); T2=add(BT,pred[G[WK],G[AN]].astype(int))
    Lam=2*q+np.sqrt(2); ws=np.sqrt(2)/Lam; emb=np.arange(NH)*AX; h=lambda A:A[emb][:,emb].toarray()
    # abstract operator
    A=[np.eye(NH)]
    for t in range(TA,0,-1): A.insert(0,A[0]@h(S0[t]))
    g=[x[emb] for x in G]; cs=lambda t:sum(g[i] for i in range(t)) if t else 0*g[0]; fr=lambda t:A[t]@h(Pb)@A[t].conj().T
    Qu=lambda t:((g[t-1]==0)&(t-cs(t)<=q))[:,None]; Fi=lambda t:((g[t-1]==1)&(cs(t-1)==0))[:,None]; Pi=pred[g[WK],g[CE]]
    last=e if bad=='late' else m
    terms=[(0 if t<=2 else 1,1/Lam,Qu(t)*fr(s),('q',t,s)) for t in range(1,5) for s in (t-1,t)]
    terms+=[(0,ws,Fi(1)*fr(0)+Fi(2)*fr(1),('f',)),(1,ws,Fi(3)*fr(2)+Fi(4)*fr(3),('b',)),(last,ws,(cs(4)==0)[:,None]*h(Pb),('n',))]
    X=np.zeros((W,NH,W,NH),complex); E=np.eye(NH)/4.05
    for j in range(e): X[j,:,j]+=E; X[j+1,:,j+1]+=E; X[j,:,j+1]-=E; X[j+1,:,j]-=E
    X[e,:,e]+=np.diag(~Pi)/4.05
    for j,w,R,_ in terms: X[j,:,j]+=W*tau/tb*w*R
    F=tau*np.linalg.inv(X.reshape(W*NH,-1)+tau*np.eye(W*NH)).reshape(W,NH,W,NH).sum(axis=(0,2))/W
    # circuits
    seg=[(S[4]@S[3]@S[2]@S[1]).tocsr(),T1,T2]
    def mv(fr_,to):
        V=I
        for t in range(fr_+1,to+1): V=S[t]@V
        for t in range(fr_,to,-1): V=H(S[t])@V
        return V
    def sw(i,t):
        p=np.eye(3); p[[0,i]]=p[[i,0]]; c=(G[t-1]==1)&(G[CZ]==0); return op(p,[SR],c)+op(np.eye(3),[SR],~c)
    go=lambda M:M@D(G[SR]==0)+D(G[SR]!=0)
    refl={}
    for j,w,R,d in terms:
        if d[0]=='q': V=mv(j*k,d[2]); c=(G[d[1]-1]==0)&(d[1]-G[CZ]<=q)
        elif d[0]=='f': V=sw(2,2)@go(S[1])@sw(1,1); c=G[SR]!=0
        elif d[0]=='b': V=sw(2,3)@go(H(S[3]))@sw(1,4)@H(S[4]); c=G[SR]!=0
        else: V=I; c=G[CZ]==0
        refl.setdefault(j,[]).append((W*tau/tb*w,V.tocsr(),H(V),c))
    C=10; amp=np.zeros((W,C))
    for j in range(W):
        amp[j,0]=2/4.05 if j else 0; amp[j,1]=2/4.05 if j<e else 1/4.05
        for i,r in enumerate(refl.get(j,[])): amp[j,2+i]=r[0]
        amp[j,C-1]=1-amp[j].sum(); assert amp[j,C-1]>=0
    amp=np.sqrt(amp); sg=[H(x) for x in seg]
    def RY(v):
        r=v.copy()
        for j in range(e): r[j+1,0]=seg[j]@v[j,1]; r[j,1]=sg[j]@v[j+1,0]
        r[e,1]=np.where(G[BT]==0,-1,1)*v[e,1]
        for j,L in refl.items():
            for i,(w,V,Vh,c) in enumerate(L): u=V@v[j,2+i]; r[j,2+i]=Vh@(u-2*c*(Pb@u))
        return r
    RI=lambda v:2*amp[:,:,None]*np.einsum('jc,jcn->jn',amp,v)[:,None,:]-v
    mu=np.exp(-2*np.arcsinh(np.sqrt(tau))); n=int(np.ceil(a/-np.log(mu))); p=mu**np.arange(n); p/=p.sum(); j0=(n-1)//2; out=[]
    ix=np.nonzero(Pi)[0]; ew,ev=np.linalg.eigh(F[np.ix_(ix,ix)])
    for c in (0,len(ix)//2,len(ix)-1,-5):
        chi=np.zeros(NH,complex); chi[ix]=ev[:,c] if c>=0 else ru(len(ix),rng)[:,0]
        x=np.zeros(N,complex); x[emb]=chi; x=add(CZ,G[0]+G[1]+G[2]+G[3])@x
        if bad=='dirty': x=add(AN,1+0*G[0])@x
        if bad=='count': x=add(CZ,1+0*G[0])@x
        L=np.array([sg[0]@x,x,T1@x,T2@(T1@x)])/2; v0=amp[:,:,None]*L[:,None,:]
        acc=p[j0]*v0; v=v0
        for j in range(j0+1,n): v=RI(RY(v)); acc=acc+p[j]*v
        v=v0
        for j in range(j0-1,-1,-1): v=RY(RI(v)); acc=acc+p[j]*v
        out.append((np.vdot(chi,F@chi).real,np.vdot(acc,acc).real))
    ca=1/np.tanh(a/2)**2; ok=all(f-1e-9<=t<=ca*f+1e-9 for f,t in out)
    print(seed,q,tau,tb,a,bad,'uses of Y',max(j0,n-1-j0),'| F, Test:',[(round(f,4),round(t,4)) for f,t in out],'c_a %.4f'%ca,ok,flush=True); return ok
r=[run(s,[1,2,4][s%3],[3e-4,2e-4][s%2],[.25,.15][s%2],[5,3][s//3%2]) for s in range(5)]; print('pass',sum(r),'of',len(r))
for bad in ('late','dirty','count'): print('control',bad,'holds' if run(1,4,2e-4,.1,5,bad) else 'FAILS (wanted)')
