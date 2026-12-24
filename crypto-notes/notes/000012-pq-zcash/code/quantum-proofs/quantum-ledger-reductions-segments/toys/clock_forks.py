# mass, forks and bad coins on the clock (two points, flags, one name cell, unmarked tail). usage: clock_forks.py seed0 seed1 TA [wide] [c]
import numpy as np, sys, scipy.sparse as sp, scipy.linalg as sla
from scipy.sparse.linalg import LinearOperator, cg, eigsh
def ru(n,rng):
    return np.linalg.qr(rng.normal(size=(n,n))+1j*rng.normal(size=(n,n)))[0]
TA=int(sys.argv[3]);k=2;m=TA//2;mp=2;e=m+mp   # TA=2: exact F by a dense solve; TA=4: certificate only
sh=(3,)*TA+(2,2,3,3,3)  # flags (0 unset,1 z0,2 z1), addr, work, c0, c1, D
AD,WK,C0,DD=TA,TA+1,TA+2,TA+4
N=int(np.prod(sh)); G=[g.ravel() for g in np.indices(sh)]; st=np.cumprod((1,)+sh[::-1])[::-1][1:]
def op(M,axes,mask=None):
    d=[sh[a] for a in axes]; sub=np.indices(d).reshape(len(d),-1); off=sum(sub[i]*st[a] for i,a in enumerate(axes))
    base=np.all([G[a]==0 for a in axes],axis=0)
    if mask is not None: base=base&mask
    b=np.nonzero(base)[0]; r,c=np.nonzero(np.abs(M)>0)
    return sp.csr_matrix((np.tile(M[r,c],len(b)),((b[:,None]+off[r]).ravel(),(b[:,None]+off[c]).ravel())),shape=(N,N),dtype=complex)
WIDE='wide' in sys.argv   # layers of two queries: flag 0 both unset (both points), 1 set at z0 + unset at addr, 2 set at z1 + idle
un=lambda i:(G[i]<=1) if WIDE else (G[i]==0)
cnt=[sum(un(i).astype(int) for i in range(t)) if t else np.zeros(N,int) for t in range(TA+1)]
adr=lambda t,z:(G[t-1]==z+1)|((G[t-1]==0)&(G[AD]==z))
ad2=lambda t,z:((G[t-1]==0)&(G[AD]!=z))|((G[t-1]==1)&(G[AD]==z))
ask=lambda t,z:(adr(t,z)|ad2(t,z)) if WIDE else adr(t,z)
nun=lambda t:(2-G[t-1]) if WIDE else 1*(G[t-1]==0)
n2=lambda v: float(np.vdot(v,v).real)
def run(seed,q,vs,p,kind,nf,tau0,dc,bad=None,k3=False,src='J'):
  rng=np.random.default_rng(seed)
  plus=np.array([np.sqrt(1-vs),np.sqrt(vs/2),np.sqrt(vs/2)]); bar=np.array([0,1,1])/np.sqrt(2)
  nu=np.array([1,-np.sqrt(p),-np.sqrt(1-p)]); C=np.kron(np.eye(2),np.eye(3)-np.outer(nu,nu)); Xg=np.array([[0,1],[1,0.]])
  U=[];On=[]
  for t in range(TA+1):
    S=0
    for c in range(t+1):
      if t==TA: M=ru(4,rng) if kind!='copy' else np.eye(4); ax=[AD,WK]
      else:
        a=ru(12,rng)[:,:4].copy()
        if kind=='copy': a=np.zeros((12,4),complex); a[4:8]=np.eye(4) if t==0 else 0; a[8:12]=0 if t==0 else np.eye(4)
        elif c>=q: a[:8 if WIDE else 4]=0
        elif kind=='phase' or rng.random()<.5: a[4:]*=.25
        if kind!='copy': a=np.linalg.qr(a)[0]
        f=np.linalg.qr(np.hstack([a,ru(12,rng)[:,:8]]))[0]; M=np.hstack([f[:,4:],a]); ax=[t,AD,WK]
      S=S+op(M,ax,cnt[t]==c)
    U.append(S)
  St=[None]
  for t in range(1,TA+1):
    O=0
    for z in range(2):
      for c in range(3):
        M=ru(2,rng) if kind=='rand' else [np.eye(2),-np.eye(2),-Xg][c]
        if kind=='copy' and t>1: M=np.eye(2)
        O=O+op(M,[WK],adr(t,z)&(G[C0+z]==c))
    if WIDE: O=(sum(op(ru(2,rng),[WK],ad2(t,z)&(G[C0+z]==c)) for z in range(2) for c in range(3))+op(np.eye(2),[WK],G[t-1]==2))@O
    o=np.zeros((2,3,2,3),complex)
    for d,u in enumerate([np.eye(2),ru(2,rng),ru(2,rng)] if kind!='copy' else [np.eye(2)]*3): o[:,d,:,d]=u
    o=C@o.reshape(6,6)@C; On.append(o); S=U[t]@op(o,[WK,DD])@O
    if bad=='flag' and t==2: S=op(ru(3,rng),[0])@S
    St.append(S.tocsr())
  Ts=[None]+[S.conj().T.tocsr() for S in St[1:]]
  v=np.zeros(sh,complex); v[(2,)*TA+(0,0)]=np.einsum('a,b,c->abc',plus,plus,np.array([1,0,0])); v=U[0]@v.ravel()
  for t in range(1,TA+1): v=St[t]@v
  phi=v; pred=(rng.random((2,3,3,3))<.7)[G[WK],G[C0],G[C0+1],G[DD]]
  def fr(t,f,v):
    for i in range(TA,t,-1): v=Ts[i]@v
    v=f(v)
    for i in range(t+1,TA+1): v=St[i]@v
    return v
  No=[[np.all([G[i]!=z+1 for i in range(t)],axis=0) if t else np.ones(N,bool) for t in range(TA+1)] for z in range(2)]
  Fi=[[None]+[No[z][t-1]&(G[t-1]==z+1) for t in range(1,TA+1)] for z in range(2)]
  Qu=[None]+[un(t-1)&(cnt[t]<=q) for t in range(1,TA+1)]; d=q; wd=2 if WIDE else 1; q=wd*d
  qc=sum(n2(phi*~No[z][TA]) for z in range(2)); rb=rh=nf; La=2*np.sqrt(d*q)+np.sqrt(qc+rb); ws=np.sqrt(qc+rb)/La; Lam=La/np.sqrt(q/d)   # 1/Lam = weight of a Qu mark
  tj=[j*k+k//2 for j in range(e+1)]; qh=np.mean([min(q,wd*t) for t in tj]); W=e+1
  mu=np.sqrt(2*qh*np.sqrt(vs))+np.sqrt(qc*vs)+(np.sqrt(vs)+3**-.5)*np.sqrt(rh)
  tau=dc/(4.05*mu**2*W**2); tb=tau0/vs; vt=lambda t:(t+k//2-1)//k
  Md=[np.kron(np.eye(2),np.diag(x)) for x in ([1,0,1.],[0,1,0.])]
  pb=max(np.linalg.eigvalsh(sum((M@O-O@M).conj().T@(M@O-O@M) for M in Md)).max() for O in On)
  Pz=[op(np.outer(plus,plus),[C0+z]) for z in range(2)]; Pbz=[op(np.outer(bar,bar),[C0+z]) for z in range(2)]
  k1=0
  for t in range(1,TA+1):
    ms=sum(n2((G[C0+z]>0)*(phi-fr(t,lambda v:Pz[z]@v,phi*No[z][t]))) for z in range(2))
    k1=max(k1,np.sqrt(ms)/(np.sqrt(2*sum(n2(phi*np.sqrt(nun(s))) for s in range(1,t+1))*np.sqrt(vs))+np.sqrt(sum(n2(phi*~No[z][t]) for z in range(2))*vs)))
  tot=idn=wt=k3r=0;parts=np.zeros(3)
  for z in range(2):
    Zr=G[C0+z]>0; Sh=(G[AD]==z) if nf==1 else np.ones(N,bool); P=lambda v:Pz[z]@v; Pb=lambda v:Pbz[z]@v
    Pi=Sh&Zr&pred if kind!='copy' else Sh&(G[C0+z]==G[WK]+1)
    def marks(j,v):   # flags read at the time of the mark, as the circuit does
      ts=[t for t in range(1,TA+1) if vt(t)==j]; lo=ts[0]-1; u={TA:v}
      for i in range(TA,lo,-1): u[i-1]=Ts[i]@u[i]
      r=np.zeros(N,complex)
      for i in range(lo,TA+1):
        if i>lo: r=St[i]@r
        w=np.zeros(N)
        if i+1 in ts: w=w+Qu[i+1]/Lam+(0 if bad=='nofi' else ws*Fi[z][i+1])
        if i in ts: w=w+Qu[i]/Lam
        if i==TA and j==m: w=w+ws*No[z][TA]
        if w.any(): r=r+w*Pb(u[i])
      return r
    if TA==2:
      Xd=np.zeros((W,N,W,N),complex); E=np.eye(N)/4.05
      for j in range(e): Xd[j,:,j]+=E; Xd[j+1,:,j+1]+=E; Xd[j,:,j+1]-=E; Xd[j+1,:,j]-=E
      Xd[e,:,e]+=np.diag(~Pi)/4.05
      for j in range(m+1): Xd[j,:,j]+=W*tau/tb*np.array([marks(j,c) for c in np.eye(N,dtype=complex)]).T
      lu=sla.lu_factor(Xd.reshape(W*N,-1)+tau*np.eye(W*N))
    for Z in range(2):
      M=(G[DD]==1) if Z else (G[DD]!=1)
      if bad=='unnamed': M=(G[WK]==Z)
      chi=Pi*M*phi; wt+=n2(chi)
      J=np.tile(chi,(e+1,1))/np.sqrt(W)
      if src=='end': J=J*0; J[e]=chi*np.sqrt(W)
      if TA==2: tot+=tau*np.vdot(J.ravel(),sla.lu_solve(lu,J.ravel())).real
      sj=np.zeros((W,N),complex)
      Mf=lambda t,v:fr(t,lambda u:M*u,v); Xt=[phi-fr(t,P,phi*No[z][t]) for t in range(TA+1)]; ch=[Zr*Mf(t,Xt[t]) for t in range(TA+1)]
      mk=0; rho=np.zeros((m+1,N),complex)
      for t in range(1,TA+1):
        y=fr(t-1,lambda u:M*ask(t,z)*u,phi*(Qu[t]&No[z][t]))
        xs=Zr*fr(t-1,lambda u:P(M*u),phi*Fi[z][t]); xm=Zr*fr(t-1,P,y); xp=-1*(Zr*fr(t,P,y)); r=Zr*(Mf(t,Xt[t])-Mf(t-1,Xt[t])); rho[vt(t)]+=r; sj[vt(t)]+=xs+xm+xp+r
        idn=max(idn,*[np.sqrt(n2(x)) for x in (ch[t]-ch[t-1]-xs-xm-xp-r,xs-Fi[z][t]*fr(t-1,Pb,xs),xp-Qu[t]*fr(t,Pb,xp),xm-Qu[t]*fr(t-1,Pb,xm))])
        mk+=n2(xs)/ws+Lam*(n2(xm)+n2(xp))
      xe=Zr*P(M*No[z][TA]*Sh*phi); mk+=n2(xe)/ws; ce=ch[TA]+xe; idn=max(idn,np.sqrt(n2(Pi*ce-chi)))
      s=(src=='J'); sj[m]+=xe; sj[e]-=(~Pi)*ce
      for j in range(e): fj=(ch[tj[j]] if j<m else ce)-s*(j+1)/W*chi; sj[j+1]+=fj; sj[j]-=fj
      idn=max(idn,np.sqrt(n2(sj*np.sqrt(W)-J)))
      fl=sum(n2((ch[tj[j]] if j<m else ce)-s*(j+1)/W*chi) for j in range(e))+n2((~Pi)*ce)
      parts+=np.array([tb*mk,4.05*tau*W*fl,W*n2(rho)])
    if k3:
      B=Pi&(G[C0+z]==1+(G[C0+1-z]==1))
      o=LinearOperator((N,N),lambda x:B*sum(marks(j,B*x) for j in range(m+1)),dtype=complex)
      k3r=max(k3r,eigsh(o,k=1,which='LA',tol=1e-5,ncv=30,return_eigenvectors=False)[0]/.5)
  bd=np.array([tau0*La**2,dc,W*k*TA*pb*(np.sqrt(2*q*np.sqrt(vs))+np.sqrt(qc*vs))**2+1e-30])
  print(seed,q,vs,p,kind,nf,src,bad,'| mass %.3f ident %.0e weight %.4f sumF %.5f cert %.5f bound %.5f parts/bound %s bad coins %.3f pb/p %.1f'%(k1,idn,wt,tot,parts.sum(),bd.sum(),np.round(parts/bd,3),k3r,pb/p),flush=True)
  return tot<=bd.sum() and (bad or (tot<=parts.sum()+1e-8 and (parts<=bd+1e-9).all() and idn<1e-9)) and k1<=1+1e-9 and k3r<=1+1e-4
ok=n=0
for s in range(int(sys.argv[1]),int(sys.argv[2])):
  ok+=bool(run(s,min(TA,[1,2,4][s%3]),[1/2,1/16,1/4][(s//3)%3],[1e-4,1e-6][s%2],['rand','phase'][s%2],1+(s//2)%2,[3e-4,1e-3][(s//4)%2],[.01,.003][(s//5)%2],k3=True,src=['J','J','end'][(s//2)%3])); n+=1
print('pass',ok,'of',n)
if 'c' in sys.argv:
  print('copy prover, plain:',run(1,1,1/2,1e-6,'copy',1,1e-3,.003))
  for bad,kind in [('nofi','copy'),('nofi','rand'),('unnamed','copy'),('flag','rand'),('flag','phase')]:
    print('control',bad,'holds' if run(1,1,1/2,1e-6,kind,1,1e-3,.003,bad,k3=(bad=='flag')) else 'FAILS (wanted)')
