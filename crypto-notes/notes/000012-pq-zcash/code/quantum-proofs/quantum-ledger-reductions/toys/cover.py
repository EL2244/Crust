# read, cover and the low band of the entry on a mini IOP: repetition code, l=3, A=2, g=U+a f, two round-2 points, two preimages a column. usage: cover.py seed cases
# controls: nopinch (messages are not measured before the filter), noE (no read), rank1 (phases averaged inside one vector)
# Only noE breaks the inequality on these instances; read.py has failing controls of the other two kinds.
import numpy as np, math, sys, itertools
from numpy.linalg import eigvalsh, eigh, qr
rng=np.random.default_rng(int(sys.argv[1])); e=4; K=1<<e; kap=K-1
def mul(a,b):
  r=0
  while b:
    if b&1:r^=a
    b>>=1;a<<=1
    if a>>e:a^=19
  return r
MU=np.array([[mul(a,b) for b in range(K)] for a in range(K)])
def tr(a):
  t=0
  for _ in range(e): t^=a;a=MU[a,a]
  return t&1
PH=np.array([(-1.)**tr(a) for a in range(K)])
def haar(n,s=None):
  z=rng.normal(size=(n,n))+1j*rng.normal(size=(n,n))
  if s is None: return qr(z)[0]
  w,v=eigh((z+z.conj().T)/2/math.sqrt(n)); return (v*np.exp(1j*s*w))@v.conj().T
def fn(X,f): w,v=eigh((X+X.conj().T)/2); return (v*f(np.clip(w,0,1)))@v.conj().T
def test(tau):
  mu=math.exp(-2*math.asinh(math.sqrt(tau))); n=math.ceil(5/-math.log(mu))
  def f(s): g=np.exp(2j*np.arcsin(np.sqrt(s))); return abs((1-mu)/(1-mu*g))**2*abs((1-mu**n*g**n)/(1-mu**n))**2
  return f
R={1,2,3,5,7,9}; W=3*K*2; hd=lambda y:y&1
def perm(fun):
  P=np.zeros((W,W))
  for ad in range(3):
    for y in range(K):
      for b in range(2): a2,y2,b2=fun(ad,y,b); P[(a2*K+y2)*2+b2,(ad*K+y)*2+b]=1
  return P
def inst(kind,noise):
  # columns col[p][bit]=(f,U); two strategies (f,U)
  s=[(int(rng.choice(list(R))),int(rng.integers(K))) for _ in range(2)]
  if kind=='bind': col=[[s[0],None]]*3
  elif kind=='two': col=[[s[0],s[1]]]*3
  elif kind=='far': col=[[(int(rng.choice(list(R))),int(rng.integers(K))),None] for _ in range(3)]; s=[col[0][0],col[1][0]]
  else: col=[[s[0],s[1]],[s[0],None],[s[1],(int(rng.choice(list(R))),int(rng.integers(K)))]]
  cells=list(itertools.product(range(K),range(3),range(3))); q=int(rng.integers(2,4))
  # steps: query (controlled by address), then unitary
  Us=[perm(lambda ad,y,b:((ad+1+hd(y))%3,y,b))@haar(W,noise)]+[haar(W,noise) for _ in range(q-1)]
  n1=[[haar(2*K,noise) for _ in range(K)] for _ in range(q)]; n2=[[[haar(2*K,noise) for _ in range(3)] for _ in range(2)] for _ in range(q)]
  add=[perm(lambda ad,y,b,a=a:(ad,y^s[b][1]^MU[a,s[b][0]],b))[:2*K,:2*K] for a in range(K)]
  At={}
  for c in cells:
    L=[np.eye(W,dtype=complex)]
    for t in range(q-1,-1,-1):
      O=np.zeros((W,W),complex);O[:2*K,:2*K]=add[c[0]]@n1[t][c[0]];O[2*K:4*K,2*K:4*K]=n2[t][0][c[1]];O[4*K:,4*K:]=n2[t][1][c[2]]
      L.append(L[-1]@Us[t]@O)
    At[c]=L
  st=np.zeros(W,complex); st[0]=1
  if kind!='bind': st[0]=st[1]=2**-.5
  S=[]
  for c in cells:
    for i in range(W):
      y=(i//2)%K;b=i%2;p=c[1+hd(y)];cv=col[p][b]
      if cv and cv[0] in R and y==cv[1]^MU[c[0],cv[0]]: S.append((c,i,y,b,p))
  n=len(S);Lam=2*q+math.sqrt(2);w=[(1+math.sqrt(2))/Lam]+[2/Lam]*(q-1)+[1/Lam]
  phi=np.array([(At[c][q]@st)[i] for c,i,*_ in S])/math.sqrt(len(cells))
  G=sum(w[t]*(lambda M:M@M.conj().T)(np.array([At[c][t][i] for c,i,*_ in S])) for t in range(q+1))
  a=np.array([x[0][0] for x in S]);r1=np.array([x[0][1] for x in S]);r2=np.array([x[0][2] for x in S]);y=np.array([x[2] for x in S]);b=np.array([x[3] for x in S]);p=np.array([x[4] for x in S])
  eq=lambda v:v[:,None]==v[None,:]
  B1=G*eq(r1)*eq(r2)/K; d=hd(y); oth=np.where(d==0,r2,r1); B2=G*eq(a)*eq(d)*eq(oth)/3
  return dict(col=col,s=s,phi=phi,B1=B1,B2=B2,a=a,y=y,b=b,p=p,n=n,Lam=Lam,eq=eq)
def energy(I,val,t1,t2,mode=''):
  n=I['n'];Id=np.eye(n);F1=fn(I['B1'],test(t1));F2=fn(I['B2'],test(t2))
  if mode!='nopinch':F2=F2*I['eq'](I['y'])
  ph=lambda g,o:PH[MU[g,I['y']^MU[I['a'],o]]]
  if mode=='rank1':
    X=0*I['B1']
    for o in val: m=sum(ph(g,o) for g in range(1,K))/kap; X=X+np.outer(m,m)*I['B1']
    E=Id-fn(X,test(t1))
  else: E=Id-fn(sum((np.outer(ph(g,o),ph(g,o))*I['B1'] for g in range(1,K) for o in val),0*I['B1'])/kap,test(t1))
  if mode=='noE':E=0*E
  c1=2+3/K/t1;c2=1+1/3/t2
  return E+c1*F1+c2*F2,E,c1*F1+c2*F2,1+c1+c2
eta=.03+2/(kap-1)
def cover(I,val,H):
  worst=9;col=I['col']
  for tb in itertools.product(*[[None]+[j for j in range(2) if col[p][j]] for p in range(3)]):
    f=[col[p][tb[p]] if tb[p] is not None else (0,0) for p in range(3)];dg=np.zeros(I['n'])
    for i in range(I['n']):
      p=I['p'][i]
      if tb[p] is None: dg[i]=1
      elif col[p][I['b'][i]]!=f[p]: dg[i]=1
      else:
        fit=[c for c in f if c[0] in R and I['y'][i]==c[1]^MU[I['a'][i],c[0]]]
        if len(fit)>=2 and fit[0][0] not in val: dg[i]=1
    worst=min(worst,eigvalsh(H+np.diag(dg))[0])
  return worst-1+eta
res={m:[] for m in ['','nopinch','noE','rank1']};e0=0;low=[]
for it in range(int(sys.argv[2])):
  kind=['bind','two','far','mix'][it%4];I=inst(kind,rng.choice([0.02,.2,.6]));t1,t2=rng.choice([.1,.02,.003]),rng.choice([.2,.03])
  for val in [{I['s'][0][0]},{I['s'][0][0],I['s'][1][0],4},set()]:
    for m in res:
      H,E,Gm,nu=energy(I,val,t1,t2,m);res[m].append(cover(I,val,H))
      if m=='':
        if not val:e0=max(e0,abs(E).max())
        ev,U=eigh(H);wt=abs(U.conj().T@I['phi'])**2;low.append((kind,len(val),round(wt.sum(),3),round(wt[ev<=.6].sum(),4),round(np.real(I['phi'].conj()@Gm@I['phi']),3),round(ev[0],3)))
for m in res: print("mode %-8s cases %d least margin %.4f fails %d"%(m or 'full',len(res[m]),min(res[m]),sum(x<-1e-9 for x in res[m])))
print("largest entry of E with no valid word %.1e"%e0)
print("kind, valid words, weight, weight under .6, Gamma, least eigenvalue:",low[:24])
