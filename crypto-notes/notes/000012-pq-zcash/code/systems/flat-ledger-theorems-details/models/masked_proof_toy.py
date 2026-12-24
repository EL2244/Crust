#!/usr/bin/env python3
# Toy of the wallet proof: B = GF(16), K = GF(256) (16 -> 4, 128 -> 8). Completeness, degree bound for any rows, rank of the view, controls.
# usage: masked_proof_toy.py N (shape N mod 6, seed N; controls for N < 6)
# Each letter of 'c5HNPm0MU' is a control that switches off one part of the masks; a negative number is the rank that the view then loses.
import random,itertools,sys
E=[0]*510;Lg=[0]*256;x=1
for i in range(255):
    E[i]=E[i+255]=x;Lg[x]=i;x^=x<<1
    if x&256:x^=0x11b
mul=lambda a,b:E[Lg[a]+Lg[b]] if a and b else 0
inv=lambda a:E[255-Lg[a]]
pw=lambda a,n:(E[Lg[a]*n%255] if a else int(n==0))
def X(it):
    s=0
    for y in it:s^=y
    return s
Bel=[0]+[E[17*i] for i in range(15)];g=E[17];e=[pw(g,u) for u in range(4)];tr=lambda y:y^pw(y,2)^pw(y,4)^pw(y,8)
ed=[next(y for y in Bel if all(tr(mul(y,e[v]))==(u==v) for v in range(4))) for u in range(4)]
co=lambda y:[tr(mul(y,d)) for d in ed]; eps=[1<<b for b in range(8)]
def pm(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        if u:
            l=Lg[u]
            for j,v in enumerate(b):
                if v:r[i+j]^=E[l+Lg[v]]
    return r
def pa(a,b):
    if len(a)<len(b):a,b=b,a
    return [u^(b[i] if i<len(b) else 0) for i,u in enumerate(a)]
def ev(p,x):
    s=0
    for c in reversed(p):s=mul(s,x)^c
    return s
def lag(D,a,z):
    r=1
    for b in D:
        if b!=a:r=mul(r,mul(z^b,inv(a^b)))
    return r
def interp(xs,ys):
    r=[0]
    for a,y in zip(xs,ys):
        p=[y]
        for b in xs:
            if b!=a:p=pm(p,[mul(b,inv(a^b)),inv(a^b)])
        r=pa(r,p)
    return r
class T:
  def __init__(s,sig,ms,j,t,ns,seed):
    R=s.R=random.Random(seed);s.sig=sig;mu=s.mu=len(sig)-1;s.ms=ms;s.l=len(ms);s.j=j;s.t=t;s.s=ns;s.tp=-(-t//mu);s.k0=max(8+t,s.tp+6,sum(m-1 for m in ms));s.k=mu*s.k0
    s.D=[list(range(i,i+m)) for i,m in enumerate(ms)];s.nu=s.D[-1][-1];s.cells=list(itertools.product(*s.D[:-1],s.D[-1][:-1]))
    s.Tp=[[1]]
    for i in range(s.k0+8):s.Tp.append(pm(s.Tp[-1],sig))
    s.beta=[next(list(b) for b in itertools.product((0,1),repeat=mu) if all(s.top(pm(list(b),[0]*q+[1]))==[int(p==q)] for q in range(mu))) for p in range(mu)]
    s.J=[];o=0
    for m in ms:s.J.append(range(o,o+m-1));o+=m-1
    s.Dl=o
    # placement
    dat=[('w',c,a) for c in range(1,j+1) for a in s.cells];wid=[('N',c,b) for c in range(1,j+1) for b in range(8)][1:]+[('a',ie,b) for ie in [0]+[(i,x) for i in range(s.l) for x in range(1,6)] for b in range(8)]
    al=[(u,p) for p in range(mu) for u in range(4)];s.rows=[('d',dict(zip(al,dat[i:i+4*mu]))) for i in range(0,len(dat),4*mu)]+[('s',dict(zip(al[4:],wid[i:i+4*mu-4]))) for i in range(0,len(wid),4*mu-4)]+[('m',{(0,mu-1):('N',1,0)})]
    h=s.tp;s.S=lambda v:[1,v[h],v[h+5],mul(v[h],v[h+1]),mul(mul(v[h+1],v[h+2]),mul(v[h+3],v[h+4]))]
    s.w={d:[0]*h+[R.getrandbits(1) for _ in range(s.k0-h)] for d in dat}
    s.A={d:[R.randrange(256) for _ in range(5)] for d in dat};s.y=X(mul(a,b) for d in dat for a,b in zip(s.A[d],s.S(s.w[d])))
    s.r=[R.choice([z for z in range(256) if z not in D]) for D in s.D];s.th=R.choice([z for z in range(256) if z not in Bel]);s.xi=R.choice([0,R.randrange(256)])
    s.c=[[R.choice(Bel) for _ in range(len(s.rows)+1)] for _ in range(ns)]
    while 1:
      s.x=R.sample(Bel,t)
      if len({ev(sig,z) for z in s.x})==t:break
    s.rep={X(pw(s.th,b) for b in range(8) if n>>b&1):[n>>b&1 for b in range(8)] for n in range(256)};s.mt=s.inT(s.rep[pw(s.th,8)]+[1])
    s.Noff={c:[R.randrange(256) for _ in range(s.k0)] for c in range(1,j+1)};s.xc={c:pw(s.xi,c-1 if c else j) for c in range(j+1)}
    s.Rm=[]
    for k,pl in s.rows:
      p=[0]
      for (u,q),d in pl.items():p=pa(p,pm([mul(ed[u],b) for b in s.beta[q]],s.inT(s.rep[s.gam(d)])))
      s.Rm.append(p)
  def inT(s,c):
    r=[0]
    for I,y in enumerate(c):
      if y:r=pa(r,[mul(y,z) for z in s.Tp[I]])
    return r
  def top(s,f):
    f=list(f);mu=s.mu;n=-(-len(f)//mu);f+=[0]*(n*mu-len(f));o=[0]*n
    for d in range(n*mu-1,-1,-1):
      c=f[d]
      if c:
        I,p=divmod(d,mu)
        if p==mu-1:o[I]=c
        for i,z in enumerate(s.Tp[I]):f[i+p]^=mul(c,z)
    while len(o)>1 and not o[-1]:o.pop()
    return o
  def gam(s,d):
    if d[0]=='w':
      r=s.xc[d[1]]
      for D,a,z in zip(s.D,d[2],s.r):r=mul(r,lag(D,a,z))
      return r
    if d[0]=='N':return mul(s.xc[d[1]],mul(eps[d[2]],lag(s.D[-1],s.nu,s.r[-1])))
    return mul(s.xc[0],mul(eps[d[2]],pw(s.r[d[1][0]],d[1][1]) if d[1] else 1))
  def Y(s,Z,v):
    o=0
    for i in range(s.l):
      L=1
      for q in range(s.l):
        if q!=i:L=mul(L,lag(s.D[q],s.D[q][0],Z[q]))
      if L:o^=mul(L,X(mul(pw(Z[i],5*d),v[I]) for d,I in enumerate(s.J[i])))
    return o
  def w0(s,a,Z):return [a[0][I]^X(mul(pw(Z[i],x),a[i,x][I]) for i in range(s.l) for x in range(1,6)) for I in range(s.k0)]
  def wc(s,w,N,c,Z):
    v=[mul(lag(s.D[-1],s.nu,Z[-1]),y) for y in N[c]];A=[0]*5
    for a in s.cells:
      L=1
      for D,b,z in zip(s.D,a,Z):L=mul(L,lag(D,b,z))
      if L:v=[y^(L if b else 0) for y,b in zip(v,w['w',c,a])];A=[y^mul(L,b) for y,b in zip(A,s.A['w',c,a])]
    return v,A
  def gate(s,w,N,Z):return X(mul(a,b) for c in range(1,s.j+1) for v,A in [s.wc(w,N,c,Z)] for a,b in zip(A,s.S(v)))
  def rnd(s,F,i,ex=0):
    xs=list(range(5*(s.ms[i]-1)+1+ex));return [X(F(s.r[:i]+[z]+list(u)) for u in itertools.product(*s.D[i+1:])) for z in xs]
  def prove(s,off='',junk=0,w=None):
    R=s.R;h=s.tp;k0=s.k0;mu=s.mu;rb=lambda n,tag:[0 if tag in off else R.getrandbits(1) for _ in range(n)]
    cache=w is None;w={d:rb(h,'H')+y[h:] for d,y in (w or s.w).items()};N={c:[0 if 'N' in off else R.randrange(256) for _ in range(h)]+y[h:] for c,y in s.Noff.items()}
    a={0:[R.randrange(256) if I<s.Dl or junk else 0 for I in range(k0)]}
    for i in range(s.l):
      for x in range(1,6):a[i,x]=[R.randrange(256) if (I in s.J[i] or junk) and not('5' in off and x==5 and I!=s.J[i][-1]) else 0 for I in range(k0)]
    def sm(i):return X(mul(pw(z,5*d),a[0][I]^X(mul(pw(z,x),a[i,x][I]) for x in range(1,6))) for z in s.D[i] for d,I in enumerate(s.J[i]))
    def fix(i,y):
      x=next(x for x in range(1,5) if X(pw(z,x) for z in s.D[i]));a[i,x][s.J[i][0]]^=mul(y,inv(X(pw(z,x) for z in s.D[i])))
    if 'c' in off:
      for i in range(s.l):fix(i,sm(i))
    else:fix(0,X(sm(i) for i in range(s.l)))
    if junk:return all(len([1 for q in interp(list(range(5*(m-1)+3)),s.rnd(lambda Z:s.gate(w,N,Z)^s.Y(Z,s.w0(a,Z)),i,2))[5*(m-1)+1:] if q])==0 for i,m in enumerate(s.ms))
    if not cache or not hasattr(s,'G'):G=[s.rnd(lambda Z:s.gate(w,N,Z),i) for i in range(s.l)]
    if cache:s.G=G=getattr(s,'G',None) or G
    P=[[u^v for u,v in zip(G[i],s.rnd(lambda Z:s.Y(Z,s.w0(a,Z)),i))] for i in range(s.l)]
    v={c:s.wc(w,N,c,s.r)[0] for c in range(1,s.j+1)};v[0]=s.w0(a,s.r);assert not any(v[0][s.Dl:])
    f=[]
    for kd,pl in s.rows:
      p=[0]*s.k
      for q in range(mu):
        cf=[0]*k0
        for u in range(4):
          d=pl.get((u,q))
          b=w[d] if d and d[0]=='w' else [y>>d[2]&1 for y in (N if d[0]=='N' else a)[d[1]]] if d else rb(h,'H')+[0]*(k0-h) if kd=='d' else rb(k0,'P') if kd=='s' and q==0 else (rb(k0,'m') if q else rb(k0,'0')) if kd=='m' else [0]*k0
          cf=[y^(e[u] if z else 0) for y,z in zip(cf,b)]
        p=pa(p,[0]*q+s.inT(cf))
      f.append(p)
    rp=lambda tag:[0 if tag in off else R.choice(Bel) for _ in range(s.k)];f.append(rp('M'));U=[rp('U') for _ in range(s.s)]
    gg=[[U[p][d]^X(mul(c,y[d]) for c,y in zip(s.c[p],f)) for d in range(s.k)] for p in range(s.s)]
    z=[0]*(s.k+8*mu)
    for r,y in zip(s.Rm+[s.mt],f):z=pa(z,pm(r,y))
    assert len(z)==s.k+8*mu
    return P,v,gg,z,[[ev(y,x) for y in f+U] for x in s.x]
  def check(s,V):
    P,v,gg,z,col=V;y=s.y;om=len(s.rows)+1
    if [len(p) for p in P]!=[5*(m-1)+1 for m in s.ms] or [len(v[c]) for c in v]!=[s.k0]*(s.j+1) or [len(p) for p in gg]!=[s.k]*s.s or len(z)!=s.k+8*s.mu or [len(c) for c in col]!=[om+s.s]*s.t:return 0
    for i in range(s.l):
      p=interp(list(range(len(P[i]))),P[i])
      if X(ev(p,b) for b in s.D[i])!=y:return 0
      y=ev(p,s.r[i])
    if y!=X(mul(a,b) for c in range(1,s.j+1) for a,b in zip(s.wc(s.w,s.Noff,c,s.r)[1],s.S(v[c])))^s.Y(s.r,v[0]):return 0
    if ev([tr(c) for c in s.top(z)],s.th)!=X(mul(s.xc[c],ev(v[c],s.th)) for c in v):return 0
    return all(ev(z,x)==X(mul(ev(r,x),y) for r,y in zip(s.Rm+[s.mt],cl)) and all(ev(gg[p],x)==cl[om+p]^X(mul(c,y) for c,y in zip(s.c[p],cl)) for p in range(s.s)) for x,cl in zip(s.x,col))
  def bits(s,V):
    P,v,gg,z,col=V;n=0;L=0
    for y in [y for p in P for y in p]+v[0][:s.Dl]+[y for c in range(1,s.j+1) for y in v[c][:s.tp]]:n=n<<8|y;L+=8
    for y in [y for p in gg+[z]+col for y in p]:
      for b in co(y):n=n<<1|b
      L+=4
    return n,L
  def rank(s,off=''):
    V=s.prove(off);assert s.check(V);n0,L=s.bits(V);want=L-8*(s.l+2)-4*s.t*(1+s.s);B={};idle=0
    while idle<30:
      n=s.bits(s.prove(off))[0]^n0
      while n and n.bit_length() in B:n^=B[n.bit_length()]
      if n:B[n.bit_length()]=n;idle=0
      else:idle+=1
    return len(B)-want
i=int(sys.argv[1]);sh=[([0,1,1],[3,3],2,2,2),([0,0,1],[4,3],1,3,1),([0,1,0,0,1],[3,3,3],1,3,1),([1,1,0,1],[3,4],2,2,1),([0,1,1],[4,3,3],1,2,1),([0,0,0,0,1],[4,4],1,4,2)][i%6]
t=T(*sh,i);print(sh,'xi',t.xi,'r',t.r,'honest',all(t.check(t.prove()) for _ in range(5)),'deg any rows',all(t.prove(junk=1) for _ in range(3)),end=' ')
bad=0
for _ in range(10):
    w={d:list(y) for d,y in t.w.items()};d=t.R.choice(list(w));w[d][t.tp+5]^=1;bad+=t.check(t.prove(w=w)) and t.A[d][2]!=0
print('false accepted',bad,'rank deficit',t.rank(),'controls',{o:t.rank(o) for o in ('c5HNPm0MU' if i<6 else '')})
V=t.prove();assert t.check(V) and not t.check(V[:4]+([],)) # a proof without columns is refused
