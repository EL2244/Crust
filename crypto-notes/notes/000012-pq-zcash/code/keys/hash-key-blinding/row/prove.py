# Reference prover of the row, in both formats. Every message is computed from its definition (hon and mask in the Lean file ProverSimulatorDefs).
# prove(fmt, program, shape, cid, pin, msg, psi, x, mask) -> proof bytes, or None for a refusal. x: the 16 secret input words; mask(i): answer of mask call i.
import struct,functools,relation,compiler as cc,verify_keccak as VK,verify_blake3 as VB
def operands(P,row,w):   # the words on sides A, B, C of one row
  s=[0,0,0]
  for i,k in row:
    f,_,_,m1,m2=P['kinds'][k][0]; y=0
    for _,r,m,_,_ in P['kinds'][k]: y^=cc.rol(w[i],r)&m
    for a in range(3):
      if f>>a&1: s[a]^=y&m1
    if f&8: s[2]^=cc.rol(y,63)&m2
  return s
def rows(P):
  it=iter(P['terms']); return [[next(it) for _ in range(h)] for h in P['hd']]
def trace(P,x,pin):   # runs the word program: each defining row is u = (p + r) ^ o on 32-bit halves
  nd=P['NW']-P['NI']; w=[0]*nd+list(x)+VK.words(pin)+P['consts']
  for c,row in enumerate(rows(P)[:nd]):
    v={13:0,14:0,15:0}
    for i,k in row[1:]:
      for f,r,m,_,_ in P['kinds'][k]: v[f]^=cc.rol(w[i],r)&m
    w[c]=((v[13]&cc.LO)+(v[14]&cc.LO)&cc.LO|(v[13]&cc.HI)+(v[14]&cc.HI)&cc.HI)^v[15]
  return w
U=lambda b:struct.unpack('<%dI'%(len(b)//4),b)
def keymap(a): return cc.b3c(relation.cv0(relation.TK),U(a),64,10)
def blind(alpha,y,v=None): return cc.b3c(U(v),U(alpha+y),64,0) if v else cc.b3c(relation.cv0(relation.TB_),U(alpha+y),64,10)
def inputs(a,alpha): return [l|h<<32 for l,h in zip(U(a),U(alpha+keymap(a)))]

class Refuse(Exception): pass
class Keccak:
  V=VK; first=0; unval=staticmethod(VK.unval)
  sym=staticmethod(lambda g,n:g(n//8)[32+16*(n%8):][:16])
  data=staticmethod(lambda NS,j:j+4)
  coef=staticmethod(lambda NS,i,c:4*((NS+3)//4+1)+8*c+i)
  def __init__(s,cid,head): s.st=s.D=VK.K_(cid,head,1,0)[:32]; s.msg=head[:32]
  column=staticmethod(lambda sy:bytes(sy[4*G+k][p] for G in range(2) for p in range(16) for k in range(4)))
  def commit(s,cols,d,t,rho):
    cf=d&1; s.lv=lv=[[VK.K_(s.msg,c,2,0,x)[:32] for x,c in enumerate(cols)]]
    for l in range(0,d-cf,2): p=lv[-1]; lv.append([VK.K_(b'',b''.join(p[i:i+4]),3,l//2+1,i//4)[:32] for i in range(0,len(p),4)])
    s.n=1
    for i in range(0,len(lv[-1]),4): s.st=VK.K_(s.st,b''.join(lv[-1][i:i+4]),1,s.n)[:32]; s.n+=1
    return s.st,b''.join(VK.K_(s.st,b'',4,j)[:160] for j in range(2))
  def send(s,m,g):
    b=[m[i:i+128] for i in range(0,len(m),128)]
    for y in b[:-1]: s.st=VK.K_(s.st,y,1,s.n)[:32]; s.n+=1
    for c in range(s.first,2**(g+7)):
      s.O=VK.K_(s.st,b[-1],1,s.n,c)
      if int.from_bytes(s.O[160:],'little')%2**g==0: s.st=s.O[:32]; s.n+=1; return c,VK.fb(s.O[32:48])
    raise Refuse
  def taus(s,nu): return [VK.fb(s.O[32+16*j:][:16]) for j in (0,1,2,3,4,5,6,7,6)]
  def places(s): return s.O[48:]
  def opening(s,col,sy,x,d,w):
    cf=d&1; o=col
    for l in range(0,d-cf,2): o+=b''.join(s.lv[l//2][x>>l^i] for i in (1,2,3))
    return o+(s.lv[-1][x>>d-1^1] if cf else b'')
_beta=[1]
for _t in VB.TT: _beta+=[VB.mul(y,_t) for y in _beta]
_VAL=VB.tables([_beta[p+16*q] for p in range(16) for q in range(8)])
class Blake3:
  V=VB; first=0; unval=staticmethod(VB.unval)
  sym=staticmethod(lambda g,n:g(n//4)[16*(n%4):][:16])
  data=staticmethod(lambda NS,j:j)
  coef=staticmethod(lambda NS,i,c:(NS+7)//8*8+1024*(i//4)+4*c+i%4)
  def __init__(s,cid,head): s.st=s.D=VB.HH(1,0,0,cid,head)[:32]; s.msg=head[:32]; s.n=0
  column=staticmethod(lambda sy:b''.join(sy))
  def commit(s,cols,d,t,rho):
    s.lv=lv=[[VB.HH(2,1,x,VB.HH(2,0,x,s.msg,c[:64])[:32],c[64:])[:32] for x,c in enumerate(cols)]]
    for l in range(1,d+1): p=lv[-1]; lv.append([VB.HH(3,l,i//2,s.D,p[i]+p[i+1])[:32] for i in range(0,len(p),2)])
    for i in range(0,t,2): s.n+=1; s.st=VB.HH(1,s.n,0,s.st,b''.join(lv[-1][i:i+2]))[:32]
    return s.st,b''.join(VB.HH(4,s.n,j,s.st,b'') for j in range((rho+1)//2))
  def send(s,m,g):
    b=[m[i:i+64] for i in range(0,len(m),64)]
    for y in b[:-1]: s.n+=1; s.st=VB.HH(1,s.n,0,s.st,y)[:32]
    s.n+=1
    for c in range(s.first,2**(g+7)):
      O=VB.HH(1,s.n,c,s.st,b[-1])
      if U(O)[15]%2**g==0: s.st=O[:32]; return c,VB.fb(O[32:48])
    raise Refuse
  def taus(s,nu): return [VB.fb(VB.HH(4,s.n,j//4,s.st,b'')[j%4*16:][:16]) for j in range(nu)]
  def places(s): return VB.HH(4,s.n,0,s.st,b'')
  def opening(s,col,sy,x,d,w): return b''.join(sy[:w+1])+b''.join(s.lv[l][x>>l^1] for l in range(d))
Keccak.val=staticmethod(VK.val); Blake3.val=staticmethod(lambda b:VB.app(_VAL,b))

def prove(fmt,name,shape,cid,pin,msg,psi,x,mask,log=None):
  try: return _prove(fmt,name,shape,cid,pin,msg,psi,x,functools.lru_cache(None)(mask),{} if log is None else log)
  except Refuse: return None
def _prove(fmt,name,shape,cid,pin,msg,psi,x,mask,log):
  V=fmt.V; mul,sq,frob,dot,eqv,XP=V.mul,V.sq,V.frob,V.dot,V.eqv,V.XP
  P=VB.load(name); d,t,w,m,rho,gq,gx=shape; NW=P['NW']; n=NW//2; LR=V.lg(w); H=t+1; K0=H+m; K1=K0+rho-1; NS=(w+1)*m; L=1+2*LR
  y=trace(P,x,pin); R=rows(P); O=[operands(P,r,y) for r in R]+[[0,0,0]]*(512-len(R))
  ser=lambda l:b''.join(V.ti(a).to_bytes(16,'little') for a in l); sum_=lambda l:functools.reduce(int.__xor__,l,0)
  fold=lambda a,r:[a[i]^mul(r,a[i]^a[i+1]) for i in range(0,len(a),2)]
  # the table: symbols of the witness, extra symbols and pads, then the coefficients of the rows
  sg_=lambda k:fmt.val(fmt.sym(mask,k))
  D=[fmt.val(struct.pack('<2Q',*y[2*j:2*j+2])) for j in range(n)]+[sg_(fmt.data(NS,j)) for j in range(n,NS)]
  pad=lambda k:D[NS-1-k]
  D[NS-1-(L+46)]=mul(pad(L+44),pad(L+45))
  for b in range(7): D[NS-1-(L+54+b)]=frob(pad(L+47+b),1<<b)
  tb=[[sg_(fmt.coef(NS,i,c)) for c in range(H)]+D[i*m:i*m+m] for i in range(w+1)]+[[sg_(fmt.coef(NS,w+1+i,c)) for c in range(k)] for i,k in enumerate((K0,K1))]
  val=[]; sy=[]
  for p in range(t<<d): N=V.Nall(p,K1); val.append([dot(r,N) for r in tb]); sy.append([fmt.unval(a) for a in val[-1]]+[bytes(16)]*(5-w))
  cols=[fmt.column(s) for s in sy]
  T=fmt(cid,msg+pin+psi); cap,z=T.commit(cols,d,t,rho); out=[cap]
  def send(l,g,fix=0):
    b=ser(l); c,r=T.send(b,g+(gx-2)*(1-fix)); out.extend([b,struct.pack('<I',c)]); return r
  # g = V + sum of z_i U_i, read back from its values on the first 128 points
  zs=[[mul(V.fb(z[32*q:][:16]),functools.reduce(mul,[V.fb(z[32*q+16:][:16])]*i,1)) for i in range(w+2)] for q in range(rho)]
  g=[val[p][w+2]^dot(V.Nall(p,rho),[dot(q,val[p]) for q in zs]) for p in range(128)]
  for l in range(7):
    for b in range(0,128,2<<l):
      for i in range(b,b+(1<<l)): g[i+(1<<l)]^=g[i]; g[i]^=mul(V.om(b>>l),g[i+(1<<l)])
  assert not any(g[K1:]); send(g[:K1],5); ta=T.taus(9); ta[6]=V.TA6
  # phase 1: the rows
  A,B,C=([[O[c][a]>>l&1 for c in range(512)] for l in range(64)] for a in range(3)); rh=[]
  for j in range(9):
    e=eqv(ta[j+1:]); h=[0,0]
    for l in range(64):
      a,b,c=A[l],B[l],C[l]; s=[0,0]
      for i in range(0,len(a),2):
        u,v=a[i]^a[i+1],b[i]^b[i+1]
        if u or v or c[i]^c[i+1]: s[0]^=mul(e[i//2],mul(a[i],v)^mul(u,b[i])^c[i]^c[i+1]); s[1]^=mul(e[i//2],mul(u,v))
      h=[p^mul(XP[l],q) for p,q in zip(h,s)]
    r=send([h[i]^pad(L+2*j+i) for i in (0,1)],3); rh.append(r); A,B,C=([fold(a,r) for a in X] for X in (A,B,C))
  def plain(A,B,rounds,k):   # sum over j of <A_j, B_j>, lowest variable first
    rs=[]
    for j in range(rounds):
      h=[sum_(mul(a[i],b[i]) for a,b in zip(A,B) for i in range(0,len(a),2)),sum_(mul(a[i]^a[i+1],b[i]^b[i+1]) for a,b in zip(A,B) for i in range(0,len(a),2))]
      r=send([h[i]^pad(k+2*j+i) for i in (0,1)],3); rs.append(r); A,B=([fold(a,r) for a in X] for X in (A,B))
    return rs,A,B
  # phases 2 and 3: the bits of a word, then the two operands
  s,a,b=plain([[mul(XP[l],A[l][0]) for l in range(64)]],[[B[l][0] for l in range(64)]],6,L+18)
  ab,bb=a[0][0]^pad(L+44),b[0][0]^pad(L+45); th=send([ab,bb],3); t2=sq(th)
  # phase 4: the bits of a symbol
  es=eqv(s); side=[[mul(mul(th,es[l]),XP[l]) for l in range(64)],[mul(t2,e) for e in es],[mul(es[63],XP[l]) for l in range(64)]]
  GX=[[sum_(side[a][p] for a,o in enumerate(operands(P,[(0,k)],[1<<l])) for p in range(64) if o>>p&1) for l in range(64)] for k in range(P['NK'])]
  e=eqv(rh); lam=[[0]*128 for _ in range(n)]
  for c,row in enumerate(R):
    for i,k in row:
      if i<NW:
        for l in range(64): lam[i//2][64*(i&1)+l]^=mul(e[c],GX[k][l])
  rr,mu,_=plain(lam,[[y[2*j+(I>>6)]>>(I&63)&1 for I in range(128)] for j in range(n)],7,L+30); mu=[a[0] for a in mu]
  # phase 5: from bits to symbols
  ck=[functools.reduce(mul,(1^mul(V.TF[i][-k%128],1^rr[(i+3)%7]) for i in range(7))) for k in range(128)]
  Wf=[D[:n]]
  for k in range(127): Wf.append([sq(a) for a in Wf[-1]])
  a=[mul(ck[k],dot(mu,Wf[-k%128])) for k in range(128)]; sg=[]
  for b in range(7):
    c=send([sum_(a[k] for k in range(128) if k>>b&1)^pad(L+47+b)],2); sg.append(c)
    for k in range(128):
      if k>>b&1: a[k]=mul(c,frob(a[k],1<<b)); ck[k]=mul(c,frob(ck[k],1<<b))
  # weights of the pads, and of the symbols
  pw={}
  for j in range(9): pw[L+2*j]=ta[j]^rh[j]; pw[L+2*j+1]=ta[j]^sq(rh[j])
  def weigh(W,rs,k):
    for j,r in enumerate(rs):
      for i in W: W[i]=mul(W[i],r)
      W[k+2*j]=1; W[k+2*j+1]=r^sq(r)
  weigh(pw,s,L+18); pw[L+44]=bb^th; pw[L+45]=ab^t2; pw[L+46]=1; weigh(pw,rr,L+30)
  for b in range(7): pw[L+47+b]=1; pw[L+54+b]=sg[b]
  Aw=[0]*NS
  for j in range(n):
    q=mu[j]
    for k in range(128): Aw[j]^=mul(ck[k],q); q=sq(q)
  for k,v in pw.items(): Aw[NS-1-k]=v
  # phase 6: the rows of the table
  col=lambda X:[[X[i*m+c] if i<w else 0 for i in range(1<<LR)] for c in range(m)]
  u,a,ws=plain(col(Aw),col(D),LR,1); a,ws=([p[0] for p in X] for X in (a,ws)); eu=eqv(u)
  pe={k:v for k,v in pw.items() if k<m}; weigh(pe,u,1); ee=[pe.get(m-1-c,0) for c in range(m)]
  if not(a[m-1] and eu[n//m]): raise Refuse
  G,Pw=tb[w+1][H:],tb[w][H:]
  be=send([dot(ee,G),dot(a,G)^dot(ee,ws),dot(a,Pw)],4)
  if not(be and mul(be,a[n%m])^ee[n%m]): raise Refuse
  co=[mul(be,q) for q in eu[:w]]+[sq(be),1]
  send([dot(co,[r[c] for r in tb]) for c in range(K0)],gq,1); pz=T.places()
  for j in range(t): p=(j<<d)+struct.unpack('<H',pz[2*j:2*j+2])[0]%(1<<d); out.append(T.opening(cols[p],sy[p],p,d,w))
  log.update(tb=tb,y=y)
  return b''.join(out)
