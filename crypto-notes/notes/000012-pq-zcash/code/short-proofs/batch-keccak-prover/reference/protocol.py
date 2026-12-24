# protocol.py seed n: top, links, layers, join and both switches, 2 rounds; all fields are subfields of C=GF(2^384); ideal PCS (direct <W,A>)
import ctypes,os,random,sys,numpy as np
lib=ctypes.CDLL(os.path.join(os.path.dirname(os.path.abspath(__file__)),'gf384.so')); ob=ctypes.create_string_buffer(48); tb=lambda a:a.to_bytes(48,'little')
def mul(a,b): lib.mul(tb(a),tb(b),ob); return int.from_bytes(ob.raw,'little')
def fr(a,n=1): lib.fr(tb(a),n,ob); return int.from_bytes(ob.raw,'little')
def hor(s,w): lib.hor(s,tb(w),ob); return int.from_bytes(ob.raw,'little')
PO=1<<384|1<<12|13
def inv(a):
  u,v,x,y=a,PO,1,0
  while u!=1:
    j=u.bit_length()-v.bit_length()
    if j<0: u,v,x,y,j=v,u,y,x,-j
    u^=v<<j; x^=y<<j
    assert u
  return x
assert fr(2,384)==2 and inv(fr(2,192)^2) and inv(fr(2,128)^2)
def X(l):
  r=0
  for a in l: r^=a
  return r
dot=lambda a,b:X(map(mul,a,b))
def pw(a,n):
  o=[1]
  for _ in range(n-1): o.append(mul(o[-1],a))
  return o
def eq(r):
  o=[1]
  for x in r: t=[mul(a,x) for a in o]; o=[a^b for a,b in zip(o,t)]+t
  return o
def sk(k,z):
  for _ in range(k): z^=mul(z,z)
  return z
def sub(m): a=random.getrandbits(384); return X(fr(a,m*i) for i in range(384//m))
def solve(vs,t):
  B={}
  for i,a in enumerate(vs):
    m=1<<i
    while a and a.bit_length() in B: q=B[a.bit_length()]; a^=q[0]; m^=q[1]
    if a: B[a.bit_length()]=(a,m)
    elif t is None: return m
  m=0
  while t and t.bit_length() in B: q=B[t.bit_length()]; t^=q[0]; m^=q[1]
  return None if t else m
comb=lambda bs,m:X(b for i,b in enumerate(bs) if m>>i&1)
random.seed(int(sys.argv[1])); n=int(sys.argv[2]); J=512<<n; NR=2; nv=9+n
rF=lambda:sub(128); rE=lambda:sub(192); Tr=lambda a:a^fr(a,192)
Xk=sub(64); assert fr(Xk,32)!=Xk; XP=pw(Xk,128); Y=rF(); FB=pw(Y,128); assert fr(Y,64)!=Y
while 1:
  g=sub(8); gp=pw(g,9)
  if gp[8]^gp[4]^gp[3]^g^1==0: break
io=[comb(gp,b) for b in range(256)]; oi={a:b for b,a in enumerate(io)}
GM=np.array([[oi[mul(a,b)] for b in io] for a in io],dtype=np.uint8)
cb=[1]
for i in range(7): cb.append(next(b for b in range(256) if GM[b,b]^b==cb[-1]))
wb=[comb(cb,d) for d in range(256)]; w=[io[b] for b in wb]
vb=(2,16,77,94); vv=[io[b] for b in vb]; th=[io[b] for b in(147,138,218,126)]; PH=np.array([comb(vb,a) for a in range(16)],dtype=np.uint8)
assert X(vv)==1 and all(sk(7,mul(th[i],io[GM[PH[a],PH[b]]]))==(a&b)>>i&1 for a in range(16) for b in range(16) for i in range(4))
EXT=np.array([[oi[inv(w[128+a]^w[d])] for a in range(128)] for d in range(128)],dtype=np.uint8)
rot={(0,0):0}; x,y=1,0
for t in range(24): rot[x,y]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
RC=[0x0000000080000001,0x8000000080008008]; MW=(1<<64)-1; rol=lambda a,r:(a<<r|a>>64-r)&MW
def Lin(A):
  C=[X(A[x::5]) for x in range(5)]; A=[A[i]^C[(i-1)%5]^rol(C[(i+1)%5],1) for i in range(25)]
  A=[rol(A[i],rot[i%5,i//5]) for i in range(25)]; return [A[(i%5+3*(i//5))%5+5*(i%5)] for i in range(25)]
n1=lambda l:l//5*5+(l+1)%5; n2=lambda l:l//5*5+(l+2)%5
def rnd(A,r): B=Lin(A); A=[B[i]^(~B[n1(i)]&B[n2(i)]&MW) for i in range(25)]; A[0]^=RC[r]; return A
COL=[]
for l in range(25):
  for z in range(64): A=[0]*25; A[l]=1<<z; B=Lin(A); COL.append([(i,k) for i in range(25) for k in range(64) if B[i]>>k&1])
PAD=0x9f; iota=lambda W,p=PAD:W[:20]+[W[20]&(1<<56)-1|p<<56]+[0]*4
bits=lambda T:np.unpackbits(np.array(T,dtype='<u8').view(np.uint8),bitorder='little').reshape(len(T),-1)
arr=lambda l:np.frombuffer(b''.join(map(tb,l)),dtype='<u8').reshape(-1,6)
xs=lambda A,m:int.from_bytes(np.bitwise_xor.reduce(A[m.astype(bool)],axis=0).tobytes(),'little')
kw=lambda a:comb(XP,a)
def itp(v,base=0):
  if len(v)==1: return v
  h=len(v)//2; lo,hi=itp(v[:h],base),itp(v[h:],base+h); f1=[a^b for a,b in zip(lo,hi)]; c=w[base//h]
  return [a^mul(c,b) for a,b in zip(lo,f1)]+f1
low=lambda k:[1<<i for i in range(k) if i&k==i]
def mono(p):
  if len(p)==1: return p
  h=len(p)//2; a,b=mono(p[:h]),mono(p[h:]); o=a+b
  for e in low(h.bit_length()-1):
    for i,c in enumerate(b): o[i+e]^=c
  return o
def nov(p):
  if len(p)==1: return p
  p=p[:]; h=len(p)//2
  for i in range(2*h-1,h-1,-1):
    for e in low(h.bit_length()-1): p[i-h+e]^=p[i]
  return nov(p[:h])+nov(p[h:])
def pm(a,b):
  o=[0]*(len(a)+len(b)-1)
  for i,x in enumerate(a):
    if x:
      for j,y in enumerate(b): o[i+j]^=mul(x,y)
  return o
pa=lambda a,b:[x^y for x,y in zip(a+[0]*(len(b)-len(a)),b+[0]*(len(a)-len(b)))]
Ld=lambda z:[mul(sk(7,z),inv(z^a)) for a in w[:128]]
def Xb(z,k):
  o=[1]
  for i in range(k): a=sk(i,z); o+=[mul(a,b) for b in o]
  return o
chi=lambda b,l:b[l]^mul(1^b[n1(l)],b[n2(l)])
grp=lambda l:(3*(l//5)+l%5//2,64*(l%5&1))
lin=lambda T,i:[T[2*i],T[2*i]^T[2*i+1]]; fold=lambda T,r:[T[i]^mul(r,T[i]^T[i+1]) for i in range(0,len(T),2)]
def gen(bad=None):
  W=[[random.getrandbits(64) for _ in range(21)] for _ in range(J)]; S0=[0]*J; R={}; I0=8*random.randrange(J//8)
  for I in range(J):
    p=PAD
    if bad=='pad' and I==I0+3: p=0x9e; W[I][20]=W[I][20]&(1<<56)-1|p<<56
    S0[I]=iota(W[I],p); o=rnd(rnd(S0[I],0),1)[:4]; lv=I&7
    if (bad,I) in(('path',I0+2),('chain',I0+6),('root',I0+7)): o[1]^=1<<9
    k=(W[I|7][0]>>2*lv&3)^(bad=='sel' and I==I0+4)
    if lv<6: W[I+1][4*k:4*k+4]=o
    elif lv==6: W[I+1][16:20]=o
    else: R[I]=o
  return W,S0,R
tgt=lambda I,k:None if I&7==7 else (I+1,16 if I&7==6 else 4*k)
def coins(): return dict(p=rF(),c=[rF() for _ in range(nv)],lr=[rF() for _ in range(nv)],mu=rF(),nu=rF(),L=[dict(g=rF(),z=rF(),rho=[rF() for _ in range(n+6)],al=rF(),t=rF()) for _ in range(NR)])
def pub(co):  # V's weight chain (independent of messages)
  s=dict(tau=eq(co['c'][:2]),om=eq(co['c'][2:9]),r=co['c'][9:],t=Xk,kl=pw(co['p'],4)+[0],nb=5); o=[]
  for r in range(NR-1,-1,-1):
    c=co['L'][r]; L=Ld(c['z']); G=pw(c['g'],8); s['cj']=[X(mul(fr(s['tau'][i],j),th[i]) for i in range(4)) for j in range(8)]
    s['g0']=g=[mul(mul(G[j],s['cj'][j]),dot([fr(a,j) for a in s['om']],L)) for j in range(8)]
    for i,q in enumerate(c['rho']): g=[mul(g[j],1^fr(s['r'][i],j)^q if i<n else 1^mul(q,1^fr(s['t'],i-n+j))) for j in range(8)]
    s['Lam']=[X(mul(g[j],fr(k,j)) for j in range(8)) for k in s['kl']]; A=pw(c['al'],s['nb']); E=eq(c['rho'][n:]); AE=[[mul(a,e) for e in E] for a in A]
    U=[X(AE[i][k] for i,k in q if i<s['nb']) for q in COL]; s['cst']=0
    if r==0: s['cst']=comb(U[1336:1344],PAD); U=U[:1336]+[0]*264
    Ti=pw(inv(c['t']),128); k=[0]*15
    for l in range(25): k[grp(l)[0]]^=dot(U[64*l:64*l+64],Ti[grp(l)[1]:])
    s.update(U=U,G=G,A=A,L=L,Ti=Ti,rc=mul(s['kl'][0],comb(pw(s['t'],64),RC[r]))); o.append(s); t64=fr(c['t'],6)
    s=dict(tau=vv,om=L,r=c['rho'][:n],t=c['t'],kl=[mul(k[grp(l)[0]],t64 if grp(l)[1] else 1) for l in range(25)],nb=25)
  return o+[s]
def iw(s): e=eq(s['r']); q=[mul(s['tau'][I&3],s['om'][I>>2]) for I in range(512)]; return [mul(e[I>>9],q[I&511]) for I in range(J)]
def prove(W,S0,co,pb):
  St=[S0,[rnd(a,0) for a in S0]]; St.append([rnd(a,1) for a in St[1]]); wI=eq(co['c']); P=pw(co['p'],4); M={'L':[]}; ne=1<<n
  M['vo']=dot(wI,[dot(P,map(kw,a[:4])) for a in St[2]]); WK=[list(map(kw,a)) for a in W]
  T=[wI]+[[W[I|7][0]>>2*(I&7)+u&1 for I in range(J)] for u in(0,1)]+[[dot(P,WK[tgt(I,k)[0]][tgt(I,k)[1]:]) if tgt(I,k) else 0 for I in range(J)] for k in range(4)]; M['lm']=[]
  for q in co['lr']:
    a=[0]*5
    for i in range(len(T[0])//2):
      u,b0,b1,s0,s1,s2,s3=[lin(t,i) for t in T]; lo=pa(s0,pm(b0,pa(s0,s1))); hi=pa(s2,pm(b0,pa(s2,s3))); a=pa(a,pm(u,pa(lo,pm(b1,pa(lo,hi)))))
    M['lm'].append(a); T=[fold(t,q) for t in T]
  M['vl']=X(M['lm'][0][1:]); M['le']=[t[0] for t in T[1:]]
  for s,r in zip(pb,range(NR-1,-1,-1)):
    c=co['L'][r]; nb=s['nb']; B=bits([Lin(a)[:nb] for a in St[r]]).reshape(ne,128,4,nb,64)
    A=PH[B[:,:,0]|B[:,:,1]<<1|B[:,:,2]<<2|B[:,:,3]<<3].transpose(2,3,0,1).reshape(-1,128); Ex=np.zeros_like(A)  # (lane,z,e)
    for d in range(128): Ex^=GM[A[:,d][:,None],EXT[d][None,:]]
    A=np.concatenate([A,Ex],1).reshape(nb,-1,256); Pp=np.concatenate([A[l]^GM[1^A[n1(l)],A[n2(l)]] for l in range(nb)])
    e=eq(s['r']); te=[mul(a,b) for a in pw(s['t'],64) for b in e]; Wt=[mul(k,a) for k in s['kl'] for a in te]; Wa=arr(Wt)
    Sp=[[xs(Wa,Pp[:,q]>>u&1) for u in range(8)] for q in range(256)]; H=[0]*512; y=[]; om=s['om']
    for j in range(8):
      Mj=[dot(gp,a) for a in Sp]; y.append(mul(s['cj'][j],dot(om,Mj))); k=mul(s['G'][j],s['cj'][j])
      H=pa(H,pm([mul(k,a) for a in mono(itp(om))],mono(itp(Mj)))); Sp=[[fr(a) for a in b] for b in Sp]; om=[fr(a) for a in om]
    H=nov(H); assert not any(H[382:]) and H[127]==dot(s['G'],y)
    q=arr([mul(vv[I&3],s['L'][I>>2]) for I in range(512)]); B=B.reshape(ne,512,nb,64)
    Az=[[xs(q,B[e,:,l,z]) for z in range(64) for e in range(ne)] for l in range(nb)]
    Om=[X(mul(s['g0'][j],fr(a,j)) for j in range(8)) for a in Wt]; Om=[Om[64*ne*l:64*ne*(l+1)] for l in range(nb)]; ms=[]
    for q in c['rho']:
      a=[0]*4
      for l in range(nb):
        for i in range(len(Om[0])//2): a=pa(a,pm(lin(Om[l],i),pa(lin(Az[l],i),pm(pa([1],lin(Az[n1(l)],i)),lin(Az[n2(l)],i)))))
      ms.append(a); Om=[fold(t,q) for t in Om]; Az=[fold(t,q) for t in Az]
    Sb=bits(St[r] if r else [a+[0]*4 for a in W]); q=arr(iw(pb[NR-r])); Sh=[xs(q,Sb[:,x]) for x in range(1600)]; h=[0]*255
    for l in range(25):
      if grp(l)[1]==0:
        m=64 if l%5==4 else 128; u=s['U'][64*l:64*l+m]+[0]*(128-m); h=pa(h,pm(u[::-1],Sh[64*l:64*l+m]))
    M['L'].append(dict(y=y[:7],H=H[:382],m=ms,b=[t[0] for t in Az],h=h))
  s=pb[-1]; q=iw(s); M['wt']=[mul(a,k) for a in q for k in s['kl'][:21]]; eqq=eq(co['lr'][3:])
  M['wt2']=[eqq[I>>3] if I&7==7 and l==0 else 0 for I in range(J) for l in range(21)]; Wb=bits([[a] for b in W for a in b])
  M['s']=[[xs(arr(M[k]),Wb[:,z]) for z in range(64)] for k in('wt','wt2')]
  AL=[0]*(21*J); e=eq(co['lr']); mp=[[mul(a,b) for b in P] for a in pw(co['mu'],4)]
  for I in range(J):
    for k in range(4):
      if tgt(I,k):
        for l in range(4): AL[21*tgt(I,k)[0]+tgt(I,k)[1]+l]^=mul(e[I],mp[k][l])
  M['AL']=AL; M['WK']=[a for b in WK for a in b]; return M   # wt,wt2,AL are public tables; WK is the oracle
XJ=[[fr(XP[z],64-j) for z in range(64)] for j in range(64)]
def front(M,co,pb,R,side,cheat):
  wI=eq(co['c']); P=pw(co['p'],4); pr=X(mul(wI[I],dot(P,map(kw,o))) for I,o in R.items()); v=M['vo'] if side=='out' else M['vl']^pr; u=v^pr
  for a,q in zip(M['lm'],co['lr']): u=dot([a[0],u^X(a[2:])]+a[2:],pw(q,5))
  le=M['le'][:]; k=1
  for a,b in zip(co['c'],co['lr']): k=mul(k,1^a^b)
  f=lambda:u^mul(k,dot(eq(le[:2]),le[2:]))
  if cheat=='s': le[2]^=mul(f(),inv(mul(k,eq(le[:2])[0])))
  if cheat=='b': d=f(); le[0]^=1; d2=f()^d; le[0]^=1^mul(d,inv(d2))
  if f(): return 'link'
  for s,m,r in zip(pb,M['L'],range(NR-1,-1,-1)):
    c=co['L'][r]; v^=s['rc']; y=m['y']+[fr(v,7)^X(fr(m['y'][j],7-j) for j in range(7))]; H=m['H'][:]; H[127]=dot(s['G'],y); v=dot(H,Xb(c['z'],9))
    for a,q in zip(m['m'],c['rho']): v=dot([a[0],v^a[2]^a[3]]+a[2:],pw(q,4))
    b=m['b'][:]; f=lambda:v^X(mul(s['Lam'][l],chi(b,l)) for l in range(s['nb']))
    if cheat: d=f(); b[0]^=1; d2=f()^d; b[0]^=1^mul(d,inv(d2))
    if f(): return 'layer%d'%r
    h=m['h'][:]; h[127]=dot(s['A'],b)^s['cst']; v=mul(s['Ti'][127],dot(h,pw(c['t'],255)))
  ee=[pw(pb[-1]['t'],64),[mul(a,b) for a in eq(co['lr'][:3]) for b in(1,co['mu'])]+[0]*48]
  return [v,le[0]^mul(co['mu'],le[1])],ee,dot(pw(co['mu'],4),le[2:])
def back(M,co,fro,mode,cheat,ds=None,sg=None):
  if isinstance(fro,str): return fro
  vs,ee,TL=fro; s=[a[:] for a in M['s']]
  if ds: s[0]=pa(s[0],ds)
  for k in(0,1):
    if cheat: s[k][0]^=mul(vs[k]^dot(ee[k],s[k]),inv(ee[k][0]))
    if vs[k]!=dot(ee[k],s[k]): return 's%d'%k
  s=[a^mul(co['nu'],b) for a,b in zip(*s)]; wt=[a^mul(co['nu'],b) if b else a for a,b in zip(M['wt'],M['wt2'])]; y=[dot(a,s) for a in XJ]
  if mode=='F': sg=sg or [rF() for _ in range(8)]; sg=[sg[j>>3] for j in range(64)]; tr=lambda a:a; m=1
  else: sg=sg or [rE()^mul(Y,rE()) for _ in(0,1)]; sg=[sg[j>>5] for j in range(64)]; tr=Tr; m=rE()^mul(Y,rE())
  T=tr(mul(m,TL)^X(fr(mul(a,b),j) for j,(a,b) in enumerate(zip(sg,y)))); sb=b''.join(map(tb,sg)); A=[tr(hor(sb,a)^mul(m,b)) for a,b in zip(wt,M['AL'])]
  k=128 if mode=='F' else 192; assert fr(T,k)==T and fr(A[5],k)==A[5]
  return 'ACCEPT' if dot(M['WK'],A)==T else 'oracle'
for bad in(None,'path','chain','root','sel','pad'):
  W,S0,R=gen(bad); co=coins(); pb=pub(co); M=prove(W,S0,co,pb)
  print(bad or 'honest',[(sd,pt,[back(M,co,front(M,co,pb,R,sd,pt),md,pt) for md in('F','E')]) for sd,pt in(('out',0),('link',0),('out','s'),('out','b'),('link','s'))],flush=True)
  if bad!='root': continue
  fro=front(M,co,pb,R,'link','s'); t=pb[-1]['t']; D=fro[0][0]^dot(fro[1][0],M['s'][0]); assert D
  nd=[a[1] for a in XJ]; full=[1]
  for a in nd: full=pm(full,[a,1])
  def lag(j):
    q=[0]*64; c=0
    for i in range(64,0,-1): c=full[i]^mul(c,nd[j]); q[i-1]=c
    k=inv(dot(q,pw(nd[j],64))); return [mul(k,a) for a in q]
  for G in(0,3,7):
    lg=[lag(8*G+j) for j in range(8)]; lt=[dot(a,fro[1][0]) for a in lg]
    while 1:
      V=[rF() for _ in range(7)]; A=[1]
      for b in V: e=X(mul(c,fr(b,j)) for j,c in enumerate(A)); A=[fr(p)^mul(e,q) for p,q in zip([0]+A,A+[0])]
      dy=lambda c:[fr(mul(c,A[j]),128-8*G-j) for j in range(8)]
      c=solve([dot(lt,dy(b)) for b in FB],D)
      if c: break
    d=dy(comb(FB,c)); ds=[X(mul(d[j],lg[j][z]) for j in range(8)) for z in range(64)]; res=[]
    for hit in(1,1,0,0):
      sg=[rF() for _ in range(8)]
      if hit: sg[G]=fr(comb(V,random.getrandbits(7)),128-8*G)
      res.append(back(M,co,fro,'F',0,ds,sg))
    nroot=sum(X(fr(mul(fr(comb(V,m),128-8*G),d[j]),8*G+j) for j in range(8))==0 for m in range(128))
    print('planted roots group',G,'in,in,out,out',res,'roots',nroot,flush=True)
  m=solve(XP[:64]+[mul(t,a) for a in XP[:64]],D); ds=[kw(m&MW),kw(m>>64)]
  print('sigma in E',[back(M,co,fro,'E',0,ds,[rE(),rE()]) for _ in range(3)],'same lie, sigma in C',[back(M,co,fro,'E',0,ds) for _ in range(3)],flush=True)
m=solve(XP[:65],None); print('paired t=X: deg',m.bit_length()-1,'weight zero',comb(XP,m)==0,'; random t nonzero',sum(kw(m&MW)^mul(rF(),kw(m>>64))!=0 for _ in range(20)),'/20')
ok=[0]*5
for _ in range(10):
  wt=[rF() for _ in range(8)]; rr=[rE() for _ in range(3)]; sg=[rE()^mul(Y,rE()) for _ in(0,1)]; sg=[sg[j>>5] for j in range(64)]; sb=b''.join(map(tb,sg))
  ok[0]+=dot(eq(rr),[Tr(hor(sb,a)) for a in wt])==Tr(X(fr(mul(sg[j],dot(eq([fr(a,192-j) for a in rr]),wt)),j) for j in range(64)))
  z=rF(); mp=[1]
  for i in range(16): mp=pm(mp,[fr(z,8*i),1])
  assert all(a in oi for a in mp); A=[random.choice(io) for _ in range(128)]; sc=[mul(a,inv(dot(mp,pw(b,17)))) for a,b in zip(A,w)]; ref=dot(A,Ld(z))
  Hk=[[mp[a+b+1] if a+b<16 else 0 for b in range(16)] for a in range(16)]; pws=[pw(b,16) for b in w[:128]]; Ya=[dot(sc,[q[a] for q in pws]) for a in range(16)]
  ok[1]+=ref==mul(sk(7,z),dot(pw(z,16),[dot(q,Ya) for q in Hk]))
  c=[nov(list(q)) for q in zip(*[nov(q) for q in Hk])]; xb=[Xb(b,4) for b in w[:128]]; Yj=[dot(sc,[q[a] for q in xb]) for a in range(16)]
  ok[2]+=ref==mul(sk(7,z),dot(Xb(z,4),[dot(q,Yj) for q in c])) and all(c[a][b]==0 for a in range(16) for b in range(16) if a+b>15)
  y=rF(); sy=sk(7,y); iy=inv(sy); p=[0,iy]
  for k in range(2,129): p.append(mul(iy,X(p[k-(1<<i)] for i in range(8) if 1<<i<k)))
  An=[inv(sk(7,z))]; iz=inv(y^z)
  for k in range(1,129): An.append(mul(An[-1]^p[k],iz))
  ok[3]+=all(mul(mul(fr(sy,j),sk(7,z)),An[1<<j])==dot([fr(a,j) for a in Ld(y)],Ld(z)) for j in range(8))
  E=[rF() for _ in range(64)]; Ti=pw(inv(y),65); Rk=[dot(E[k:]+E[:k],Ti) for k in range(64)]
  ok[4]+=all(Rk[(k+1)%64]==mul(y,Rk[k]^mul(1^Ti[64],E[k])) for k in range(64))
print('weight extension, syndrome fold (monomial, novel basis), point-weight recurrence, rotation recurrence (of 10):',ok)
