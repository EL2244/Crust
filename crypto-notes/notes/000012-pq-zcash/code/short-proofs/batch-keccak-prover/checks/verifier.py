# verifier.py n rounds full seed [layer]: plain layer verifier against the C verifier, on honest proofs and cheaters with planted roots
import sys,struct,random,subprocess,os,tempfile
BIN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../prover/replay'); TMP=tempfile.TemporaryDirectory(); os.chdir(TMP.name)
MK=(1<<128)-1; M1=int.from_bytes(b'\1'*256,'big'); M3=int.from_bytes(b'0'*256,'big')
def sp(a): return int.from_bytes(bin(a)[2:].encode(),'big')&M1
def mul(a,b):
  c=int((sp(a)*sp(b)&M1|M3).to_bytes(256,'big'),2)
  for _ in (0,1): h=c>>128; c=(c&MK)^h^h<<1^h<<2^h<<7
  return c
def fr(a,n=1):
  for _ in range(n): a=mul(a,a)
  return a
def inv(a):
  r=1
  for _ in range(127): a=mul(a,a); r=mul(r,a)
  return r
def X(l):
  r=0
  for a in l: r^=a
  return r
def eq(r):
  o=[1]
  for x in r: o=[y for a in o for y in (a^mul(a,x),mul(a,x))]
  return o
def pw(a,n):
  o=[1]
  for _ in range(n-1): o.append(mul(o[-1],a))
  return o
def sk(k,z):
  for _ in range(k): z^=mul(z,z)
  return z
def binv(l):
  p=[1]
  for a in l: p.append(mul(p[-1],a))
  c=inv(p[-1]); o=[0]*len(l)
  for i in range(len(l)-1,-1,-1): o[i]=mul(c,p[i]); c=mul(c,l[i])
  return o
rot={(0,0):0}; x,y=1,0
for t in range(24): rot[x,y]=(t+1)*(t+2)//2%64; x,y=y,(2*x+3*y)%5
def rc(t):
  R=1
  for _ in range(t%255): R<<=1; R^=0x171 if R&256 else 0
  return R&1
RC=[sum(rc(j+7*i)<<(2**j-1) for j in range(7)) for i in range(24)]
W=(1<<64)-1; rol=lambda a,r:(a<<r|a>>64-r)&W
def Lin(A):
  C=[X(A[x::5]) for x in range(5)]; A=[A[i]^C[(i-1)%5]^rol(C[(i+1)%5],1) for i in range(25)]
  A=[rol(A[i],rot[i%5,i//5]) for i in range(25)]; return [A[(i%5+3*(i//5))%5+5*(i%5)] for i in range(25)]
def kp(A,nr):
  for r in range(24-nr,24):
    B=Lin(A); A=[B[i]^(~B[i//5*5+(i+1)%5]&B[i//5*5+(i+2)%5]&W) for i in range(25)]; A[0]^=RC[r]
  return A
import hashlib
a=[0]*25; a[0]=0x1f; a[20]=1<<63; assert struct.pack('<4Q',*kp(a,24)[:4])==hashlib.shake_128(b'').digest(32)
COL=[]
for l in range(25):
  for z in range(64):
    A=[0]*25; A[l]=1<<z; B=Lin(A); COL.append([(i,k) for i in range(25) for k in range(64) if B[i]>>k&1])
ld=lambda n,s:(lambda b:[int.from_bytes(b[i:i+s],'little') for i in range(0,len(b),s)])(open(n,'rb').read())
def sv(n,l,s): open(n,'wb').write(b''.join(a.to_bytes(s,'little') for a in l))
n,NR,FULL,seed=map(int,sys.argv[1:5]); random.seed(seed); J=512<<n; no=25 if FULL else 4
subprocess.run([BIN,str(n),str(NR),str(FULL),'d',str(seed)],check=True)
K=ld('const',16); cb,vv,th=K[:9],K[9:13],K[13:]; PF,CO,IN,OUT=ld('pf',16),ld('coin',16),ld('in',8),ld('out',8)
assert cb[0]==1 and all(fr(cb[i])^cb[i]==cb[i-1] for i in range(1,9)) and X(vv)==1 and all(fr(a,8)==a for a in vv+th+cb[:8])
phi=lambda a:X(vv[i] for i in range(4) if a>>i&1)
assert all(sk(7,mul(th[i],mul(phi(a),phi(b))))==(a&b)>>i&1 for a in range(16) for b in range(16) for i in range(4))  # s_7 = Tr on GF(256)
w=[X(cb[i] for i in range(9) if d>>i&1) for d in range(128)]
oi=lambda I,l:I//8*8*no+8*l+I%8
assert all(kp(IN[21*I:21*I+21]+[0]*4,NR)[:no]==[OUT[oi(I,l)] for l in range(no)] for I in random.sample(range(J),40))
grp=lambda l:(3*(l//5)+l%5//2,64*(l%5&1))
def gw(s): T=pw(s['t'],128); return [[mul(s['k'][grp(l)[0]],T[grp(l)[1]+z]) for z in range(64)] for l in range(25)]
def iw(s): e=eq(s['r']); q=[mul(s['tau'][I&3],s['om'][I>>2]) for I in range(512)]; return [mul(e[I>>9],q[I&511]) for I in range(J)]
def claim(s,get,nl):
  u=gw(s); return X(mul(a,X(u[l][z] for l in range(nl) for z in range(64) if get(I,l)>>z&1)) for I,a in enumerate(iw(s)))
def Ld(z): s=sk(7,z); return [mul(s,a) for a in binv([z^b for b in w])]
def chi(b,l): return b[l]^mul(1^b[l//5*5+(l+1)%5],b[l//5*5+(l+2)%5])
def top(co): return dict(tau=eq(co[1:3]),om=eq(co[3:10]),r=co[10:10+n],t=co[10+n],k=[a if FULL or i<2 else 0 for i,a in enumerate(pw(co[0],15))])
def ver(pf,co,inn,out,tr=None):
  s=top(co); ci=pi=11+n; v=claim(s,lambda I,l:out[oi(I,l)],no)
  for l in range(NR-1,-1,-1):
    nb=25 if FULL or l<NR-1 else 5; P={}; T=pw(s['t'],65)
    v^=mul(s['k'][0],X(T[z] for z in range(64) if RC[24-NR+l]>>z&1))
    P['y']=pi; y=pf[pi:pi+7]; pi+=8; y.append(fr(v,7)^X(fr(y[j],7-j) for j in range(7))); P['c']=ci; G=pw(co[ci],8); z=co[ci+1]; ci+=2
    P['H']=pi; h=pf[pi:pi+127]+[X(map(mul,G,y))]+pf[pi+127:pi+381]; pi+=382
    Xp=[1]
    for k in range(9): a=sk(k,z); Xp+=[mul(a,b) for b in Xp]
    v=X(map(mul,h,Xp)); L=Ld(z); g=[]; om=s['om']; P['X127']=Xp[127]
    for j in range(8): g.append(mul(mul(G[j],X(mul(fr(s['tau'][i],j),th[i]) for i in range(4))),X(map(mul,om,L)))); om=[fr(a) for a in om]
    rho=co[ci:ci+n+6]; ci+=n+6; P['m']=pi
    for i,r in enumerate(rho):
      m0,m2,m3=pf[pi:pi+3]; pi+=4; v=m0^mul(r,v^m2^m3^mul(r,m2^mul(r,m3)))
      g=[mul(g[j],1^fr(s['r'][i],j)^r if i<n else 1^mul(r,1^fr(s['t'],5-(i-n)+j))) for j in range(8)]
    P['b']=pi; b=pf[pi:pi+nb]; pi+=nb+1
    Lam=[X(mul(g[j],fr(mul(s['k'][grp(i)[0]],T[grp(i)[1]]),j)) for j in range(8)) for i in range(nb)]; P['Lam']=Lam
    if v!=X(mul(Lam[i],chi(b,i)) for i in range(nb)): return -l-1
    A=pw(co[ci],nb); t=co[ci+1]; ci+=2; E=eq(rho[n:]); AE=[[mul(a,e) for e in E] for a in A]
    U=[X(AE[i][k] for i,k in c if i<nb) for c in COL]
    P['h']=pi; h=pf[pi:pi+127]+[X(map(mul,A,b))]+pf[pi+127:pi+254]; pi+=255
    Ti=pw(inv(t),128); v=mul(Ti[127],X(map(mul,h,pw(t,255)))); k=[0]*15
    for i in range(25): k[grp(i)[0]]^=X(mul(U[64*i+q],Ti[grp(i)[1]+q]) for q in range(64))
    s=dict(tau=vv,om=L,r=rho[:n],t=t,k=k)
    if tr is not None: tr.append(P)
  if tr is not None: tr.append(s)
  return int(pi==len(pf) and v==claim(s,lambda I,l:inn[21*I+l],21))
def cv(pf,co,inn,out,mode):
  sv('pf.test',pf,16);sv('coin.test',co,16);sv('in.test',inn,8);sv('out.test',out,8); return int(subprocess.run([BIN,str(n),str(NR),str(FULL),mode],capture_output=True).stdout)
TR=[]; print('honest: python',ver(PF,CO,IN,OUT,TR),'C forced',cv(PF,CO,IN,OUT,'f'),'C hashed',cv(PF,CO,IN,OUT,'v'),'elements',len(PF),'coins',len(CO))
rf=lambda:random.getrandbits(128)
def roots(c,k):
  p=[1]
  for s in [c]+[rf() for _ in range(k-1)]: p=[a^mul(s,b) for a,b in zip([0]+p,p+[0])]
  return p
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
def nov(p,k):
  if k<0: return p
  p=p[:]; d=1<<k; lo=[1<<i for i in range(k) if i&k==i]
  for i in range(2*d-1,d-1,-1):
    for e in lo: p[i-d+e]^=p[i]
  return nov(p[:d],k-1)+nov(p[d:],k-1)
O2=OUT[:]; I0,l0,z0=random.randrange(8,J),random.randrange(no),random.randrange(64); O2[oi(I0,l0)]^=1<<z0
s0=top(CO); D=mul(iw(s0)[I0],gw(s0)[l0][z0]); LY=int(sys.argv[5]) if len(sys.argv)>5 else 0; PF0=PF[:]
def cheat(P,D,pf):
  c0=P['c']; nb=len(P['Lam']); d=mul(mul(fr(D,7),pw(CO[c0],8)[7]),P['X127'])
  for i in range(n+6): d=mul(d,CO[c0+2+i])
  b=pf[P['b']:P['b']+nb]; b2=[b[0]^1]+b[1:]; d=mul(d,inv(X(mul(P['Lam'][i],chi(b,i)^chi(b2,i)) for i in range(nb)))); pf[P['b']]^=d; return d
pf=PF[:]; d=D
for q in TR[:-1]: d=cheat(q,d,pf)
print('cheat at every layer (0 = only the input oracle fails): python',ver(pf,CO,IN,O2),'C forced',cv(pf,CO,IN,O2,'f'))
for q in TR[:LY]: D=cheat(q,D,PF)
P=TR[LY]; c0=P['c']; nb=len(P['Lam'])
def rep(nm,pf):
  print(nm,'python',ver(pf,CO,IN,O2),'C forced',cv(pf,CO,IN,O2,'f'),'C hashed',cv(pf,CO,IN,O2,'v'),flush=True)
rep('false statement, honest messages',PF)
for hit in (1,0):
  tag=' coin in root set' if hit else ' coin outside'; cc=lambda i:CO[i] if hit else rf()
  while 1:
    e=roots(cc(c0),7); c=solve([X(fr(mul(1<<i,e[j]),7-j) for j in range(8)) for i in range(128)],fr(D,7))
    if c: break
  pf=PF[:]
  for j in range(7): pf[P['y']+j]^=mul(c,e[j])
  rep('gam 7 roots'+tag,pf)
  d=mul(fr(D,7),pw(CO[c0],8)[7]); e=nov(roots(cc(c0+1),381)+[0]*130,8); assert not any(e[382:]); c=mul(d,inv(e[127])); pf=PF[:]
  for j,a in enumerate(e[:127]+e[128:382]): pf[P['H']+j]^=mul(c,a)
  rep('z 381 roots'+tag,pf); d=mul(d,P['X127'])
  for i in range(n+6):
    if i in (0,n,n+5):
      e=roots(cc(c0+2+i),3); c=mul(d,inv(e[1]^e[2]^e[3])); pf=PF[:]
      for j,q in enumerate((0,2,3)): pf[P['m']+4*i+j]^=mul(c,e[q])
      rep('cubic round %d 3 roots'%i+tag,pf)
    d=mul(d,CO[c0+2+i])
  b=PF[P['b']:P['b']+nb]; f=lambda dl:X(mul(P['Lam'][i],chi(b,i)^chi([x^y for x,y in zip(b,dl)],i)) for i in range(nb))
  while 1:
    e=roots(cc(c0+n+8),nb-1); c=solve([f([mul(1<<i,a) for a in e]) for i in range(128)],d)
    if c: break
  pf=PF[:]
  for j in range(nb): pf[P['b']+j]^=mul(c,e[j])
  rep('al %d roots'%(nb-1)+tag,pf)
  d=mul(d,inv(f([1]+[0]*(nb-1)))); pf=PF[:]; pf[P['b']]^=d; e=roots(cc(c0+n+9),254); c=mul(d,inv(e[127]))
  for j,a in enumerate(e[:127]+e[128:]): pf[P['h']+j]^=mul(c,a)
  rep("t' 254 roots"+tag,pf)
PF=PF0
# why Section E hashes the statement: the stand-in transcript binds only IN[5]^OUT[3], so a statement chosen after the coins passes
u=gw(s0); m=solve([u[l][z] for l in range(3) for z in range(64)],None); O3=OUT[:]
for l in range(3): O3[oi(100,l)]^=m>>64*l&W
print('output chosen after the coins: C hashed',cv(PF,CO,IN,O3,'v'))
u=gw(TR[-1]); m=solve([u[l][z] for l in range(3) for z in range(64)],None); I3=IN[:]
for l in range(3): I3[2100+l]^=m>>64*l&W
print('input chosen after the coins: C hashed',cv(PF,CO,I3,OUT,'v'),'trailing garbage: C hashed',cv(PF+[5],CO,IN,OUT,'v'))
# fixed word basis t=X in GF(2^64) with paired lanes: one error works for all coins
a=rf(); Xk=a^fr(a,64); m=solve(pw(Xk,65),None); O4=OUT[:]; O4[oi(100,0)]^=m&W; O4[oi(100,1)]^=m>>64; ok=0
for _ in range(3):
  s=top([rf() for _ in range(10+n)]+[Xk]); ok+=claim(s,lambda I,l:OUT[oi(I,l)]^O4[oi(I,l)],no)==0
print('t=X paired: error invisible',ok,'/3, deg',m.bit_length()-1)
