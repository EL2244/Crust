# A verifier for the key proof of Appendix E, written from the page. verify(set, sighash, reply) returns 'ok' or the name of the first check that fails. off: checks to leave out, for tests.
from fields import *; from Crypto.Hash import TurboSHAKE256; import struct
h=lambda role,m:TurboSHAKE256.new(data=m,domain=role).read(64)
num=lambda b:int.from_bytes(b,'little'); xor=lambda v:__import__('functools').reduce(int.__xor__,v,0)
def size(s): t,r,g,d=SETS[s]; return 32+64+24+8*(160+r)+16*319+3*576+t*(224+512)+sum(d)
def parse(s,b):
  t,r,g,d=SETS[s]; p=0; o={}
  for k,n in (('key',32),('rk',64),('n0',6),('g',8*(160+r)),('n1',6),('P',16*319),('n2',6),('z',3*576),('n3',6),('cols',736*t),('stub',sum(d))): o[k]=b[p:p+n]; p+=n
  return o
def rank_ok(xs):   # the rank test: no nonzero binary sequence of length 32 obeys the recurrence of prod (X + x_q)
  D=[1]
  for x in xs: D=[a^bm(b,x) for a,b in zip([0]+D,D+[0])]
  eq=[sum((D[k]>>u&1)<<n+k for k in range(len(D))) for n in range(32-len(xs)) for u in range(16)]; piv={}
  for v in eq:
    while v and v.bit_length() in piv: v^=piv[v.bit_length()]
    if v: piv[v.bit_length()]=v
  return len(piv)==32
def coins(s,x,stub,off=()):
  t,r,G,D=SETS[s]; link=bytes(32); p=0; c={}
  for i in range(4):
    key=blake3(ident(s)+bytes([i+1])+x+link+stub[:p]).digest(); a=blake3(stub[p:p+D[i]],key=key).digest(32+16*(r+1)); p+=D[i]; link=a[:32]; a=a[32:]
    if num(link[:4])&(1<<G[i])-1 and 'grinding' not in off: return None
    if i==0: w=struct.unpack('<%dQ'%(2*r+2),a); c['y'],c['al']=w[:r+1],w[r+1:]
    if i==1:
      c.update(zip(('zeta','tau','kappa','gamma','th'),(num(a[16*k:16*k+16]) for k in range(5))))
      if not c['tau'] or fpow(c['zeta'],65536)==c['zeta']: return None
    if i==2:
      c['xi']=num(a[:16])
      if not c['xi']>>64 or not fm(c['tau'],c['xi'])>>64: return None
    if i==3: c['pos']=a[:t]
  return c
def column(leaf):   # the lanes after the salt hold two 32-bit words each, in their even and odd bits; word 3u+a has coordinate u of rows 32a..32a+31
  w=[sum((l>>2*i+e&1)<<i for i in range(32)) for l in struct.unpack('<24Q',leaf[32:]) for e in(0,1)]
  return [sum((w[3*u+i//32]>>i%32&1)<<u for u in range(16)) for i in range(96)]
def verify(s,x,b,off=()):
  t,r,G,D=SETS[s]
  if len(b)!=size(s) and 'length' not in off: return 'length'
  o=parse(s,b); c=coins(s,x,o['stub'],off)
  if not c: return 'coins'
  roots=b''; cols=[]
  for q in range(t):
    v=o['cols'][736*q:736*q+736]; n=h(LEAF,v[:224]); cols.append(column(v[:224]))
    for l in range(8): sb=v[224+64*l:288+64*l]; n=h(NODE,sb+n if c['pos'][q]>>l&1 else n+sb)
    roots+=n
  ch=o['key']+ident(s); p=0
  for i,rt in enumerate((h(TOP,o['rk']+roots),h(MSG,o['g']),h(MSG,o['P']),h(MSG,o['z']))):
    ch=h(LINK,ch+rt+o['n%d'%i])
    if ch[:D[i]]!=o['stub'][p:p+D[i]] and 'hash' not in off: return 'digest %d'%(i+1)
    p+=D[i]
  zeta,tau,kappa,gamma,th,xi=(c[k] for k in('zeta','tau','kappa','gamma','th','xi')); pw=lambda a,n:list(__import__('itertools').accumulate([1]+[a]*n,fm))
  T,X,TH=pw(tau,160),pw(xi,160),pw(th,56); t1,t2=fm(tau,xi),finv(xi); p1,p2=pw(t1,288),pw(t2,288)
  L=[]; Z=1
  for l in range(24):
    Z=fm(Z,zeta^emb(l)); a=1; d=1
    for k in range(24):
      if k!=l: a=fm(a,zeta^emb(k)); d=bm(d,l^k)
    L.append(fm(a,emb(binv(d))))
  kb=[fm(kappa,CB[g]) for g in range(10)]; E=xor(fm(a,b) for a,b in zip(T[:160],X)); rk=struct.unpack('<8Q',o['rk'])
  def at_xi(w):   # weights on the bits of a state -> the value at xi of each component's weight polynomial
    return [xor(fm(w[g//2,y,2*i+g%2],X[32*y+i]) for y in range(5) for i in range(32) if w.get((g//2,y,2*i+g%2))) for g in range(10)]
  def through(w):   # weights on L^-1 of a lane -> weights on the lane
    par=[[xor(w.get((x,y,z),0) for y in range(5)) for z in range(64)] for x in range(5)]
    phi=[[xor(par[(x+dx)%5][(z+dz)%64] for dx in range(5) for dz in range(64) if J[dx]>>dz&1) for z in range(64)] for x in range(5)]
    return {(y,(2*x+3*y)%5,(z+ROT[x,y])%64):w.get((x,y,z),0)^phi[x][z] for x in range(5) for y in range(5) for z in range(64)}
  grp=lambda words,e0,shift=0:{((n-shift)%5,(n-shift)//5,z):fm(TH[e0+2*(n-words[0])+z//32],T[z%32]) for n in words for z in range(64)}
  w1,w2,w3=grp(range(16,25),1),grp(range(16,25),19),grp(range(8,16),37); w4={(n%5,n//5,z):fm(TH[53+n//2],1<<64*(n&1)+z) for n in range(8) for z in range(64)}
  nxt=at_xi(through({(x,y,z):fm(kb[2*x+z%2],T[32*y+z//2]) for x in range(5) for y in range(5) for z in range(64)})); first={0:at_xi(through(w1)),12:at_xi(through({**w2,**w3}))}
  Y={}   # weights of z3: (row, component)
  for g in range(10):
    for l in range(24): Y[l,6+g]=fm(fm(L[l],kb[g]^kb[(g-4)%10]),E)^(first[l][g] if l in first else fm(L[l-1],nxt[g]))
  for k,w in enumerate((grp(range(8,16),37,8),w4)):
    for g,v in enumerate(at_xi(w)): Y[24+k,6+g]=fm(fm(L[12*k+11],kb[g]),E)^v
  a=fm(fm(kappa,Z),E)
  for sl in range(27):
    for u in range(16): Y[26+(16*sl+u)//12,4+(16*sl+u)%12]=fm(a,CB[u])
    a=fm(a,zeta)
  for k in range(132): Y[64+k//12,4+k%12]=1<<k%128; Y[75+k//12,4+k%12]=fm(X[160],1<<k%128)
  pub=xor(fm(fm(L[l],kb[z%2]),T[z//2]) for l in range(24) for z in range(64) if RC[l%12]>>z&1)
  pub^=xor(w[1,3,z] for w,tag in((w1,TAG_KEY),(w2,TAG_BLIND)) for z in range(64) if WORD(tag)>>z&1)^xor(w4[n%5,n//5,z] for n in range(8) for z in range(64) if rk[n]>>z&1)
  P=[num(o['P'][16*k:16*k+16]) for k in range(319)]; P.insert(159,pub); v=0
  for a in reversed(P): v=fm(v,xi)^a
  z=[[num(o['z'][576*k+36*u:576*k+36*u+36]) for u in range(16)] for k in range(3)]; z1,z2=[comb(p1,a) for a in z[0]],[comb(p2,a) for a in z[1]]; G_=pw(gamma,10)
  rhs=xor(fm(kb[g],fm(z1[6+(g+2)%10],z2[6+(g+4)%10])) for g in range(10))^fm(xi,xor(fm(G_[g+1],z1[6+g]) for g in range(10)))^comb(p2,z[2][15])
  if fm(v,p2[159])!=rhs and 'V0' not in off: return 'V0'
  c1,c2=solver(p1[:128]),solver(p2[:128]); m1,m2=c1(p1[128])|1<<128,c2(p2[128])|1<<128
  A1,A2=[c1(a) for a in L+[Z]],[c2(a) for a in L+[Z]]; A3={k:c2(a) for k,a in Y.items()}; g=struct.unpack('<%dQ'%(160+r),o['g'])
  for q in range(t):
    x_=point(q,c['pos'][q]); U=cols[q]; xp=[EXP[LOG[x_]*k%65535] for k in range(288)]; ev=lambda a:comb(xp,a); xk=emb(x_); lhs=0
    for a in reversed(g): lhs=km(lhs,xk)^a
    rhs=xor(km(emb(U[92+k]),1<<k) for k in range(4)); eu=[emb(u) for u in U[:92]]
    for j in range(r+1):
      a=0
      for u in reversed(eu): a=km(a,c['al'][j])^u
      rhs^=km(km(a,c['y'][j]),emb(xp[j]))
    if lhs!=rhs and 'g' not in off: return 'g'
    zz=[xor(bm(1<<u,ev(a)) for u,a in enumerate(zk)) for zk in z]
    for k,(A,m) in enumerate(((A1,m1),(A2,m2))):
      if zz[k]!=xor(bm(ev(A[l]),U[l]) for l in range(24))^bm(ev(A[24]),U[86+k])^bm(ev(m),U[88+k]) and 'z' not in off: return 'z%d'%(k+1)
    if zz[2]!=U[91]^bm(ev(m2),U[90])^xor(bm(bm(DUAL[u],ev(a)),U[i]) for (i,u),a in A3.items()) and 'z' not in off: return 'z3'
  return 'ok'
