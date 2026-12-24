# The fields F, K and E of Section A, packing, and the AES relation of Section B, on Python integers. An element of E is a pair of words.
TH=0x033ce8beddc8a656; N=(0x35,0x8e,0x0e,1,1); M=(0xcd,0x70,0x4b,0x0a,0xcc); IMC=(14,11,13,9)
def km(a,b):
  r=0
  while b:
    if b&1: r^=a
    b>>=1; a<<=1
    if a>>64: a^=1<<64|27
  return r
def kf(a,i):   # a^(2^i); i is taken mod 64
  for _ in range(i%64): a=km(a,a)
  return a
def ea(*x):
  a=b=0
  for p,q in x: a^=p; b^=q
  return a,b
def em(a,b): t=km(a[1],b[1]); return km(a[0],b[0])^km(1<<61,t),km(a[0],b[1])^km(a[1],b[0])^t
def ep(a,n):
  r=(1,0)
  for _ in range(n): r=em(r,a)
  return r
def es(k,a): return km(k,a[0]),km(k,a[1])
def beta(j): return (1<<j,0) if j<8 else (0,1<<j-8)
IO=[0]
for k in range(8): t=1 if k==0 else km(t,TH); IO+=[x^t for x in IO]
def pack8(c):
  r=0
  for j in range(8): r^=km(IO[c[j]],1<<j)
  return r
def pack16(c): c=bytes(c).ljust(16,b'\0'); return pack8(c[:8]),pack8(c[8:])
PACK=[km(IO[1<<i%8],1<<i//8) for i in range(64)]   # row i: image of bit i of eight bytes
def invert(rows):
  r=[(x,1<<i) for i,x in enumerate(rows)]
  for c in range(64):
    p=next(i for i in range(c,64) if r[i][0]>>c&1); r[c],r[p]=r[p],r[c]
    r=[x if i==c or not x[0]>>c&1 else (x[0]^r[c][0],x[1]^r[c][1]) for i,x in enumerate(r)]
  return [x[1] for x in r]
UNPACK=invert(PACK)
def unpack8(w):
  r=0
  for i in range(64):
    if w>>i&1: r^=UNPACK[i]
  return r.to_bytes(8,'little')
def kinv(a):
  r=1
  for _ in range(63): a=km(a,a); r=km(r,a)
  return r
def mul(a,b):
  r=0
  for i in range(8): r^=a*(b>>i&1); a=(a<<1^0x11b*(a>>7))
  return r
INV=[0]+[next(b for b in range(256) if mul(a,b)==1) for a in range(1,256)]
rot=lambda x,k:(x<<k|x>>8-k)&255
SB=[(lambda y:y^rot(y,1)^rot(y,2)^rot(y,3)^rot(y,4)^0x63)(INV[a]) for a in range(256)]; ISB=[SB.index(a) for a in range(256)]
sr=lambda j:5*j%16
mix=lambda c,s:bytes(mul(c[0],s[i])^mul(c[1],s[i&12|i+1&3])^mul(c[2],s[i&12|i+2&3])^mul(c[3],s[i&12|i+3&3]) for i in range(16))
xor=lambda a,b:bytes(x^y for x,y in zip(a,b))
def schedule(k):
  rk=[bytes(k)]; rc=1
  for _ in range(10):
    p=rk[-1]; n=[]
    for i in range(16): n.append(p[i]^(SB[p[12+(i+1)%4]]^rc*(i==0) if i<4 else n[i-4]))
    rk.append(bytes(n)); rc=mul(rc,2)
  return rk
def states(pid,xi):
  """The ten S-box input states and the image eta."""
  rk=schedule(pid); s=xor(xi,rk[0]); v=[]
  for r in range(10): v.append(s); u=bytes(SB[s[sr(j)]] for j in range(16)); s=xor(mix((2,3,1,1),u) if r<9 else u,rk[r+1])
  return v,xor(s,xi)
def secret_from_s1(pid,eta,s1):
  """The preimage whose state s^1 is given, or None (Lemma 2)."""
  rk=schedule(pid); u=mix(IMC,xor(s1,rk[1])); s=bytearray(16)
  for j in range(16): s[sr(j)]=ISB[u[j]]
  xi=xor(s,rk[0]); return xi if states(pid,xi)[1]==eta else None
def kappa(pid,eta):
  rk=schedule(pid); ev=lambda y:mul(N[0],y)^mul(N[1],f(y,1))^mul(N[2],f(y,2))^f(y,3)^f(y,4); f=lambda y,i:f(mul(y,y),i-1) if i else y
  return [w for r in range(10) for w in pack16(ev(b^0x63) for b in (mix(IMC,rk[r+1]) if r<9 else xor(xor(rk[0],rk[10]),eta)))]
off=lambda g:g and 2+10*g
pt=lambda r:off(r//2)+4*(r&1); ps=lambda r:pt((r+9)%10)+2; pu=lambda i:off(i+1)+8; py=lambda k:2*k+4*(k>3)
def G(ch1,v):
  o=[]
  for h in (0,1):
    s=(0,0)
    for k in range(23,-1,-1): s=em(ea(s,v[py(k):py(k)+2]),ch1[2*h:2*h+2])
    o+=ea(s,v[8+2*h:10+2*h])
  return o
def Gp(ch2,w): return [w[i]^km(ch2[i],w[3]) for i in range(3)]
