# Compares the two-stage trial Dec* with the ordinary trial Dec on a plain model of
# ML-KEM-1024 (FIPS 203), and checks that a wallet can rebuild c from (mu, x).
# Kinds of ciphertext:
#   valid   an honest payment                scope   sent to another key of the account
#   u0      inner ciphertext with u = 0      ad      tried under another label
#   coins   other encryption randomness      wx      one bit of w or x flipped
#   lowbit  lowest bit of ct flipped         filler  random w and x
#   anybit  any one bit of ct flipped        freem   message not derived from the seed
import hashlib as H, random
random.seed(1)
q=3329;br=lambda x:int(f'{x:07b}'[::-1],2);Z=[pow(17,br(i),q) for i in range(128)];Gm=[pow(17,2*br(i)+1,q) for i in range(128)]
def ntt(f):
 f=f[:];k=1;l=128
 while l>=2:
  for s in range(0,256,2*l):
   z=Z[k];k+=1
   for j in range(s,s+l):t=z*f[j+l]%q;f[j+l]=(f[j]-t)%q;f[j]=(f[j]+t)%q
  l//=2
 return f
def intt(f):
 f=f[:];k=127;l=2
 while l<=128:
  for s in range(0,256,2*l):
   z=Z[k];k-=1
   for j in range(s,s+l):t=f[j];f[j]=(t+f[j+l])%q;f[j+l]=z*(f[j+l]-t)%q
  l*=2
 return [x*3303%q for x in f]
def dot(a,b):
 o=[0]*256
 for f,g in zip(a,b):
  for i in range(128):o[2*i]+=f[2*i]*g[2*i]+f[2*i+1]*g[2*i+1]*Gm[i];o[2*i+1]+=f[2*i]*g[2*i+1]+f[2*i+1]*g[2*i]
 return [x%q for x in o]
enc=lambda f,d:sum(x<<(d*i) for i,x in enumerate(f)).to_bytes(32*d,'little')
def dec(b,d):n=int.from_bytes(b,'little');return [n>>(d*i)&((1<<d)-1) for i in range(256)]
cmp=lambda f,d:[((x<<d)+q//2)//q%(1<<d) for x in f];dcm=lambda f,d:[(x*q+(1<<d-1))>>d for x in f]
def cbd(s,n):
 b=int.from_bytes(H.shake_256(s+bytes([n])).digest(128),'little');return [((b>>4*i&1)+(b>>4*i+1&1)-(b>>4*i+2&1)-(b>>4*i+3&1))%q for i in range(256)]
def smp(s):
 b=H.shake_128(s).digest(1008);o=[]
 for i in range(0,1008,3):
  for x in (b[i]+256*(b[i+1]&15),(b[i+1]>>4)+16*b[i+2]):
   if x<q:o.append(x)
 return o[:256]
add=lambda *a:[sum(x)%q for x in zip(*a)];xor=lambda a,b:bytes(x^y for x,y in zip(a,b));G=lambda t,n,*a:H.shake_256(t+b''.join(a)).digest(n)
class Key:
 def __init__(k,sd):
  g=H.sha3_512(sd[:32]+b'\4').digest();k.z=sd[32:];k.A=[[smp(g[:32]+bytes([j,i])) for j in range(4)] for i in range(4)]
  k.s=[ntt(cbd(g[32:],i)) for i in range(4)];k.t=[add(dot(k.A[i],k.s),ntt(cbd(g[32:],4+i))) for i in range(4)];k.h=H.sha3_256(b''.join(enc(x,12) for x in k.t)+g[:32]).digest()
 def pke(k,m,r):
  y=[ntt(cbd(r,i)) for i in range(4)];u=[add(intt(dot([k.A[j][i] for j in range(4)],y)),cbd(r,4+i)) for i in range(4)]
  return b''.join(enc(cmp(x,11),11) for x in u)+enc(cmp(add(intt(dot(k.t,y)),cbd(r,8),dcm(dec(m,1),1)),5),5)
 def encaps(k,m):g=H.sha3_512(m+k.h).digest();return g[:32],k.pke(m,g[32:])
 def decrypt(k,c):w=intt(dot(k.s,[ntt(dcm(dec(c[352*i:352*i+352],11),11)) for i in range(4)]));return enc(cmp([(a-b)%q for a,b in zip(dcm(dec(c[1408:],5),5),w)],1),1)
 def decaps(k,c):K,c2=k.encaps(k.decrypt(c));return K if c2==c else H.shake_256(k.z+c).digest(32)
g=8
class W:
 def __init__(w):w.dt=random.randbytes(32);w.k=[Key(G(b'key',64,w.dt,bytes([j]))) for j in range(g)]
 sc=lambda w,d:G(b'scp',1,w.dt,d)[0]%g
 sg=lambda w,d:G(b'sg_',32,w.dt,d)
 def tail(w,K,c,ad):mu=xor(c[1568:1600],G(b'wrp',32,K,ad));d=xor(c[1600:],G(b'msk',16,mu,ad));return mu,d,G(b'con',32,mu,ad,d,w.sg(d))
 def Dec(w,c,ad):
  for j,k in enumerate(w.k):
   K=k.decaps(c[:1568]);mu,d,m=w.tail(K,c,ad)
   if w.sc(d)==j and k.encaps(m)==(K,c[:1568]):return d,mu
def Enc(d,sg,k,mu,ad,f=None):
 m=G(b'con',32,mu,ad,d,sg);K,ct=k.encaps(m);return (f(m,ct) if f else ct)+xor(mu,G(b'wrp',32,K,ad))+xor(d,G(b'msk',16,mu,ad))
mut=0
# Dec*: stage 1 on every key, then one re-encryption. dm is the dummy key for when none passes.
# The number of passes is returned for this test only; a real trial must keep it to itself.
def staged(ws,c,ad,dm):
 p=[];al=[];global mut
 for i,w in enumerate(ws):
  for j,k in enumerate(w.k):
   m=k.decrypt(c[:1568]);K=H.sha3_512(m+k.h).digest()[:32];mu,d,m2=w.tail(K,c,ad)
   al.append((i,j,m,K,mu,d))
   if m==m2:p.append(al[-1])
 r=None
 i,j,m,K,mu,d=p[0] if p else al[dm]
 ok=ws[i].sc(d)==j and ws[i].k[j].encaps(m)==(K,c[:1568]);mut+=ok and not p
 if p and ok:r=(i,d,mu)
 return len(p),r
ws=[W() for _ in range(2)]
def flip(b,lo,hi,bit=None):b=bytearray(b);b[random.randrange(lo,hi)]^=1<<(random.randrange(8) if bit is None else bit);return bytes(b)
for name in 'valid u0 coins lowbit anybit scope ad wx filler freem'.split():
 n=eq=ps=ac=mx=rb=0
 for _ in range(20):
  i=random.randrange(2);w=ws[i];d,mu,ad=random.randbytes(16),random.randbytes(32),random.randbytes(32);k=w.k[(w.sc(d)+(name=='scope'))%g]
  f={'u0':lambda m,c:bytes(1408)+enc(cmp(dcm(dec(m,1),1),5),5),'coins':lambda m,c:k.pke(m,random.randbytes(32)),'lowbit':lambda m,c:flip(c,0,1,0),'anybit':lambda m,c:flip(c,0,1568)}.get(name)
  c=Enc(d,w.sg(d),k,mu,ad,f)
  if name=='freem':K,ct=k.encaps(random.randbytes(32));c=ct+xor(mu,G(b'wrp',32,K,ad))+c[1600:]
  if name=='ad':ad=random.randbytes(32)
  if name=='wx':c=flip(c,1568,1616)
  if name=='filler':c=c[:1568]+random.randbytes(48)
  ref=[(a,)+x for a,v in enumerate(ws) if (x:=v.Dec(c,ad))];np_,r=staged(ws,c,ad,g*i+w.sc(d));n+=1;eq+=ref==([r] if r else []);ps+=np_;mx=max(mx,np_);ac+=r is not None
  if r:d2=xor(c[1600:],G(b'msk',16,r[2],ad));rb+=Enc(d2,w.sg(d2),w.k[w.sc(d2)],r[2],ad)==c
 print(name,'cases',n,'Dec*=Dec',eq,'stage-1 passes',ps,'max a cell',mx,'accepted',ac,'c rebuilt',rb,'mutant without pass test accepts (running)',mut,flush=True)
