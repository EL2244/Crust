# second.py: a second implementation of format.txt on its own sponge, compared with signer.py on 36 vectors
import ctypes,hashlib,sys,random,os
os.chdir(os.path.dirname(os.path.abspath(__file__))); os.makedirs('build',exist_ok=True); assert not os.system('gcc -O3 -shared -fPIC sponge.c -o build/sponge.so')
L_=ctypes.CDLL('build/sponge.so')
buf=ctypes.create_string_buffer(136)
def sp(d,j,nr=12,dom=0x1f):
    L_.sponge(d,len(d),dom,buf,j,nr); return buf.raw[:j]
def z(x,j):
    assert len(x)<=j; return x+bytes(j-len(x))
le=lambda x,n:x.to_bytes(n,'little'); LE=lambda b:int.from_bytes(b,'little')
SETS={'S0':(0,16,16,68,8,22,5,13,40,9,9),'P0':(0,16,21,68,8,28,5,13,40,9,9),'F21':(0,16,16,68,7,34,3,21,39,9,9),
'R13':(1,16,16,64,8,22,5,13,40,None,3),'A18':(2,18,18,70,8,25,5,13,40,10,4),'S18':(3,18,18,76,8,25,5,13,40,11,4),
'S18x11':(3,18,18,76,8,23,6,11,40,11,4),'All20':(3,20,20,84,8,28,5,13,40,13,5),'SE':(4,32,32,68,8,28,5,13,40,17,7)}
class S:
  def __init__(o,name,sg=0):
    o.name=name;o.sg=sg
    (o.form,o.n,o.s,o.v,o.a,o.kf,o.eta,o.L,o.lam,o.b1,o.b4)=SETS[name]
    o.srch=o.form in(1,2); o.c=8*((o.s+7)//8); o.g=128//o.c; o.tries=0
  def h(o,d,w,j): return sp(d+le(w|o.sg<<51,7),j)
  def W(o,t,l=0,k=0,ht=0,i=0): return t<<44|l<<o.lam|k<<32|ht<<24|i
  def A(o,tr): return o.P+le(tr,8)
  def C(o,A,w,x,y=b'',j=None):
    if o.form==4: d=z(x,32)+A[:32]+z(y,32)+z(A[32:],32)
    else: d=z(x,24)+A+z(y,24)+A if o.form==0 else A+z(x,24)+A+z(y,24)
    return o.h(d,w,j or o.n)
  def T(o,A,w,d,b): return o.h(z(A+le(w,8)+d,136*b-8),(w>>44)<<44,o.n)
  def secs(o,tr,w,lo,hi):
    out=[];cache={}
    for i in range(lo,hi):
      q=i//o.g
      if q not in cache: cache[q]=o.h(z(o.K1+le(tr,8),128),w|q,128)
      b=o.c*(i%o.g); out.append(cache[q][b:b+o.s])
    return out
  def step(o,l,tr,k,i,j,x):
    io=4*i+2-j if o.form==1 else 64*(i//10)+4*(i%10)+j
    return o.C(o.A(tr),o.W(0,l,k,0,io),x,j=(o.s if j<2 else o.n))
  def run(o,l,tr,k,i,x,a,b):
    for j in range(a,b): x=o.step(l,tr,k,i,j,x)
    return x
  def leaf(o,l,tr,k,e):
    A=o.A(tr)
    if o.form==1:
      gs=[b''.join(e[8*t:8*t+8]) for t in range(8)]
      return o.h(z(A+le(o.W(1,l,k),8),136)+bytes(8).join(gs),1<<44,o.n)
    return o.T(A,o.W(1,l,k),b''.join(e),o.b1)
  def tree(o,l,tr): # levels 0..eta-1
    lv=[[o.leaf(l,tr,k,[o.run(l,tr,k,i,x,0,3) for i,x in enumerate(o.secs(tr,o.W(5,l,k),0,o.v))]) for k in range(1<<o.eta)]]
    for j in range(1,o.eta):
      p=lv[-1]; lv.append([o.C(o.A(tr),o.W(2,l,0,j,q),p[2*q],p[2*q+1]) for q in range(len(p)//2)])
    return lv
  def top(o,l,tr,c,a,b): return o.C(o.A(tr),o.W(2,l,0,o.eta,c),a,b)
  def gen(o,coins):
    o.K1,o.K2,o.P=coins[:32],coins[32:64],coins[64:96]
    t=o.tree(o.L-1,0); o.root=o.top(o.L-1,0,0,*t[-1]); return o.P+o.root
  def dig(o,R,root,m):
    vk=o.P+root
    X=R+vk+m if o.form==0 else vk+R+m if o.form==1 else z(vk,64)+R+m
    D=o.h(z(X,128),7<<44,64); x=LE(D[:32])
    J=[(x>>o.a*t)&((1<<o.a)-1) for t in range(o.kf)]; I=LE(D[32:])%(1<<o.eta*o.L)
    return J,[((I>>o.eta*l)&((1<<o.eta)-1),I>>o.eta*(l+1)) for l in range(o.L)]
  def fleaf(o,tr,k,idx,x): return o.C(o.A(tr),o.W(3,0,k,0,idx),x)
  def digits(o,y): # None if invalid
    x=LE(y); dl=[(x>>2*i)&3 for i in range(4*o.n)]
    if not o.srch:
      d=dl[:o.v-4]; s=sum(3-t for t in d); return d+[(s>>2*j)&3 for j in range(4)]
    if o.form==2:
      return dl[:70] if sum(dl[:70])==105 and x>>140==0 else None
    tot,nu,de=(72,9,8)
    if sum(dl)!=tot: return None
    p=0
    for i in range(o.v):
      if abs(p-nu*i//de)>8: return None
      p+=dl[i]
    return [3-t for t in dl]
  def msg(o,f):
    if not o.srch: return 0,o.digits(f(0))
    for c in range(1<<24):
      o.tries+=1; d=o.digits(f(c))
      if d: return c,d
    raise Exception('refuse')
  def body(o): return o.kf*(o.s+o.a*o.n)+o.L*(o.v*o.s+o.eta*o.n)
  def hdr(o):
    if o.srch: return 48
    if o.form==3: return -(32+o.body())%16
    return 0
  def sign(o,m):
    R=o.h(z(o.K2+o.root+m,128),8<<44,32); J,ad=o.dig(R,o.root,m); k,tr=ad[0]; A=o.A(tr); out=b'';roots=b''
    for t in range(o.kf):
      b=t<<o.a; sk=o.secs(tr,o.W(6,0,k),b,b+(1<<o.a)); p=[o.fleaf(tr,k,b+j,x) for j,x in enumerate(sk)]
      out+=sk[J[t]]
      for j in range(1,o.a+1):
        out+=p[(J[t]>>(j-1))^1]; p=[o.C(A,o.W(3,0,k,j,(b>>j)+q),p[2*q],p[2*q+1]) for q in range(len(p)//2)]
      roots+=p[0]
    key=o.T(A,o.W(4,0,k),roots,o.b4)
    f=(lambda c:o.C(A,o.W(9,0,k,0,c),key)) if o.srch else (lambda c:key)
    cs=[]
    for l in range(o.L):
      k,tr=ad[l]; c,d=o.msg((lambda c:o.C(o.A(tr),o.W(9,l,k),f(0),j=16)) if o.form==4 else f); cs.append(c)
      out+=b''.join(z(o.run(l,tr,k,i,x,0,d[i]),o.s) for i,x in enumerate(o.secs(tr,o.W(5,l,k),0,o.v)))
      t=o.tree(l,tr); out+=b''.join(t[j][(k>>j)^1] for j in range(o.eta))
      f=(lambda l,tr,a,b:lambda c:o.top(l,tr,c,a,b))(l,tr,*t[-1])
    assert f(0)==o.root
    h=(b''.join(le(c,3) for c in cs)+bytes(9)) if o.srch else bytes(o.hdr())
    o.cs=cs
    return R+h+out
  def vf(o,vk,m,sig):
    o.P=vk[:32]; root=vk[-o.n:]
    if len(sig)!=32+o.hdr()+o.body(): return False
    R=sig[:32]; h=sig[32:32+o.hdr()]; pos=[32+o.hdr()]
    def tk(j): pos[0]+=j; return sig[pos[0]-j:pos[0]]
    cs=[LE(h[3*i:3*i+3]) for i in range(13)]+[0] if o.srch else [0]*(o.L+1)
    if any(h[39:] if o.srch else h): return False
    J,ad=o.dig(R,root,m); k,tr=ad[0];A=o.A(tr);roots=b''
    for t in range(o.kf):
      ix=t<<o.a|J[t]; x=o.fleaf(tr,k,ix,tk(o.s))
      for j in range(1,o.a+1):
        sb=tk(o.n); a,b=(sb,x) if (ix>>(j-1))&1 else (x,sb); x=o.C(A,o.W(3,0,k,j,ix>>j),a,b)
      roots+=x
    key=o.T(A,o.W(4,0,k),roots,o.b4); y=o.C(A,o.W(9,0,k,0,cs[0]),key) if o.srch else key
    for l in range(o.L):
      k,tr=ad[l]; d=o.digits(o.C(o.A(tr),o.W(9,l,k),y,j=16) if o.form==4 else y)
      if d is None: return False
      e=[o.run(l,tr,k,i,tk(o.s),d[i],3)[:o.n] for i in range(o.v)]
      x=o.leaf(l,tr,k,e)
      for j in range(1,o.eta+1):
        sb=tk(o.n); a,b=(sb,x) if (k>>(j-1))&1 else (x,sb)
        x=o.C(o.A(tr),o.W(2,l,0,j,k>>j),a,b) if j<o.eta else o.top(l,tr,cs[l+1],a,b)
      y=x
    return y==root
if __name__=='__main__':
  assert sp(b'abc',32,24)==hashlib.shake_256(b'abc').digest(32)
  sys.path.insert(0,'..'); import signer; n=0
  for i in range(36):
    nm=list(SETS)[i%9]; r=hashlib.shake_128(b'vector %d'%i).digest(128); K,m=r[:96],r[96:]; a=signer.S(nm); v=a.pub(K); g=a.sign(K,v,m)[0]
    o=S(nm); vk=o.gen(K); x=vk==v,o.sign(m)==g,o.vf(vk,m,g); n+=all(x); print(nm,len(g),'key, signature equal; accepted',*x,flush=True)
  print(n,'of 36')
