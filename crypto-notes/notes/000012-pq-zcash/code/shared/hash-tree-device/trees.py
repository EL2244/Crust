# Builds the firmware of tree.c, runs the reference signers, and verifies with the Python package blake3.
import os,sys,struct,subprocess,functools,itertools
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,HERE+'/../device-kit']
import kit,kernels; from kit import em,request; from kernels import identifier; from blake3 import blake3
def build(s,passes,frame=(kit.KIT+'/bare.c',),extra='',name='bare',fpu=False):
  k=HERE
  if fpu:
    k='build/fpu'; name+='-fpu'
    if not os.path.exists(k): os.makedirs(k); kernels.write(k,True)
  return kit.link('build/%s%d-%d.elf'%(name,s,passes),[HERE+'/tree.c',k+'/kernels%d.s'%s,*frame],'-I%s -DSET=%d -DPASSES=%d -O2 -fno-unroll-loops -mllvm -ifcvt-limit=0 %s'%(k,s,passes,extra))
def ledger(s,chain):
  """Compiler flags for a ledger identifier other than the test one."""
  words=lambda b:'{%s}'%','.join(map(hex,struct.unpack('<8I',b))); f="'-DLEDGER_ID=%s'"%words(identifier(s//32,chain))
  return f+" '-DKNOWN_ANSWER=%s'"%words(em.run(build(s,2,extra=f+" -DSHOW_ANSWER '-DKNOWN_ANSWER={0}'",name='answer'),request(2,bytes(32)))['out'][:32])
TEST=b'test chain'.ljust(32)
def reference(s,seed,msg,chain=TEST):
  """Public key and signature from the page's C signer."""
  d=HERE+'/../../signing/'+{128:'stateless',192:'recursive'}[s]+'-hash-signer'; x='build/reference%d'%s
  if not os.path.exists(x): os.makedirs('build',exist_ok=True); subprocess.check_call(['gcc','-O2','-w',d+'/signer.c','-o',x+str(os.getpid())]); os.replace(x+str(os.getpid()),x)
  return tuple(bytes.fromhex(l) for l in subprocess.check_output([x,'vector',seed.hex(),msg.hex(),chain.hex()],text=True).split())

class Set:
  def __init__(S,s,chain=TEST):
    S.s,S.n=s,s//8; S.wide=s==192; S.id=identifier(s//32,chain)
    S.v,S.d,S.k,S.split,S.stride,S.h,S.bytes=(77,84,26,39,1024,[5,5,6]*4,29436) if S.wide else (64,71,23,59,512,[4]+[6]*5+[5]*6,16736)
    S.head=60 if S.wide else 64
  def H(S,P,first,ad,msg,out=None): return blake3(P+S.id+struct.pack('<QQ',first,ad)+msg).digest(out or S.n)
  def step(S,P,alpha,l,p,i,x): return S.H(P,alpha,1+16*l+(p<<14),x+(1<<i).to_bytes(16 if S.wide else 8,'little'))
  def delta(S,vk,msg,sig):
    P=sig[:32]
    if S.wide: return blake3(P+S.id+sig[32:40]+struct.pack('<I',8)+sig[56:60]+sig[40:56]+msg).digest(64)
    return S.H(P,0,8,sig[32:64]+vk+msg,32)
  def digits(S,P,alpha,l,M,c):
    y=S.H(P,alpha,4+16*l+(c<<32),M,24) if S.wide else S.H(P,alpha,4+16*l,M+struct.pack('<Q',c))
    y0,y1=struct.unpack_from('<QQ',y); a=[(y0>>i&1)+2*(y1>>i&1) for i in range(64)]
    if S.wide: z=int.from_bytes(y[16:19],'little'); a+=[(z>>i&1)+2*(z>>12+i&1) for i in range(12)]; a.append(S.d-sum(a))
    return a
  def layers(S,sig,I):
    """(l, alpha, counter, chain values, path) for the layers that sig holds in full, lowest first."""
    q=S.head+S.k*9*S.n
    for l in range(11,-1,-1):
      e=q+4+S.n*(S.v+S.h[l])
      if e>len(sig): return
      x=[sig[j:j+S.n] for j in range(q+4,e,S.n)]; yield l,I,int.from_bytes(sig[q:q+4],'little'),x[:S.v],x[S.v:]; I>>=S.h[l]; q=e
  def stream(S,key,first,ad,n): return blake3(struct.pack('<QQ48xQ',first,ad,1),key=key).digest(n)
  def chains(S,P,K1,l,al,n):
    """The first n chains of a one-time key, each as x_0 to x_3."""
    z=S.stream(K1,al,9+16*l,n*S.n); C=[[z[i*S.n:(i+1)*S.n]] for i in range(n)]
    for i,c in enumerate(C):
      for p in (2,1,0): c.insert(0,S.step(P,al,l,p,i,c[0]))
    return C
  def top(S,P,t,ad):
    """What a tree with leaves t hands upward: its root, or the pair below it."""
    j=0
    while len(t)>1+S.wide: j+=1; t=[S.H(P,*ad(j,c),t[2*c]+t[2*c+1]) for c in range(len(t)//2)]
    return b''.join(t)
  @functools.cache
  def honest(S,P,K1,l,al):
    """The digits that one-time key (l, al) signs."""
    if l<11:
      h=S.h[l+1]; ends=[[c[0] for c in S.chains(P,K1,l+1,al<<h|j,S.v)] for j in range(1<<h)]
      M=S.top(P,[S.leaf(P,al<<h|j,l+1,e) for j,e in enumerate(ends)],lambda j,c:((al<<h>>j)+c,3+16*(l+1)+(j<<14)))
    else:
      z=[S.stream(K1,al,10+(S.stride*i<<14),256*S.n) for i in range(S.k)]
      M=S.fors(P,al,[S.top(P,[S.H(P,al,5+(S.stride*i+j<<14),z[i][j*S.n:(j+1)*S.n]) for j in range(256)],lambda j,c:(al,6+16*j+(S.stride*i+c<<14))) for i in range(S.k)])
    for c in range(1<<24):
      a=S.digits(P,al,l,M,c); s=list(itertools.accumulate(a))
      if s[-1]==S.d and 0<=a[-1]<=3 and all(0<=i-min(max(S.v*(2*s[i]-1)//(2*S.d)-7,0),S.v-15)<15 for i in range(S.v) if a[i]): return a
  def leaf(S,P,al,l,e): return S.H(P,al,2+16*l+(1<<14),S.H(P,al,2+16*l,b''.join(e[:S.split]))+b''.join(e[S.split:]))
  def fors(S,P,I,t): return S.H(P,I,7,b''.join(t[:13]))+S.H(P,I,7+(1<<14),b''.join(t[13:])) if S.wide else S.H(P,I,7,b''.join(t))
  def verify(S,vk,msg,sig):
    if len(sig)!=S.bytes: return False
    P,n,D=sig[:32],S.n,S.delta(vk,msg,sig); I=int.from_bytes(D[:8],'little'); q=S.head; tops=[]
    if S.wide and int.from_bytes(D[34:36],'little')&0x7ff: return False
    for i in range(S.k):
      J=D[8+i]; x=S.H(P,I,5+(S.stride*i+J<<14),sig[q:q+n])
      for j in range(8):
        q+=n; pair=sig[q:q+n]+x if J>>j&1 else x+sig[q:q+n]; x=S.H(P,I,6+16*(j+1)+(S.stride*i+(J>>j+1)<<14),pair)
      q+=n; tops.append(pair if S.wide else x)
    M=S.fors(P,I,tops)
    for l,al,c,xs,path in S.layers(sig,I):
      a=S.digits(P,al,l,M,c)
      if sum(a)!=S.d or not 0<=a[-1]<=3: return False
      for i in range(S.v):
        for p in range(a[i]-1,-1,-1): xs[i]=S.step(P,al,l,p,i,xs[i])
      x=S.leaf(P,al,l,xs)
      for j,s in enumerate(path): pair=s+x if al>>j&1 else x+s; x=S.H(P,al>>j+1,3+16*l+(j+1<<14),pair)
      M=pair if S.wide else x
    return S.H(P,0,3+(S.h[0]<<14),pair,32)==vk

def latch(s,passes,extra=''): return build(s,passes,[HERE+'/latch.c'],extra,'latch')
def session(seed,requests):
  """The input of latch.c. A request is (pressed, message)."""
  return (struct.pack('<II',len(requests),0)+seed).ljust(64,b'\0')+b''.join(struct.pack('<I',0x5aa5c33c*p) for p,m in requests).ljust(64,b'\0')+b''.join(m for p,m in requests)

def expected(S,runs):
  """The mean over all messages, from (seed, message, signature, cycles): a line through the runs, read at the mean number of tries."""
  import numpy as np
  def tries(seed,msg,sig):
    t=[1,sum(c+1 for _,_,c,_,_ in S.layers(sig,0))]
    if S.wide:
      k2=blake3(struct.pack('<QQ16x',0,11)+S.id+struct.pack('<Q',1),key=seed).digest(64)[32:]; x=blake3(struct.pack('<QQ16x',0,12)+msg+struct.pack('<Q',1),key=k2)
      t.append(256*next(j for j in itertools.count() if x.digest(24,seek=64*j)==sig[32:56])+sig[56]+1)
    return t
  fit=np.linalg.lstsq(np.array([tries(*r[:3]) for r in runs],float),np.array([r[3] for r in runs]),rcond=None)[0]
  return fit@([1,12*2**10.6308,2**11] if S.wide else [1,12*2**10.4628])
def measure(s,count,procs=int(os.environ.get('PROCS',4))):
  """Prints the figures of the signer alone."""
  import random,statistics as st; from multiprocessing import Pool
  R=random.Random(s); V=[(R.randbytes(32),R.randbytes(32)) for _ in range(count)]; S=Set(s)
  with Pool(procs) as P:
    ref=P.starmap(reference,[(s,*v) for v in V]); print('reference signatures accepted by the Python verifier: %d of %d, %d bytes'%(sum(S.verify(k,v[1],g) for v,(k,g) in zip(V,ref)),count,S.bytes))
    for fpu in (False,True):
      for p in (2,3):
        e=build(s,p,fpu=fpu); r=P.starmap(em.run,[(e,request(1,*v)) for v in V]); c=[dict(x['marks'])[98]/1e6 for x in r]
        x0=expected(S,[(*v,g,y) for v,(k,g),y in zip(V,ref,c)])
        ok=sum(x['cnt']==[0,S.bytes] and x['out'][:S.bytes]==g for x,(k,g) in zip(r,ref)); os.environ['WS']='1'; w=em.run(e,request(1,*V[0]))['waits']; del os.environ['WS']
        print('%d passes%s: equal to the reference %d of %d; million cycles expected %.1f, mean %.1f, deviation %.1f, least %.1f, most %.1f; at 64 MHz %.1f s; slow flash times %.2f or %.2f; RAM %d bytes (stack %d); flash %d bytes'
          %(p,', FPU registers'*fpu,ok,count,x0,st.mean(c),st.stdev(c),min(c),max(c),x0/64,*w,r[0]['ram']+max(x['stack'] for x in r),max(x['stack'] for x in r),r[0]['flash']))
      k=[em.run(e,request(0,v[0])) for v in V[:8]]; a,b=(dict(em.run(e,request(m,*V[0]))['marks'])[98] for m in (2,1))
      print('public key: equal %d of 8, %.1f million cycles; known-answer test %.1f million'%(sum(x['out'][:32]==y[0] for x,y in zip(k,ref)),dict(k[0]['marks'])[98]/1e6,(a-b)/1e6))
  e=latch(s,3); (seed,m),(_,n)=V[:2]; g=[reference(s,seed,x)[1] for x in (m,n)]
  for press in ((1,0),(0,0),(0,1),(1,1)):
    r=em.run(e,session(seed,[(press[0],m),(press[1],n)])); want=b''.join(x*p for x,p in zip(g,press))
    print('with approval, two requests, presses %s: only the approved signatures are sent %s'%(press,r['out'][:65536]==want.ljust(65536,b'\0')))
