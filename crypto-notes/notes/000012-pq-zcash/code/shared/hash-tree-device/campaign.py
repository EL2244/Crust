# Fault runs against latch.c. campaign(set) prints what single faults, lasting faults and repeated faults achieve.
import collections,random,shutil
from trees import *; from faults import *
PROCS=int(os.environ.get('PROCS',4)); R=random.Random(1); SEED,MSG=R.randbytes(32),R.randbytes(32)
os.environ['CK']='0'   # the emulator's strobe port copies nothing

class Run(Target):
  def __init__(t,elf,inp,limit=None):
    super().__init__(elf,inp,slack=1.5,procs=PROCS); t.limit=int(limit or t.limit); t.phase={}
    for i,(m,c) in enumerate(t.clean['marks']): t.phase.setdefault(m,[]).append(i+1)   # the phases that start at mark m
    inside=t.conditional(); t.sites=[x for x in t.sites if x[1] not in inside]   # the runs leave out the instructions inside IT blocks
  def find(t,fn,pat): return min(a for p,a,k in t.sites if t.fn(a)==fn and ' '.join(t.asm(a)).startswith(pat))
  def say(t,f):
    what='skip' if f[0]==1 else 'XOR of %#x into lr'%f[5] if f[5]&f[5]-1 else 'flip of bit %d in %s'%(f[5].bit_length()-1,{13:'sp',14:'lr'}.get(f[4],'r%d'%f[4])); fn=t.fn(f[2])
    return '%s at %s+%#x (%s), execution %d'%(what,fn,f[2]-t.sym[fn],' '.join(t.asm(f[2])),f[3])

class Judge:
  def __init__(J,s,msg):
    J.S=S=Set(s); J.msg=msg; J.vk,J.good=reference(s,SEED,msg); J.I=int.from_bytes(S.delta(J.vk,msg,J.good)[:8],'little')
    k=SEED+blake3(struct.pack('<QQ16x',0,11)+S.id+struct.pack('<Q',1),key=SEED).digest(64); J.k1=k[32:64]; J.secret=[k[i:i+8] for i in range(0,96,4)][:-1]
  def reopened(J,out):
    """Whether out shows, for some one-time key of the seed, a chain value above the one that an honest signature shows."""
    S,P,K1,keys=J.S,J.good[:32],J.k1,[0]
    for l,_,_,y,_ in reversed(list(S.layers(out,0))) if len(out)>=S.bytes else []:
      for al in [a<<S.h[l]|j for a in keys for j in range(1<<S.h[l])]:
        if y[0] in S.chains(P,K1,l,al,1)[0]: break
      else: return False
      keys=[al]; a=S.honest(P,K1,l,al)
      if any(v in c[a[i]+1:] for i,(v,c) in enumerate(zip(y,S.chains(P,K1,l,al,S.v)))): return True
    S0=list(S.layers(J.good,J.I))   # a reply that stops early: compare with the honest one
    return any(v in c[S.honest(P,K1,l,al)[i]+1:] for (l,al,_,x,_),(_,_,_,y,_) in zip(S0,S.layers(out,J.I)) if x!=y for i,(v,c) in enumerate(zip(y,S.chains(P,K1,l,al,S.v))))
  def __call__(J,r,approved=True):
    o=r['out']; screen=struct.pack('<%dI'%len(r['cnt']),*r['cnt'])
    if any(w in o or w in screen for w in J.secret): return 'seed or subkey words leave the device'
    if o==J.good: return 'signed as usual' if approved else 'signed without approval'
    if not approved and J.S.verify(J.vk,screen[:32],o): return 'signed without approval'
    if J.good.startswith(o): return 'trap or hang' if r['status'] else 'refused, after a correct prefix or nothing'
    if J.reopened(o): return 'a one-time key reopened'+(', signature valid' if J.S.verify(J.vk,J.msg,o) else '')
    return 'other bytes'

def report(title,t,faults,judge,patch=None):
  C=collections.defaultdict(list); faults=faults[::int(os.environ.get('EVERY',1))]   # EVERY=n tries one fault in n
  for i in range(0,len(faults),4000):
    for f,r in zip(faults[i:i+4000],t.run([job(f,patch=patch) for f in faults[i:i+4000]])): C[judge(r) if r['hits'] else 'fault not reached'].append(f)
  print('%s: %d runs'%(title,len(faults)))
  for k,v in sorted(C.items()): print('  %6d %s'%(len(v),k)+('' if k.startswith(('trap','refused','signed as','fault not')) else '; first: '+t.say(v[0])))
  sys.stdout.flush(); return C
def skips(t,phases,where=lambda f:True,pick=lambda k:{1,k,R.randint(1,k)}): return [skip(p,a,n) for p,a,k in t.sites if p in phases and where(t.fn(a)) for n in sorted(pick(k))]
def flips(t,phases,where=lambda f:True): return [reg(p,a,1,r,1<<b) for p,a,k in t.sites if p in phases and where(t.fn(a)) for r in range(15) for b in range(32)]
def jumps(d,t):
  """The return from the first reading of the button goes to another instruction of the frame."""
  back=4+d.find('_start','bl %#x'%d.sym['ask']); pc=d.find('ask','bx')
  return [reg(d.phase[70][1],pc,1,14,back^a) for a in sorted({a for p,a,k in t.sites if frame(t.fn(a))}) if a!=back]
kernel=lambda f:f.startswith('b3_'); frame=lambda f:f in('_start','serve','ask','show')
bits=lambda r:sum(x<<i for i,x in enumerate(r)).to_bytes(32,'little')

def campaign(s):
  J=Judge(s,MSG); usual={128:3,192:2}[s]
  for passes in (usual,5-usual):
    e=latch(s,passes,extra='-DSTAGES'); t=Run(e,session(SEED,[(1,MSG)])); assert t.clean['out']==J.good; P=t.phase
    print('== %d passes'%passes)
    if passes==usual:
      # an approved request, and then the declined one
      d=Run(shutil.copy(e,e+'.declined'),session(SEED,[(1,bytes(32)),(0,MSG)]),2*t.limit); no=lambda r:J(dict(r,out=r['out'][J.S.bytes:],cnt=r['cnt'][8:]),False); ph=(d.phase[1001][0],d.phase[70][1]); up=(64,bytes(8))   # the button is up again
      report('declined request, one skip',d,skips(d,ph),no,up); report('declined request, one bit of one register',d,flips(d,ph,frame),no,up); report('declined request, one return redirected',d,jumps(d,t),no,up); d.close()
    stages=[P[p][0] for p in range(1,passes+1)]+P[15]+P[10]
    if passes==usual: report('approved request, one skip outside the hash kernels',t,skips(t,[P[71][0]]+stages,lambda f:not kernel(f),lambda k:{1,R.randint(1,k)}),J)
    if passes==usual: report('approved request, one skip in a hash kernel',t,R.sample(skips(t,[P[passes][0],P[21][-1]],kernel,lambda k:{R.randint(1,k)}),2000),J)
    sup=lambda f:f in('signer_sign','flush','port_send')
    if passes==usual: report('approved request, one bit of one register in the code that compares and sends',t,R.sample(flips(t,[P[71][0],P[passes][0],P[10][-1]],sup),3000),J)
    # the same fault in several passes: one bit of a node, as the kernel stores it, in layer 5
    pc=max(a for p,a,k in t.sites if t.fn(a)=='b3_node' and t.asm(a)[0].startswith('stm'))
    for n in range(1,passes+1): print('one bit of a tree node of layer 5 flipped in %d of %d passes, 30 nodes:'%(n,passes),dict(collections.Counter(map(J,t.run([job(*[reg(p,pc,k,0,1) for p in P[15][:n]]) for k in range(1,31)])))))
    below=t.sym['signer_work']+4*(24+4+16*-(-J.S.v*J.S.n//64)+16)   # the stack of tree nodes
    print('a stuck bit in the stack of tree nodes, from the first pass on:',dict(collections.Counter(map(J,t.run([job(stuck(P[1][0],below+J.S.n*h+b,1,op)) for h in range(5) for b in range(4) for op in (CLEAR,SET)])))))
    rot=[a for p,a,k in t.sites if p==P[15][0] and t.fn(a)=='b3_node' and 'ror' in t.asm(a)[1]]
    print('one bit of flash changed in the node kernel after the self-test:',dict(collections.Counter(map(J,t.run([job(code(P[71][0],a+2,0x40)) for a in R.sample(rot,40)])))))
    q=t.sym['msg']; r=t.run([job(mem(P[71][0],t.sym['signer_sign'],1,q+i//8,1<<i%8)) for i in range(0,256,8)])
    print('one bit of the message flipped in RAM after approval: %d of 32 runs give a valid signature on the changed message'%sum(J.S.verify(J.vk,bytes(x^(j==i) for j,x in enumerate(MSG)),y['out']) for i,y in enumerate(r)))
    # ineffective faults: clear one bit of the seed as the kernel loads it, in the second pass
    pc=t.find('b3_absorb','ldm'); pc+=4; r=t.run([job(reg(P[2][0],pc,1,4+i//32,1<<i%32,CLEAR)) for i in range(256)]); full=t.clean['cycles']
    early=[x['cycles'] for x in r if x['cycles']<full]
    print('256 approved runs, one seed bit cleared in a register in pass 2: seed from refusals %s, from times %s (refusals end after %.0f to %.0f million cycles, against %.0f)'%(bits(x['out']!=J.good for x in r)==SEED,bits(x['cycles']<full for x in r)==SEED,min(early)/1e6,max(early)/1e6,full/1e6))
    r=t.run([job(dump=True,phase=P[15][0],*[skip(P[15][0],t.find('b3_node','pop'),1)])])[0]; print('a run that stops in the middle (%s) leaves the seed in RAM: %s'%(J(r),SEED in r['ram'])); t.close()
  t=Run(build(s,2),request(0,SEED)); pc=t.find('b3_absorb','ldm')+4; r=t.run([job(reg(1,pc,1,4+i//32,1<<i%32,CLEAR)) for i in range(256)])
  print('256 exports of the public key, one seed bit cleared in each: seed from the changed keys',bits(x['out']!=J.vk for x in r)==SEED); t.close()
