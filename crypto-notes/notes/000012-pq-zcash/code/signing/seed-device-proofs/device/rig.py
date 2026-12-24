# Builds the firmware, and drives it beside the reference prover and verifier.
import os,sys,struct,subprocess as sp
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); sys.path.insert(0,HERE+'/../../../shared/device-kit')
from kit import *
from blake3 import blake3
import kernels
if not all(os.path.exists(o) and os.path.getmtime(o)>=os.path.getmtime(g) for o in ('build/kernels.s','build/tables.h') for g in (kernels.__file__,kernels.K.__file__)): kernels.write()
BIN=os.environ.get('BIN',HERE+'/../host/target/release'); SOURCES=['signer.c','build/kernels.s']
flags=lambda t,extra='':'-Os -Ibuild -DT=%d %s'%(t,extra)
def firmware(t,extra='',name=''): return bare('build/fw%d%s.elf'%(t,name),SOURCES,flags(t,extra))
def image(elf):
  end=[int(l.split()[0],16) for l in sp.check_output(['llvm-nm',elf],text=True).splitlines() if l.endswith(' etx')][0]-0x08000000; return em.image(elf)[1][:end].ljust(end,b'\0')
def call(cls,kind,i,key,block,n=32): return blake3(block.ljust(64,b'\0'),key=key).digest(n,seek=64*((11<<22|45<<12|cls<<9|kind<<6)<<32|i))
def chain(kind,base,f):
  s=bytes(32)
  for i in range(len(f)//64): s=call(1,kind,base+i,s,f[64*i:64*i+64])
  return s
digest=lambda f:chain(6,0,f)   # the build identifier, from the image alone
keys=lambda seed,net,acct:b''.join(call(4,0,i,seed,struct.pack('<II',net,acct),64) for i in (0,1))
dom=lambda d,x:blake3(x,key=blake3(b'',derive_key_context='pq shielded test'+d).digest()).digest()
class Case:
  """A random request, with the sighash and the names of the notes that the device should derive from it."""
  def __init__(s,R,n=2,k=2):
    s.seed,s.net,s.acct,theta=R.randbytes(32),R.randrange(3),R.randrange(9),R.randbytes(32); s.keys=y=keys(s.seed,s.net,s.acct); ak=call(0,0,0,y[:32],y[32:96]); notes=[R.randbytes(160) for i in range(n)]
    l=[dom('leaf',call(1,3,0,x[32:64],call(1,0,0,x[:32],ak)+x[64:72])+x[72:]) for x in notes]; e=call(1,4,255<<k&255,theta,b''.join(l))
    for j in reversed(range(k)): e=dom('lad',struct.pack('<Q',j)+e)
    d=e+R.randbytes(224); s.msg=chain(4,256,d); s.rho=notes[0][32:64]+l[0]+notes[-1][32:64]+l[-1]; s.aux=struct.pack('<4I',s.net,s.acct,k,n)+theta+notes[0]+notes[-1]+d
  def request(s,rnd): return request(1,s.seed,noise=rnd,aux=s.aux)
def reference(t,c,beta,rnd): return bytes.fromhex(sp.check_output([BIN+'/reply',str(t),c.seed.hex(),str(c.net),str(c.acct),c.msg.hex(),c.rho[:64].hex(),c.rho[64:].hex(),beta.hex(),rnd.hex()],text=True))
def check(t,replies):
  names=['build/r%d.%d'%(os.getpid(),i) for i in range(len(replies))]
  for n,r in zip(names,replies): open(n,'wb').write(r)
  o=sp.check_output([BIN+'/reply','check',str(t)]+names,text=True).split() if names else []
  for n in names: os.remove(n)
  assert len(o)==len(names); return [int(x) for x in o]
def device(elf,q): r=em.run(elf,q); r['out']=r['out'][:r['cnt'][-1]]; return r
