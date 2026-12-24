# Builds the firmware, and drives it beside the Rust prover and verifier.
import os,sys,struct,subprocess as sp
HERE=os.path.dirname(os.path.abspath(__file__)); os.chdir(HERE); SH=HERE+'/../../../shared'; sys.path.insert(0,SH+'/device-kit')
from kit import *
from blake3 import blake3
import kernels
from reply import call,tweak,fixed,PAD
if not os.path.exists('build/kernels.s') or os.path.getmtime('build/kernels.s')<os.path.getmtime('kernels.py'): kernels.write()
REF=[os.environ.get('KEYED',SH+'/blake3-proof/target/release/one_call'),os.environ.get('STANDARD',SH+'/cell-prototype/target/release/one_call')]
SOURCES=['signer.c','build/kernels.s']
def flags(t,std=0,extra=''): return '-mllvm -ifcvt-limit=0 -Ibuild -DT=%d -DSTANDARD=%d %s'%(t,std,extra)
def firmware(t,std=0,extra='',name=''): return bare('build/fw%d%s%s.elf'%(t,'s'*std,name),SOURCES+[KIT+'/shake.c']*std,flags(t,std,extra))
def digest(elf,t,std=0):
  """The firmware digest, from the image alone."""
  end=[int(l.split()[0],16) for l in sp.check_output(['llvm-nm',elf],text=True).splitlines() if l.endswith(' etx')][0]-0x08000000; f=em.image(elf)[1][:end].ljust(end,b'\0')
  if std: return blake3(f,key=fixed(t,0,61)).digest()
  s=PAD
  for i in range(end//64): s=call(tweak(t,0,3,0,i),s,f[64*i:64*i+64])
  return call(tweak(t,0,3,1,0),s,struct.pack('<I',end).ljust(64,b'\0'))
def rust(std,lines): return [l.split() for l in sp.run([REF[std]],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()]
def sign(std,t,L): return [(bytes.fromhex(a),bytes.fromhex(p),int(n)) for a,p,n in rust(std,['sign %d '%t+' '.join(x.hex() for x in l) for l in L])]
def check(std,t,L): return [int(x[0]) for x in rust(std,['check %d '%t+' '.join(x.hex() for x in l) for l in L])]
def device(elf,seed,path,msg,rnd,mode=1): r=em.run(elf,request(mode,seed,msg,rnd,aux=path)); r['out']=r['out'][:r['cnt'][-1]]; return r
JOBS=int(os.environ.get('JOBS',4))
def many(elf,X):
  import multiprocessing as mp
  em.host(em.HERE+'/emulator.c','build/emulator')
  with mp.get_context('fork').Pool(JOBS) as p: return p.starmap(device,[(elf,*x) for x in X])
class Bench(faults.Target):
  """A build under the fault rig, with the addresses of the signer's variables. Phase 2 + n + 13 r is the part that follows PHASE(n) in run r."""
  def __init__(s,t,std,x,extra='',name='',**k):
    s.t,s.std,s.extra=t,std,extra; s.elf=firmware(t,std,extra,name); super().__init__(s.elf,request(1,x[0],x[2],x[3],aux=x[1]),procs=JOBS,**k); s.count={(p,a):n for p,a,n in s.sites}
  def at(s,*names):
    """Address and size of V.field or arena.field."""
    f=s.base+'.c'; ty=lambda n:('__typeof__(V)','V') if n[0]=='V' else ('struct arena','signer_work')
    open(f,'w').write('#include "../signer.c"\nconst u32 where[]={'+','.join('__builtin_offsetof(%s,%s),sizeof(((%s*)0)->%s)'%(ty(n)[0],n.split('.',1)[1],ty(n)[0],n.split('.',1)[1]) for n in names)+'};')
    a=sp.check_output('%s %s -I%s %s -S -o - %s'%(em.CC,em.CFLAGS,KIT,flags(s.t,s.std,s.extra),f),shell=True,text=True).split('\nwhere:')[1]; os.remove(f); v=[int(l.split()[1]) for l in a.splitlines() if '.long' in l][:2*len(names)]
    return [(s.sym[ty(n)[1]]+v[2*i],v[2*i+1]) for i,n in enumerate(names)]
  def code(s,fn):
    """(address, text) of the instructions of a function."""
    o=sp.check_output(['llvm-objdump','-d','--no-show-raw-insn','--disassemble-symbols='+fn,s.elf],text=True); return [(int(l.split(':')[0],16),l.split(':',1)[1].split()) for l in o.splitlines() if l.startswith(' 8')]
phase=lambda n,run:2+n+13*run
fresh=lambda seed,msg,rnd:(8,seed+msg+rnd)   # a patch of the request, for jobs that start at reset
