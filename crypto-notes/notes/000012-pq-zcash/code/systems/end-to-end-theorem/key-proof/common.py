# Builds of the prover, for the device and for the host.
import os,sys,random,subprocess as sp
os.chdir(os.path.dirname(os.path.abspath(__file__))); sys.path.insert(0,'../../../shared/device-kit')
from kit import *; from faults import *; from verify import *
def secret(s,seed): return TurboSHAKE256.new(data=seed+ident(s),domain=RAND).read(128)
call=lambda m,tag:TurboSHAKE256.new(data=m+(tag<<51).to_bytes(7,'little'),domain=0x1f).read(64)   # one call of h in a relation
digest=lambda s,seed:call(secret(s,seed),TAG_KEY)
def image(s,flags=''): return bare('build/key%d%s.elf'%(s,''.join(filter(str.isalnum,flags))),['prover.c','kernels.s'],'-DSET=%d -DKAT=%d %s'%(s,num(digest(s,bytes(32))[:4]),flags))
def host(s,X,flags=''):
  e='build/host%d'%s+''.join(filter(str.isalnum,flags)); os.makedirs('build',exist_ok=True)
  if e not in _h: em.sh('gcc -O2 -w -fno-strict-aliasing -fno-builtin -DHOST_BUILD -DPASSES=1 -DKAT=0 -DSET=%d %s -I%s prover.c host.c -o %s'%(s,flags,KIT,e)); _h.add(e)
  return [bytes.fromhex(l) for l in sp.run([e],input='\n'.join(b''.join(x).hex() for x in X),text=True,capture_output=True,check=True).stdout.splitlines()]
_h=set(); inputs=lambda R:tuple(R.randbytes(n) for n in(32,32,32,32,64)); req=lambda x,mode=1:request(mode,*x)
