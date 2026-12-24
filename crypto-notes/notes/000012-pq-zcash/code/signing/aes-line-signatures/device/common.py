# Builds, the Rust reference, and the hash of Section A.
import os,sys,struct,random,subprocess as sp
D=os.path.dirname(os.path.abspath(__file__)); os.chdir(D); sys.path.insert(0,'../../../shared/device-kit')
from field import *; from field import em as emul; from kit import *; from faults import *; from blake3 import blake3
if not os.path.exists('build/rust/release/reference'): em.sh('cd reference && RUSTFLAGS="-C target-cpu=native" cargo build -q --release --target-dir ../build/rust')
def ref(lines): return sp.run(['build/rust/release/reference'],input='\n'.join(lines)+'\n',text=True,capture_output=True,check=True).stdout.splitlines()
def sign(z,L): return [tuple(map(bytes.fromhex,l.split())) for l in ref(['sign %d %s %s %s'%(z,s.hex(),m.hex(),r.hex()) for s,m,r in L])]
def verify(z,kap,m,sig): return ref(['verify %d %s %s %s'%(z,kap.hex(),m.hex(),sig.hex())])==['1']
W=lambda b:list(struct.unpack('<%dQ'%(len(b)//8),b[:len(b)//8*8])); B=lambda w:struct.pack('<%dQ'%len(w),*w)
def h(z,tau,e,i,f,w): w=B(list(w)+[0]*(12-len(w))); return W(blake3(w[32:],key=w[:32]).digest(32,seek=64*(13<<54|tau<<50|e<<46|i<<38|z<<36|f)))
def chain(z,tau,f,st,w):
  for i in range(0,len(w),8): st=h(z,tau,15,i//8,f,st+w[i:i+8])
  return st
gid=lambda z:h(z,10,15,0,0,[1,2,3,4,1,z,15,6|12<<8|5<<16|7<<24]); bid=lambda z:B([1,2,3,z])
def image(z=0,passes=5,plain=False,flags=''):
  kat=chain(z,0,0,gid(z),W(sign(z,[(bytes(32),)*3])[0][0]))[0]&0xffffffff
  return bare('build/line%d%d%s%s.elf'%(z,passes,'c'*plain,'f'*bool(flags)),['signer.c','plain.c' if plain else 'kernels.s'],'-DSET=%d -DPASSES=%d -DKAT=%d %s'%(z,passes,kat,flags))
req=lambda z,s,m,r,mode=1:request(mode,s,m,r,bid(z))
