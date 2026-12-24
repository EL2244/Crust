# Builds the prover for the host and for the device, and holds the reference signer.
import os,sys,ctypes,struct,subprocess as sp
HERE=os.path.dirname(os.path.abspath(__file__)); sys.path[:0]=[HERE,HERE+'/../../../shared/device-kit']
import kit,tables,prove
from Crypto.Hash import KMAC256
def folder(name):
  d=os.path.abspath('build/'+name); os.makedirs(d,exist_ok=True); open(d+'/tables.h','w').write(tables.header(name)); return d
class Host:
  def __init__(s,name,check=0,flags=''):
    d=folder(name); so='%s/row%d%s.so'%(d,check,'s'*bool(flags)); sp.check_call('gcc -O2 -shared -fPIC -fno-strict-aliasing -DCHECK=%d -I%s -I%s %s %s/row.c %s/host.c %s/shake.c -o %s'%(check,d,kit.KIT,flags,HERE,HERE,kit.KIT,so),shell=True); s.l=ctypes.CDLL(so)
  def sign(s,seed,msg,noise,image,aux,id=None): b=ctypes.create_string_buffer(1<<15); n=s.l.row_sign(b,seed+msg+noise+image,id,aux,len(aux)); return b.raw[:n]
  def calls(s,*q): c=ctypes.c_uint.in_dll(s.l,'row_calls'); c.value=0; s.sign(*q); return c.value
  def key(s,seed,id=None): b=ctypes.create_string_buffer(32); s.l.row_key(b,seed,id); return b.raw
  def kat(s): b=ctypes.create_string_buffer(32); assert s.l.row_kat(b)==0; return struct.unpack('<8I',b.raw)
def sources(name,check=0,flags=''):
  """Sources and flags that link the signer into a firmware."""
  d=folder(name); src=[HERE+'/row.c']+[kit.KIT+'/shake.c']*(name[:5]!='shake')
  if 'PORTABLE' not in flags:
    import kernels; open(d+'/kernels.s','w').write(kernels.text(name)); src.append(d+'/kernels.s'); flags+=' -DKERNELS'
  return src,'-I%s -DCHECK=%d -DKAT=%s %s'%(d,check,','.join(map(hex,Host(name,0,'-DKEY_PROOF'*('KEY_PROOF' in flags)).kat())),flags)
def device(name,check=0,flags='',tag=''): src,fl=sources(name,check,flags); return kit.bare('build/%s/row%d%s.elf'%(name,check,tag),src,fl)
kmac=lambda k,m:KMAC256.new(key=k,data=m,mac_len=64,custom=b'pq eo').digest()
def secret(seed,id=bytes(80)): return kmac(seed,bytes(8)+id)
def mask_key(name,seed,msg,noise,image,aux,id=bytes(80)):
  a=secret(seed,id); al,om,v,psi=(aux[i:i+32] for i in range(0,128,32)); return kmac(seed,struct.pack('<Q',1)+id+tables.select(name)[3]+image+noise+v+prove.blind(al,prove.keymap(a),v)+al+om+msg+psi)
def reference(name,seed,msg,noise,image,aux,id=bytes(80),log=None):
  """Sign of Section 3, on the reference prover."""
  fmt,prog,sh,cid=tables.select(name); a=secret(seed,id); al,om,v,psi=(aux[i:i+32] for i in range(0,128,32)); u=prove.blind(al,prove.keymap(a),v); k=mask_key(name,seed,msg,noise,image,aux,id)
  mask=(lambda i:prove.VK.K_(k,om+noise+image,5,0,i)) if v else lambda i:prove.VB.HH(5,0,i,k[:32],k[32:]+om)
  return u+prove.prove(fmt,prog,sh,cid,v+u,msg,psi,prove.inputs(a,al),mask,log)
def verify(name,msg,aux,reply):
  fmt,prog,sh,cid=tables.select(name); v,psi=aux[64:96],aux[96:128]
  return fmt.V.verify(prog,sh,v+reply[:32],msg,reply[32:],*([psi] if v else []),cid)
