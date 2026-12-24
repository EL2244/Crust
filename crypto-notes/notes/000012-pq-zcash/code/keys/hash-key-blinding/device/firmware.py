# The prover inside the wallet shell: the whole firmware, from reset until it switches off.
import sys,struct,hashlib,build as b
sys.path.insert(0,b.HERE+'/../../../shared/device-shell')
import shell
class Wallet:
  def __init__(s,name,check=0,flags='',ram=16384,seed=bytes(range(32)),tag='',lane=shell.LANE_IN_WORK):
    s.name=name; s.cid=b.tables.select(name)[3]; src,fl=b.sources(name,check,'-DKEY_PROOF=%s %s %s'%(shell.cw(s.cid),'-DKEY_CHAIN -DROWS=2'*(name[:5]=='shake'),flags)); own=shell.SHELL
    if name[:5]=='shake': shell.SHELL=[f for f in own if not f.endswith('shake.c')]   # row.c includes it
    s.elf=shell.build('build/%s/wallet%d%s.elf'%(name,check,tag),src,fl,lane,ram); shell.SHELL=own; s.dev=shell.Device(s.elf,seed); s.seed=seed
  def payment(s,n):
    """Request, and what the verifier needs: message and aux as in build.verify."""
    w=shell.w; al,om,psi=(hashlib.sha256(b'%d %d'%(n,i)).digest() for i in range(3)); p=w.default_payment(s.dev.acct,n,b'',s.cid+al+om)
    if s.name[:5]!='shake': return p.request(),p.msg(),w.H(1073,al,p.cells[0],0,1)+om
    cmp=lambda v,m:b.prove.cc.b3c(struct.unpack('<8I',v),struct.unpack('<16I',m),64,0); rel=b.prove.relation
    v=cmp(cmp(struct.pack('<8I',*rel.cv0(202)),p.cells[0]+bytes(32)),bytes(32)+p.cells[-1]); p.aux=v+psi
    return p.request(),hashlib.sha3_256(rel.pre(204)+v+p.txid()).digest(),al+om+v+psi
  def sign(s,n,noise=b'\1'*32): q,msg,aux=s.payment(n); r=shell.run(s.elf,q,s.seed,noise=noise); r['ok']=r['code']==0 and b.verify(s.name,msg,aux,r['reply']); return r
