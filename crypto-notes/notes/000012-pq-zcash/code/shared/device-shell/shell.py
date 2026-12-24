# Builds the shell around a signer and runs requests.
#   elf = build(out, signer sources, flags, lane=..., ram=...)     run(elf, request, seed) -> cycles, memory, screen, reply     batch(elf, [(request, seed)]) -> [(code, screen, reply)]
import os,sys,struct,hashlib,shlex,subprocess as sp
HERE=os.path.dirname(os.path.abspath(__file__)); KIT=HERE+'/../device-kit'; sys.path[:0]=[HERE,KIT]
import kit; from kit import em,faults; from blake3 import blake3
import wallet as w
SHELL=[HERE+'/'+f for f in 'main.c board.c request.c hash.c account.c bundle.c requests.c lane.c screen.c'.split()]+[KIT+'/'+f for f in ('mlkem.c','shake.c','blake3.s','sha256.s')]
TOY,LANE_TOY=[HERE+'/signer_toy.c'],([HERE+'/lane_toy.c'],'')
cw=lambda b:','.join(hex(x) for x in struct.unpack('<8I',b))
SLH=HERE+'/../slh-signer'
LANE_SLH=([SLH+'/slh.c',KIT+'/sha2.c'],'-O2 -DLANE -DPASSES=2 -DN=16 -DFULL=66 -DLAYERS=22 -DA=6 -DTREES=33 -DSHAKE=0 -I'+SLH)
LANE_IN_WORK=(LANE_SLH[0],LANE_SLH[1]+' -DLANE_AT=0')   # for a signer_work of at least 2.6 kB
SWITCHES='SIGNER_TESTS SIGNER_ACCOUNT KEY_PROOF KEY_CHAIN ROWS MEASURE TRUST_REREAD STACK_IN_WORK TWICE B3_MAXD'.split()
def build(out,signer=TOY,flags='',lane=LANE_TOY,ram=16384,after=None,shell='',first=()):
  """flags go to the signer's sources, and the shell's own switches among them to the shell too; shell: more flags for the shell. lane: sources and flags of the transparent signer.
  ram: bytes of RAM, the stack included. after(elf): the signer's own step after linking. first: sources whose code comes first in flash, up to the symbol _se. A source that is linked already is left out."""
  kat=hashlib.shake_256(w.T(216,w.H(0,w.Z))).digest(32); os.makedirs(os.path.dirname(out) or '.',exist_ok=True); ld=out+'.ld'
  base='-I%s -I%s -I%s -DCHAIN_WORDS=%s -DKAT_WORDS=%s '%(HERE,KIT,em.HERE,cw(w.CHAINID),cw(kat)); fl=shlex.split(flags); obj=[]; lead=[]; seen={KIT+'/device.c',KIT+'/bare.c'}
  seen=set(map(os.path.realpath,seen)); mine=[x for x in fl if x[2:].split('=')[0] in SWITCHES]+shlex.split(shell)
  for src,f in((SHELL,mine),(signer,fl),(lane[0],shlex.split(lane[1]))):
    for s in map(os.path.realpath,src):
      if s in seen and not(s.endswith('slh.c') and src is lane[0]): continue
      seen.add(s); a=s.endswith('.s'); obj.append('%s.%d.o'%(out,len(obj))); lead+=[obj[-1]]*(s in map(os.path.realpath,first))
      em.sh('%s %s %s -c %s -o %s'%(em.CC,'' if a else em.CFLAGS+' '+base,shlex.join(x for x in f if x.startswith('-Wa,')==a),s,obj[-1]))
  t=open(HERE+'/shell.ld').read(); assert 'RAM_BYTES' in t and '_se =' in t
  open(ld,'w').write(t.replace('RAM_BYTES',str(ram)).replace('_se =',''.join('*%s(.text* .rodata*) '%os.path.basename(o) for o in lead)+'. = ALIGN(64); _se ='))
  em.sh('%s --gc-sections -T %s %s -o %s'%(em.LLD,ld,' '.join(obj),out)); [os.remove(o) for o in obj]
  if after: after(out)
  sy=symbols(out); fl=em.image(out)[1]; d=bytearray(open(out,'rb').read()); at=d.find(fl[:256])+sy['image_digest']-0x08000000
  d[at:at+32]=blake3(fl[:sy['etx']-0x08000000]).digest(); open(out,'wb').write(d); return out
def symbols(elf): return {l.split()[2]:int(l.split()[0],16) for l in sp.check_output(['llvm-nm',elf],text=True).splitlines() if len(l.split())==3}
def board(req,seed,presses=3,noise=b'\1'*32): return seed+noise+struct.pack('<II',len(req),presses)
def image(req,seed,presses=3,noise=b'\1'*32): return req.ljust(0xff00,b'\0')+board(req,seed,presses,noise)   # the emulator's input
def split(cnt,out): code,shown,n,k=cnt[-4:]; a=n+3&~3; return code,(out[:n] if shown else None),out[a:a+k]
def run(elf,req,seed,presses=3,noise=b'\1'*32):
  r=em.run(elf,image(req,seed,presses,noise)); r['code'],r['screen'],r['reply']=split(r['cnt'],r['out']); r['at']=dict(r['marks']); return r
def batch(elf,jobs,procs=4,presses=3):
  ent,fl,_=em.image(elf); exe=em.host(HERE+'/batch.c','build/batch'); b=elf+'.b%d'%os.getpid(); open(b,'wb').write(fl); n=max(1,min(procs,len(jobs))); res=[None]*len(jobs)
  for i in range(n): open(b+'i%d'%i,'wb').write(b''.join(struct.pack('<I',len(q[:0xff00]))+q[:0xff00]+board(q,s,presses) for q,s in jobs[i::n]))
  for i,p in enumerate([sp.Popen([exe,b,str(ent),b+'i%d'%i,b+'o%d'%i]) for i in range(n)]):
    p.wait(); d=open(b+'o%d'%i,'rb').read(); a=0; os.remove(b+'i%d'%i); os.remove(b+'o%d'%i)
    for k in range(i,len(jobs),n):
      c,sh,x,y=struct.unpack_from('<4I',d,a); a+=16; res[k]=(c,d[a:a+x] if sh else None,d[a+x:a+x+y]); a+=x+y
  os.remove(b); return res
def restore(elf,seed):
  """Cycles to serve a host that holds nothing: each of the eight single accounts is enrolled and its viewing key exported."""
  t=0
  for i in range(8): a=run(elf,w.ask_single(i),seed); b=run(elf,w.ask(5,a['reply']),seed); assert a['code']==b['code']==0; t+=a['at'][99]+b['at'][99]
  return t
class Device:
  """A device with an enrolled single account, and the host that holds its card and viewing key."""
  def __init__(s,elf,seed,i=0):
    s.elf,s.seed=elf,seed; c,_,card=batch(elf,[(w.ask_single(i),seed)])[0]; assert c==0,c
    c,_,v=batch(elf,[(w.ask(5,card),seed)])[0]; assert c==0,c
    s.acct=w.Account(card,v[:32],v[32:64]); s.key,s.tk,s.lane_key=card[109:141],v[64:96],v[96:128]
  def payment(s,n=0,aux=b'',proof=None):
    """The n-th default payment (two inputs, one payee, change): request and message."""
    p=w.default_payment(s.acct,n,aux,proof); return p.request(),p.msg()
