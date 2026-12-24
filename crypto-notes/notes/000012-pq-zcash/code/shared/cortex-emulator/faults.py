# Fault injection into an image built by emulator.py. A run forks from a clean run at the phase of its first fault (faults.c).
#   t = Target(elf, input)             clean run: t.clean, t.sites [(phase, pc, executions)], t.sym, t.fn(pc), t.asm(pc)
#   t.run([job(skip(phase, pc, nth)), job(reg(...), mem(...), patch=(offset, bytes), dump=True), ...]) -> one dict a job
# A result has status (0 exit, 2 trap, 3 time limit), hits, out (the bytes sent), cycles, first (cycle of the first byte sent), marks, cnt and, with dump, ram and regs (r0-r12, sp, lr, flags, s0-s31, FPSCR).
import os,struct,bisect,subprocess as sp
import emulator as em
XOR,CLEAR,SET=0,1,2
skip=lambda phase,pc,nth=1:(1,phase,pc,nth,0,0,0)                       # nth = 0: at every execution from this phase on
reg=lambda phase,pc,nth,r,mask,op=XOR:(2,phase,pc,nth,r,mask,op)         # r0-r12, 13 sp, 14 lr, 15 flags, before the instruction at pc
mem=lambda phase,pc,nth,addr,mask,op=XOR:(3,phase,pc,nth,addr,mask,op)   # one byte of RAM, before the instruction at pc
code=lambda phase,addr,mask,op=XOR:(4,phase,0,0,addr,mask,op)            # one byte of flash, from the start of the job
stuck=lambda phase,addr,mask,op=CLEAR:(5,phase,0,0,addr,mask,op)         # bits of one byte of RAM, at every read from this phase on
paint=lambda phase,pc,nth,word:(6,phase,pc,nth,0,word,0)                 # word into r1-r12, lr and s0-s31, and ones into the flags and FPSCR, before the instruction at pc
def job(*faults,patch=None,dump=False,phase=None):
  """Up to four faults; patch overwrites up to 256 bytes of the input when the job forks (phase=0 to fork at reset)."""
  return dict(f=faults,patch=patch or (0,b''),dump=dump,phase=min([f[1] for f in faults] or [0]) if phase is None else phase)
class Target:
  def __init__(s,elf,inp,slack=2,procs=os.cpu_count(),flash=None):
    """flash: the image bytes, if they were altered after linking. slack: time limit, in clean runs."""
    ent,fl,s.ram=em.image(elf); s.flash=fl=flash or fl; s.base=elf+'.f%d.%x'%(os.getpid(),id(s)); s.entry,s.procs,s.limit=ent,procs,1<<62
    for x,d in (('f',fl),('i',inp)): open(s.base+x,'wb').write(d)
    s.rig=em.host(em.HERE+'/faults.c','build/faults')
    sy=[l.split() for l in sp.check_output(['llvm-nm',elf],text=True).splitlines()]
    s.sym={n:int(a,16)&~(k in 'tT') for a,k,n in sy}; s.text=sorted((int(a,16)&~1,n) for a,k,n in sy if k in 'tT' and n[0]!='$')
    s.elf,s.listing=elf,None; (s.clean,),p=s.run([job(dump=True)],profile=True); s.limit=s.clean['cycles']*slack
    s.sites=[tuple(map(int,l.split())) for l in p.splitlines()]
  def fn(s,pc): return s.text[bisect.bisect(s.text,(pc,'~'))-1][1]
  def asm(s,pc): s.listing=s.listing or em.listing(s.elf); return s.listing[pc]
  def conditional(s):
    """The instructions inside the IT blocks that the clean run reaches."""
    inside=set()
    for a in {a for _,a,_ in s.sites}:
      m,hi=s.flash[a-0x08000000:][:2]
      if hi==0xbf and m&15:
        for _ in range(5-(m&-m).bit_length()): a+=em.length(s.flash,a); inside.add(a)
    return inside
  def run(s,jobs,profile=False):
    order=sorted(range(len(jobs)),key=lambda i:jobs[i]['phase']); n=min(s.procs,len(jobs)); ps=[]; res=[None]*len(jobs); text=''
    pack=lambda j:struct.pack('<4I',j['phase'],j['dump'],j['patch'][0],len(j['patch'][1]))+b''.join(struct.pack('<8I',*f,0) for f in j['f']).ljust(128,b'\0')+j['patch'][1].ljust(256,b'\0')
    for i in range(n):
      b=s.base; open(b+'j%d'%i,'wb').write(b''.join(pack(jobs[k]) for k in order[i::n]))
      ps.append(sp.Popen([s.rig,b+'f',str(s.entry),b+'i',b+'j%d'%i,b+'o%d'%i,str(s.limit)],stdout=sp.PIPE,text=True,env=dict(os.environ,**({'PROFILE':'1'} if profile else {}))))
    for i,p in enumerate(ps):
      text+=p.communicate()[0]; assert p.returncode==0,'the rig was stopped'; w=open(s.base+'o%d'%i,'rb').read(); q=0; os.remove(s.base+'o%d'%i); os.remove(s.base+'j%d'%i)
      while q<len(w):
        h=struct.unpack_from('<8I130Q32I',w,q); q+=1200; o=w[q:q+h[3]]; q+=h[3]; r=w[q:q+(h[6]<<18)]; q+=len(r); g=struct.unpack_from('<%dI'%(49*h[6]),w,q); q+=196*h[6]
        res[order[i+n*h[0]]]=dict(status=h[1],hits=h[2],out=o,cycles=h[8],first=h[9],marks=[h[10+2*k:12+2*k] for k in range(h[4])],cnt=list(h[138:138+h[5]]),ram=r,regs=g)
    res=[r or dict(status=9,hits=0,out=b'',cycles=0,first=0,marks=[],cnt=[],ram=b'',regs=()) for r in res]   # 9: the emulator itself died
    return (res,text) if profile else res
  def close(s):
    for x in 'fi': os.remove(s.base+x)
