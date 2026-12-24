# Compares core.c with QEMU's Cortex-M4, which runs as a program (qemu-arm), on single instructions from random states.
#   python3 conformance.py [N]     every 16-bit encoding, and every first half of a 32-bit one with N or more second halves, alone and under IT
#   python3 conformance.py plants  shows that the comparison finds errors planted in a copy of the executor
import collections,os,random,re,shutil,struct,subprocess as sp,sys
HERE=os.path.dirname(os.path.abspath(__file__)); CODE,RAM,BKPT=0x08000800,0x20000000,0xbe00
WHY='reached stopped limit undefined unpredictable float memory alignment state call break sleep'.split()
SIGNALS=dict(undefined={4},state={4,7},memory={11},alignment={7},**{'break':{5}})
def build(folder=HERE,out='build'):
  os.makedirs(out,exist_ok=True)
  sp.check_call('gcc -O1 -I{0} {0}/stepper.c {0}/core.c -o {1}/stepper'.format(folder,out),shell=True); return out+'/stepper'
def reference():
  os.makedirs('build',exist_ok=True)
  sp.check_call('clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfpu=fpv4-sp-d16 -mfloat-abi=softfp -O1 -fomit-frame-pointer -ffreestanding -fno-builtin -c %s/stepper.c -o build/stepper.o && %s --image-base=0x7e550000 build/stepper.o -o build/stepper.arm'%(HERE,os.environ.get('LLD','ld.lld')),shell=True)
  return 'qemu-arm -cpu cortex-m4 build/stepper.arm'
def state(g,code):
  """Registers are addresses in RAM, small numbers, edge values or random words."""
  pick=lambda:g.choice((RAM+g.randrange(1024,3072),RAM+4*g.randrange(256,768),g.randrange(40),g.choice((0,0,1,32,33,0x7fff,0x8000,0x7fffffff,0x80000000,0xffffffff,CODE+33,RAM+4094)),g.getrandbits(32),g.getrandbits(32)))
  r=[pick() for _ in range(15)]; r[13]=RAM+2048
  return struct.pack('<17I',*r,g.getrandbits(32)&0xf80f0000,g.getrandbits(32)&0xf7c0009f)+g.randbytes(132)+struct.pack('<4H',*(code+[BKPT]*4)[:4])
def memory(seed):
  """RAM as stepper.c fills it."""
  x=seed|1; w=[]
  for _ in range(1024): x^=x<<13&0xffffffff; x^=x>>17; x^=x<<5&0xffffffff; w.append(x if x&0x7000 else 0x08000000+(x&0xfff))
  return struct.pack('<1024I',*w)
def digest(ram):
  h=0
  for x, in struct.iter_unpack('<I',ram): h=((h<<5|h>>27)*0x9e3779b1+x)&0xffffffff
  return h
def apart(code):
  """QEMU takes two encodings as calls to itself and one as a debugger's, and runs SETEND, LDREXD and STREXD, which ARMv7-M lacks.
  For a process it has no stack pointers, masks or CONTROL to read and write."""
  return {0xbeab,0xbabc,0xde01,0xb650,0xb658}&set(code) or any(a>>5==0xe8c0>>5 and b>>4&15==7 or a>>4 in(0xf38,0xf3e) and b>>15 and b&0xf8 for a,b in zip(code,code[1:]))
def pieces(g,n):
  nibble=lambda *often:g.choice((g.randrange(16),g.randrange(16),g.randrange(16),0,15)+often)
  for a in range(1<<16):
    for _ in range(2 if a<0xe800 else n*(1+20*(a>>8 in(0xe8,0xea,0xec,0xed,0xee,0xf3,0xf8,0xf9,0xfa,0xfb)))):   # more where many kinds share a first half
      second=nibble(*[8]*5*(a>>8==0xf3))<<12|nibble(*[10,11]*5*(a>>10==0xec00>>10))<<8|nibble()<<4|nibble()
      yield [0xbf08|g.randrange(15)<<4]*(g.randrange(4)==0)+[a,second][:1+(a>=0xe800)]
  rare=[(0xe8d0,0xf000,0xf,0x1f),(0xe8c0,0x0f40,0x1f,0xf01f),(0xeee1,0x0a10,0x10,0xf000),(0xf20f,0,0x4a0,0x7fff),(0xf380,0x8000,0xf,0xc07),(0xf3ef,0x8000,0,0xf07),(0xfb90,0xf0f0,0x2f,0xf0f),(0xfa00,0xf000,0x7f,0xf0f),(0x4080,BKPT,0x17f,0)]
  for a,b,free_a,free_b in rare*50*n:   # table branches, exclusive bytes and halfwords, FPSCR, ADR, the flags, divisions, shifts by a register
    yield [0xbf00]*g.randrange(2)+[a|g.getrandbits(16)&free_a,b|g.getrandbits(16)&free_b]
  for _ in range(200*n):
    yield [0xbf00|g.randrange(1,0xe0)]+[g.randrange(0x4400) for _ in range(3)]                      # longer IT blocks
    rn,k=g.randrange(13),g.randrange(256); yield [0xe850|rn,nibble()<<12|0xf00|k,0xe840|rn,nibble()<<12|nibble()<<8|k]   # LDREX, STREX
def run(command,cases):
  w=sp.run(command,shell=True,input=b''.join(cases),stdout=sp.PIPE,check=True).stdout; assert len(w)==208*len(cases),command
  return list(struct.iter_unpack('<52I',w))
def names(code):
  """LLVM's reading of the pieces of one instruction: the mnemonic, or '' if it finds the encoding invalid or unpredictable."""
  one=sorted({tuple(c) for c in code if len(c)==1+(c[0]>=0xe800) and c[0]>>8!=0xbf}); text=''.join('[%s]\n'%' '.join('%#x %#x'%(h&255,h>>8) for h in c) for c in one)
  w=sp.run('llvm-mc --disassemble -triple=thumbv7em -mcpu=cortex-m4 -show-encoding',shell=True,input=text,text=True,capture_output=True)
  warned={one[int(k)-1] for k in re.findall(r'<stdin>:(\d+):',w.stderr)}; rows=re.findall(r'\t([a-z0-9]+).*encoding: \[(.*)\]',w.stdout)
  read={struct.unpack('<%dH'%(e.count(',')//2+1),bytes(int(x,16) for x in e.split(','))):m for m,e in rows}
  return {c:'' if c in warned else read.get(c,'') for c in one}
def verdict(code,ours,theirs):
  why=WHY[ours[0]]; at=ours[16]-CODE in range(2*len(code))   # the run ended inside the piece
  if why=='float':   # QEMU runs it, and it is in the FPU's space of data processing
    a,b=code[(ours[16]-CODE)//2:][:2]; return why if theirs[0]!=4 and a>>8==0xee and not b&16 else 'DIFFERENT'
  if theirs[0] not in SIGNALS.get(why,()) or theirs[16]!=ours[16]: return 'DIFFERENT'
  if at and why in('memory','alignment'): return 'both trap'   # a refused access may leave part of its work done
  return 'DIFFERENT' if ours[1:]!=theirs[1:] else 'both trap' if at else 'same'
LEFT=('limit','sleep','call','unpredictable')   # not given to QEMU
def prepare(n):
  g=random.Random(1); code=[c for c in pieces(g,n) if not apart(c)]; cases=[state(g,c) for c in code]
  kind=[WHY[r[0]] for r in run(build(),cases)]; left=[(c,k) for c,k in zip(code,kind) if k in LEFT]; keep=[i for i,k in enumerate(kind) if k not in LEFT]
  code,cases=[code[i] for i in keep],[cases[i] for i in keep]; return code,cases,run(reference(),cases),left
def compare(stepper,code,cases,theirs): return [verdict(*x) for x in zip(code,run(stepper,cases),theirs)]
if __name__=='__main__':
  if sys.argv[1:]==['plants']:
    x=prepare(8)[:3]; found=0; plants=[l.rstrip('\n').split('\t') for l in open(HERE+'/plants.tsv')]; assert 'DIFFERENT' not in compare('build/stepper',*x)
    for name,old,new in plants:
      shutil.rmtree('build/plant',ignore_errors=True); os.makedirs('build/plant'); [shutil.copy(HERE+'/'+f,'build/plant') for f in('core.c','core.h','decode.h','stepper.c')]
      s=open(HERE+'/'+name).read(); assert s.count(old)==1,old; open('build/plant/'+name,'w').write(s.replace(old,new))
      k=compare(build('build/plant','build/plant'),*x).count('DIFFERENT'); found+=k>0; print(k,'differences:',old,'->',new)
    print(found,'of',len(plants),'planted errors found'); sys.exit(found<len(plants))
  code,cases,theirs,left=prepare(int(sys.argv[1]) if sys.argv[1:] else 30); v=compare('build/stepper',code,cases,theirs)
  tally=lambda z:', '.join('%s %d'%x for x in sorted(collections.Counter(z).items()))
  print(len(v),'cases compared:',tally(v)); print(len(left),'left out:',tally(k for _,k in left))
  name=names(code+[c for c,_ in left]); ran={name.get(tuple(c)) for c,x in zip(code,v) if x in('same','float')}-{None,''}; never=set(name.values())-ran-{''}
  print(len(ran),'mnemonics compared; never:',*sorted(never)); print('unpredictable here but not for LLVM:',tally(name[tuple(c)] for c,k in left if k=='unpredictable' and name.get(tuple(c))))
  bad=[' '.join('%04x'%h for h in c) for c,x in zip(code,v) if x=='DIFFERENT']; bad and print(*bad[:40],sep='\n'); sys.exit(bool(bad))
