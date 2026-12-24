# Cortex-M4 emulator with a cycle model. Needs clang, gcc, llvm-nm, llvm-objdump and an ARM-capable ld.lld (LLD, or on PATH).
# build(out, sources, flags) links an image; run(elf, input bytes) -> dict of marks, counts, output, flash, RAM, stack.
import struct,subprocess,bisect,glob,os,re,sys
HERE=os.path.dirname(os.path.abspath(__file__)); LLD=os.environ.get('LLD','ld.lld')
CC='clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft'
CFLAGS='-Os -fomit-frame-pointer -ffreestanding -fno-builtin -fno-strict-aliasing -ffunction-sections -w'
def sh(c): subprocess.check_call(c,shell=True)
def host(src,out,flags=''):
  """Compiles a C program with the executor, unless the result is newer than the sources."""
  if not os.path.exists(out) or os.path.getmtime(out)<max(map(os.path.getmtime,[src,*glob.glob(HERE+'/*.[ch]')])):
    os.makedirs(os.path.dirname(out),exist_ok=True); t='%s.%d'%(out,os.getpid())
    sh('gcc -O2 -w %s -I%s %s -o %s'%(flags,HERE,' '.join({src,HERE+'/core.c'}),t)); os.replace(t,out)
  return out
def build(out,sources,flags='',script=HERE+'/m4.ld'):
  os.makedirs(os.path.dirname(out) or '.',exist_ok=True); obj=['%s.%d.o'%(out,i) for i in range(len(sources))]
  for s,o in zip(sources,obj):  # -Wa, flags go to the .s files, all others to the C files
    a=s.endswith('.s'); sh('%s %s %s -c %s -o %s'%(CC,CFLAGS*(not a),' '.join(f for f in flags.split(' ') if f.startswith('-Wa,')==a),s,o))
  sh('%s --gc-sections -T %s %s -o %s'%(LLD,script,' '.join(obj),out)); return out
def image(elf):
  """Entry point, flat flash bytes and static RAM size."""
  d=open(elf,'rb').read(); ent,ph=struct.unpack_from('<II',d,24); fl=b''; ram=0
  for i in range(struct.unpack_from('<H',d,44)[0]):
    t,o,va,pa,fs,ms=struct.unpack_from('<6I',d,ph+32*i)
    if t==1 and va>>24==8: fl=fl.ljust(va-0x08000000,b'\0')+d[o:o+fs]
    if t==1 and va>>24==0x20: ram+=ms; assert not any(d[o:o+fs])
  return ent,fl,ram
def length(fl,pc):
  """Bytes of the instruction at pc in the flash image."""
  return 4 if fl[pc-0x08000000+1]>=0xe8 else 2
def listing(elf):
  """Address -> (mnemonic, operands)."""
  rows=re.findall(r'^ *([0-9a-f]+):[0-9a-f ]+\t(\S+)\t?([^@<\n]*)',subprocess.check_output(['llvm-objdump','-d','--mcpu=cortex-m4',elf],text=True),re.M)
  return {int(a,16):(m,o.strip()) for a,m,o in rows}
def run(elf,inp):
  ent,fl,ram=image(elf)
  b=elf+'.%d'%os.getpid(); open(b+'f','wb').write(fl); open(b+'i','wb').write(inp)
  o=subprocess.check_output([host(HERE+'/emulator.c','build/emulator'),b+'f',str(ent),b+'i',b+'o'],text=True).splitlines(); out=open(b+'o','rb').read()
  for x in 'fio': os.remove(b+x)
  sy=sorted((int(l.split()[0],16)&~1,l.split()[2]) for l in subprocess.check_output(['llvm-nm',elf],text=True).splitlines() if l.split()[1] in 'tT' and l.split()[2][0]!='$')
  r=dict(marks=[],insns=[],cnt=[],trace=[],waits=None,fn={},flash=len(fl),ram=ram,out=out)
  for l in o:
    w=l.split()
    if w[0]=='mark': r['marks'].append((int(w[1]),int(w[2]))); r['insns'].append((int(w[1]),int(w[3])))
    elif w[0]=='count': r['cnt'].append(int(w[1]))
    elif w[0]=='stack': r['stack']=int(w[1])
    elif w[0]=='b': s=sy[bisect.bisect(sy,(int(w[1]),'~'))-1][1]; r['fn'][s]=r['fn'].get(s,0)+int(w[2])
    elif w[0]=='trace': r['trace'].append((int(w[1]),w[2]))
    elif w[0]=='waits': r['waits']=(float(w[1]),float(w[2]))
    else: print(l)
  r['top']=sorted(((round(v/1e6,2),k) for k,v in r['fn'].items()),reverse=True)[:34]; return r
