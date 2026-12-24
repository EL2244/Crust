# the samplers of device.c, read from RAM before the first product, against reference.py, on test tables cut short so that escapes and overflow are common; run device.py first
import os,re,struct,sys,subprocess as sp
os.chdir(os.path.dirname(os.path.abspath(__file__)))
import reference as ref;sys.path.insert(0,'../../shared/cortex-emulator');from core import Core,SP
T0=dict(ref.TB);V={}
for l in open('bin/vectors.txt'):
    t=l.split()
    if t[0] in('dk','mu','ad','addr'):V.setdefault(t[0],bytes.fromhex(t[1]))
for cn,cw,mut in((25,255,0),(10,140,0),(8,120,0),(10,140,1)):
  s=open('bin/tables.h').read()
  for nm,v,c in(('N1',16,cn),('W1',2048,cw)):
    C=[T0[v][0][min(i,c)] for i in range(len(T0[v][0]))];ref.TB[v]=(C,T0[v][1]);s,n=re.subn(nm+r'(\[\d+\] AL)=\{[^}]*\}',lambda m:nm+m[1]+'={%s}'%','.join(map(str,C)),s);assert n,nm
  sp.check_call('mkdir -p bin/e && cp bin/id.h bin/dither.h bin/keccak_asm.h bin/e',shell=True);open('bin/e/tables.h','w').write(s);d=open('device.c').read();assert '*k+=e&(*k-16)>>31;' in d;open('bin/e/dev.c','w').write(d.replace('*k+=e&(*k-16)>>31;','') if mut else d)
  for full in(0,1):
    sp.check_call('clang -w --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft -fomit-frame-pointer -ffreestanding -fno-builtin -O2 -DFULL=%d -c bin/e/dev.c -o bin/e/o && ld.lld -T bin/m4.ld bin/e/o -o bin/e/elf && llvm-objcopy -O binary -j .text bin/e/elf bin/e/bin'%full,shell=True)
    sy={l[11:]:int(l[:8],16) for l in sp.check_output(['llvm-nm','bin/e/elf'],text=True).splitlines()}
    for m in(0,1):
      u=Core();u.map(0x08000000,65536,'rx',open('bin/e/bin','rb').read());u.map(0x20000000,65536,'rw');u.map(0x50000000,65536,'rw')
      u.map(0x60000000,65536,'r',V['mu']+V['ad']+V['addr'] if m else V['dk']+V['addr'][:16]);u.r[SP]=0x20009000;u.r[0]=m;assert u.run(sy['_start'],sy['mul']&~1)=='reached'
      r=struct.unpack('<1024b1280i',u.read(sy['G'],6144));a=V['addr']
      if m:G=ref.O8(b'Gc',V['mu']+V['ad']+a[:48]+ref.O(b'Hb',a[48:],32),25344);x,y,l=G[:4480],G[4480:],1280
      else:x,y,l=ref.O8(b'S',V['dk'],4480),ref.O8(b'E',V['dk']+a[:48],16768),1024
      e=ref.wide(l,y);ok=list(r[:1024+l])==sum(ref.ent(ref.chi(16,1024,x)),[])+sum(ref.ent(e[:1024]),[])+e[1024:]
      print('control' if mut else 'test','FULL',full,'Enc' if m else 'Addr','escapes',sum(z>>1>=ref.TB[16][0][-1] for z in ref.u32(x[:4096])),sum(z>>1>=ref.TB[2048][0][-1] for z in ref.u32(y[:16*l])),'equal',ok);assert ok!=mut
