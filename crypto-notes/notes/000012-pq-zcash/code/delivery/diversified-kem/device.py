# runs device.c on the emulator of shared/cortex-emulator (no wait states, MLA 1 cycle) against bin/vectors.txt; needs clang, ld.lld
import subprocess as sp,collections,bisect,os,sys
os.chdir(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0,'../../shared/cortex-emulator');import emulator as em;from core import Core,SP,LR
open('bin/m4.ld','w').write('ENTRY(_start)\nSECTIONS{. = 0x08000000;.text : {*(.text*) *(.rodata*)} . = 0x20000000;.bss (NOLOAD) : {*(.bss*) *(COMMON) _bend = .;} /DISCARD/ : {*(.ARM.exidx*)}}')
V=collections.defaultdict(list)
for l in open('bin/vectors.txt'):
    t=l.split()
    if t[0] in('dk','mu','ad','addr','c','K'):V[t[0]].append(bytes.fromhex(t[1]))
for full in(0,1):
    sp.check_call('clang -w --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft -fomit-frame-pointer -ffreestanding -fno-builtin -O2 -Ibin -DFULL=%d -c device.c -o bin/dev.o && ld.lld -T bin/m4.ld bin/dev.o -o bin/dev.elf && llvm-objcopy -O binary -j .text bin/dev.elf bin/dev.bin'%full,shell=True)
    tx=open('bin/dev.bin','rb').read();sy={l[11:]:int(l[:8],16) for l in sp.check_output(['llvm-nm','bin/dev.elf'],text=True).splitlines()};fs=sorted((a,n) for n,a in sy.items() if n[0]!='$');asm=em.listing('bin/dev.elf')
    for m in(0,1):
      res=set()
      for n in(0,2):
        u=Core();u.map(0x08000000,65536,'rx',tx);u.count(0x08000000);u.map(0x20000000,65536,'rw');u.map(0x50000000,65536,'rw');u.write(0x20008000,b'\xa5'*4096)
        u.map(0x60000000,65536,'r',V['mu'][n]+V['ad'][n]+V['addr'][n] if m else V['dk'][n]+V['addr'][n][:16])
        u.r[SP]=0x20009000;u.r[0]=m;u.r[LR]=0x0800fff9;assert u.run(sy['_start'],0x0800fff8)=='reached';c=collections.Counter();ml=0
        for a,(k,q) in u.counts(0x08000000).items():c[fs[bisect.bisect(fs,(a+1,'~'))-1][1]]+=q;ml+=k*(asm[a][0]=='mla')
        ok=u.read(0x50000000,1616 if m else 1584)==(V['c'][n]+V['K'][n] if m else V['addr'][n]);assert ok;res.add((ok,u.cycles))
      print('FULL',full,'Enc+K' if m else 'Key+Addr','(bytes equal, cycles)',sorted(res),'mla',ml,'RAM',sy['_bend']-0x20000000,'+ stack',len(u.read(0x20008000,4096).lstrip(b'\xa5')),'flash',len(tx),' '.join('%s %.2f'%(k,v/1e6) for k,v in c.most_common(9)))
