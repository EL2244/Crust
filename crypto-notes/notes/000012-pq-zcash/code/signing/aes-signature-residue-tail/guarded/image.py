# image.py DIR [flags] : five separately compiled texts and the supervisor table > DIR/img.elf .bin .json; env LLD = ARM-capable ld.lld
# flags: -DVEC build id from the host, -DFIXC=1 fixed coins; controls -DNOWAIT -DNOCMP -DONETEXT -DNODIV -DNOPEND -DNOW1 -DBRK=n
import sys,os,json,struct,subprocess as sp,re
fl=' '.join(sys.argv[2:]);O=sys.argv[1];os.makedirs(O,exist_ok=True)
T='clang --target=thumbv7em-none-eabi -mcpu=cortex-m4 -mfloat-abi=soft';LD=os.environ.get('LLD','ld.lld')
def sh(c):assert not os.system(c)
R=0x20000000;SC=0x1000;END=0x5000;df='';same='NODIV' in fl
for x,o in enumerate(('-Os','-Os','-O2 -fno-unroll-loops -fno-inline-functions','-Oz','-Oz')):
  if same:o='-Os'
  sh(('%s -c build/kernels.s -o %s/k.o && %s -c wipe.s -o %s/w.o && %s %s -fomit-frame-pointer -ffreestanding -fno-builtin -fno-strict-aliasing -ffunction-sections -fdata-sections -fno-jump-tables -w -munaligned-access -Wno-incompatible-pointer-types -DTX=%d %s -I. -c rows.c -o %s/c.o && %s -r %s/c.o %s/k.o %s/w.o -o %s/t%d.o && llvm-objcopy --prefix-symbols=t%d_ %s/t%d.o')%(T,O,T,O,T,o,x,fl,O,LD,O,O,O,O,x,x,O,x))
  df+=' --defsym=t%d_S_=%d'%(x,R+(0x2000 if x>3 else 0x4240 if x==2 else 0x4430))
  df+=' --defsym=t%d_RG=RG'%x
def reg(n,b=0,lg=0,ap=0,sub=None,x=0):
  if not lg:return [16|n,0]
  assert b%(1<<lg)==0;d=0 if sub is None else 255^sum(1<<i for i in sub);return [b|16|n,(not x)<<28|ap<<24|(b>>30<1)<<17|d<<8|lg-1<<1|1]
RW,RO,NO=3,6,0;F=0x08000000;DV=0x40000000;TXR=[(F,14,range(3,8)),(F,16,range(2,8)),(F+0x10000,16,range(6)),(F+0x20000,16,range(6)),(F+0x20000,16,(6,))];TA=[0x1a00,0x4000,0x10000,0x20000,0x2c000];TE=[0x4000,0x10000,0x1c000,0x2c000,0x2e000]
K=dict(X=0,A=0x180,S=0x200,D=0x2c0,P=0x300,I=0x380,T=0x400,M=0x580,J=0x700,PK=0x780,OK=0x7a0,V1=0x7c0,V2=0x7e0,BM=0x800,PS=END-1536,BO=SC,BOE=0x2800,END=END)
m=lambda o,lg,sub=None:(R+o,lg,RW,sub);dev=lambda *s:(DV,8,RW,s);PS=END;LS=END-1536;ST=lambda x:END-768 if x>3 else LS-(0 if same else 40*(x-1))
BD=json.load(open(os.environ.get('BD','bounds.json')))
if same:BD.update(Ia=4400000)
W=1000000;T2=40000;BJ=14801*1250+BD.get('J0',50000);rows=[]
def row(n,sec,x,fn,r3=None,r4=None,a=(0,0),sp=None,cond=None,ram=1,kept=1,fw=0):
  g=reg(0,DV,5,RW if fw else RO)+(reg(1,R,15,RW,range(5)) if ram else reg(1))+(reg(2,R,14,RO,range(5)) if kept==2 else reg(2,R,12,RO,range(8)) if kept else reg(2))+(reg(3,*r3) if r3 else reg(3))+(reg(4,*r4) if r4 else reg(4))+(reg(5) if sec or not kept else reg(5,R+0x200,8,NO,range(6)))+reg(6,TXR[x][0],TXR[x][1],RO,TXR[x][2],1)+reg(7,F,9,RO,None,1)
  b=BJ if n[0]=='J' else 24000 if n=='Noise' else 0 if n in('Load','Out','End','Draw','Rest') else 2*W if n=='Pa' else T2-2000 if n=='W1' else BD.get(n,40000000);rows.append(dict(name=n,secret=sec,text=x,fn='t%d_%s'%(x,fn),g=g,a=a,sp=R+(sp or(ST(x) if x else PS))-32,bound=b,cond=cond))
sw=lambda n,lo,x=1:row(n,1,x,'wipe',a=(R+lo,R+END),kept=1+(lo>SC));x2,x3=(1,1) if 'ONETEXT' in fl else (2,3)
row('W1',1,1,'wipe',a=(R,R+END),kept=0);row('W2',0,4,'wipe2',None,dev(1),(R+END,0 if 'NOW1' in fl else T2),kept=0,fw=1)
im=dev(2) if 'VEC' in fl else (F,18,RO,None);row('Ia',0,0,'image',m(0x380,6),im,(R+0x380,0));row('Ib',0,4,'image',m(0x3c0,6),im,(R+0x3c0,0))
row('Load',0,0,'load',m(0,9,range(6)),dev(2))
row('Draw',0,0,'draw',m(0x2c0,6),dev(1,3))
row('Td',0,4,'stamp',m(0xda0,5),dev(1),(R+0xda0,0));row('Pa',0,0,'press',m(0x300,6),dev(1,4),(R+0x300,W));row('Pb',0,4,'press',m(0x340,6),dev(4),(R+0x340,0));row('Noise',0,0,'noise',m(0x180,7),dev(1,5),(20000,0))
for i in range(3):row('F%d'%i,1,i+1,'fetch',m(0x200+64*i,6),(0x0FD55000,5,RO),(R+0x200+64*i,0),SC+0xaa0*(i+1))
row('TA',1,1,'lanet',m(0x400,7),None,(R+0x400,0));row('TB',1,x2,'lanet',m(0x480,7),None,(R+0x480,0));sw('sT',SC);row('KT',0,0,'kt',m(0x480,7));row('TC',1,x3,'lanet',m(0x500,7),None,(R+0x500,0),cond=(R+0x4fc,1))
row('MA',1,1,'lanem',m(0x580,7),None,(R+0x580,0));row('MB',1,x2,'lanem',None,m(0x800,11),(0,1));sw('sM',SC);row('KM',0,0,'km',m(0x600,7));row('MC',1,x3,'lanem',m(0x680,7),m(0x800,11),(R+0x680,1),cond=(R+0x67c,2));sw('sMC',SC,2)
row('V1',0,0,'march',m(0x7c0,5),None,(R+SC,R+LS),0x7e0)
sb=lambda n:sum(q['bound']+400 for q in rows[[q['name'] for q in rows].index(n)+1:]);T1=sb('Pa')+BD.get('Pa',20000)+4000;NW='NOWAIT' not in fl;row('Rest',0,0,'rest',None,dev(1),(T1*NW,0));row('Ja',0,0,'find',m(0x700,6),None,(R+0x700,0));row('Jb',0,4,'find',m(0x740,6),None,(R+0x740,0));row('Tj',0,0,'stamp',m(0x780,5),dev(1),(R+0x780,0))
row('O',1,1,'lopen');sw('sO',K['BOE']);row('KO',0,0,'ko',m(0x7a0,5),kept=2);row('OC',1,x3,'lopen',cond=(R+0x7a0,2));sw('sOC',K['BOE'],2)
row('wS',1,2,'wipe',m(0x200,8,range(6)),m(LS-32,5),(R+0x200,R+0x2c0),LS,ram=0);row('V2',0,0,'march',m(0x7e0,5),None,(R+K['BOE'],R+LS),0x800,kept=2)
T3=sb('Tj')+BD.get('Out',2000000)+4000;TM=T1+T3
row('Out',0,0,'out',None,dev(1,6),(T3*NW,TM+2*BJ+4000),fw=1,kept=2);row('W3',1,1,'wipe',a=(R,R+END),kept=0);row('W4',1,2,'wipe',a=(R,R+END),kept=0);row('End',0,0,'last',None,dev(7))
s=open('supervisor.s').read();assert 'bic r1,#0xF000' in s;s=s.replace('bic r1,#0xF000','nop.w' if 'NOPEND' in fl else 'bic r1,#0xF000')+'RG:.word '+''.join('%d,e%d,'%(F+a*(x>0),x) for x,a in enumerate(TA))+'%d\n.org 0x200,255\n.global TAB\nTAB:\n'%(2*W)
a=0x200;HO=[0x240,0x440,0x840,0x1040]  # traps at the one-bit neighbours of the first boot instructions (table) and of the whole supervisor (texts)
for k,q in enumerate(rows):
  e=a+100;j=k+1
  while j<len(rows) and rows[j]['cond']:e+=92;j+=1
  p=HO.pop(0)+24-a-8 if HO and not q['cond'] and e>HO[0] else 0;a+=92+p;q['end']=a
  s+='.word %s\n.fill %d,1,255\nb%d:.word %s,%d,%d,%s-1,%d,%d,%d,%d\n'%('%d,b%d-b%d'%(q['cond'][0],k+q['cond'][1],k) if q['cond'] else 'MG,%d'%p if p else 'RG,0',p,k,','.join(map(str,q['g'][:12]+q['g'][14:])),*q['a'],q['fn'],q['sp'],max(q['bound']//8-1,0)|(q['name'][0] in'WE')<<31,*q['g'][12:14])
s+='.word MG,-92\nMG:.word 0x5a5a5a5a\n';open(O+'/s.s','w').write(s)
def link(B):
  open(O+'/l.ld','w').write('ENTRY(boot)\nSECTIONS{ . = 0x08000000; .s : { KEEP(*s.o(.text)) ASSERT(.<=0x08001a00,"s"); }\n'+''.join('. = %d; .t%d : { %s *t%d.o(.text* .rodata*) . = ALIGN(1024); e%d = .; ASSERT(.<=%d,"t%d"); } =0xffffffff\n'%(F+b,x,B[x],x,x,F+z,x) for x,(b,z) in enumerate(zip(TA,TE)))+'.d : { *(.data* .bss* .cnt) } ASSERT(SIZEOF(.d)==0,"data")\n/DISCARD/ : { *(.ARM.exidx*) } }')
  sh('cd %s && %s --gc-sections -Map=map -T l.ld %s s.o t?.o -o img.elf && llvm-objcopy -O binary --gap-fill 255 img.elf img.bin'%(O,LD,df))
sh('%s -c %s/s.s -o %s/s.o'%(T,O,O));link(['']*5);B=[]
for x,(a,z) in enumerate(zip(TA,TE)):
  L={};t='';a0=a
  for v,n in re.findall(r'^ *\w+ +\w+ +(\w+) +\d+ +t%d.o:\((\.[tr][eo][\w.]+)\)'%x,open(O+'/map').read(),re.M):L[n]=L.get(n,0)+int(v,16)+8
  for h in(1<<k for k in range(13,18) if a<=1<<k<z):
    for n in sorted(L,key=L.get)[::-1]:
      if a+L[n]<=h+64:t+='*t%d.o(%s) '%(x,n);a+=L.pop(n)
    if L:a=h+0x150;t+='. = %d; '%(F+a)
  B.append(t)
link(B);b=open(O+'/img.bin','rb').read();assert all(b[(1<<k)+64:][:24+248*(k>12)].strip(b'\xff')==b'' for k in range(9,18))
y={l[11:]:int(l[:8],16) for l in sp.check_output(['llvm-nm',O+'/img.elf'],text=True).splitlines()}
J=dict(rows=[dict(name=q['name'],secret=q['secret'],text=q['text'],msp=F+q['end'],entry=y[q['fn']]&-2,bound=q['bound'],sp=q['sp']+32) for k,q in enumerate(rows)],texts=[[F+a,y['e%d'%x]] for x,a in enumerate(TA)],sup=[y['boot']&-2,y['RG']],tab=[y['RG'],y['MG']+4],kept=K,ramsz=END,tmax=TM,t1=T1,t3=T3,bj=BJ,wait=W,hash=[[F+a*(x>0),y['e%d'%x]] for x,a in enumerate(TA)],req='26 words: net 8, m 8, req 8, idx, fmt 85; noise 8 words; tx 1655 words')
if 'VEC' not in fl:import blake3;b=open(O+'/img.bin','rb').read().ljust(J['hash'][-1][1]-F,b'\xff');open(O+'/img.bin','wb').write(b+blake3.blake3(b''.join(b[p-F:q-F] for p,q in J['hash'])).digest())
b=open(O+'/img.bin','rb').read().ljust(0x3ffc0,b'\xff');open(O+'/img.bin','wb').write(b+struct.pack('<16I',0xE000ED94,3,7,F,0x06020011,*[0]*11))
json.dump(J,open(O+'/img.json','w'));print(O,'flash',[b-a for a,b in J['hash']],sum(b-a for a,b in J['hash']),'tmax',TM,'rows',len(rows))
