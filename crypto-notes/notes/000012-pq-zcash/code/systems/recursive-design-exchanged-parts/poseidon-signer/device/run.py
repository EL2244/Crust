# run.py PR KL TWO mode n : build, run n vectors, reorder + pack as the host does, compare with the signer program (run=vec)
# mode 0 makes a key and mode 1 signs. Mode 2 flips an input bit between the two passes; the device then sends nothing, which prints as 'equal None'.
import sys,os,struct,subprocess
from math import factorial
from poseidon_asm import par,p,R,iv,K,BIN
from emulator import run,build
pr,kl,two,mode,n=map(int,sys.argv[1:6]); D=int(os.environ.get('D',5)); S,L={5:(5,26),8:(6,25)}[D]; S<<=pr; N=-(-148//S)<<pr; DQ=4*S-pr; MU=-(-DQ//N); NU=-(-DQ//MU); ET=15+D//8; NV=S+D*(MU+2)+ET; M=lambda x:x*R%p
a,b,c,d,_=par(16); rd=[a[16*i:16*i+16] for i in range(4)]+[[x] for x in c]+[b[16*i:16*i+16] for i in range(4)]
g=K['gen']
m4=lambda i,j:1+(i==j)+2*(j==(i+1)%4); A=[[m4(i%4,j%4)*(1+(i//4==j//4)) for j in range(16)]+[int(i==j) for j in range(16)] for i in range(16)]
for k in range(16):
  q=next(r for r in range(k,16) if A[r][k]); A[k],A[q]=A[q],A[k]; v=iv(A[k][k]); A[k]=[x*v%p for x in A[k]]
  for r in range(16):
    if r!=k: v=A[r][k]; A[r]=[(x-v*y)%p for x,y in zip(A[r],A[k])]
sg=list(range(16)); SG=[]
for r in range(7): SG+=sg; sg=[sg[i] for i in (2,6,3,10,7,0,4,13,1,11,12,5,9,14,15,8)]
t=lambda nm,v,ty='u32':'static const %s %s[]={%s};\n'%(ty,nm,','.join(map(str,v)))
open('build/consts.h','w').write(''.join('#define %s %du\n'%x for x in dict(PI=pow(p,-1,2**32),R1=R,R2=M(R),R3=M(M(R)),SH=M(1000003),W8=M(g[3]),W4=M(g[2]),W83=M(g[3]**3),IS=M(iv(S))).items())+t('RC',sum(rd[::-1],[]))+t('DG',map(M,d))+t('FA',map(M,g[1:11]))+t('IF',[M(iv(factorial(i))) for i in range(N+L if pr else DQ+1)])+t('SM',[M(-sum(w**k for w in range(S))*iv(S)) for k in range(1,DQ+1)])+t('MI',[M(A[j][16+i]) for i in range(16) for j in range(8)])+t('SG',SG,'u8'))
e='build/c%d%d%d%d'%(D,pr,kl,two)
build(e+'.elf',['sign.c','build/p2.s'],'-O2 -fno-unroll-loops -fno-function-sections -I. -DD=%d -DS=%d -DL=%d -DPR=%d -DKL=%d %s'%(D,S,L,pr,kl,'-DTWO'*two+os.environ.get('X','')))
def host(w):
  it=iter(w); tk=lambda k:[next(it) for _ in range(k)]; hd,rq,h3,v,ct=tk(25),tk(ET*N+D*DQ),tk(9),tk(D*(N+NU+2*L)),tk(1); ix=[x>>s&65535 for x in tk(13) for s in(0,16)][:L]; has=lambda z,q:any(j>>z==q for j in ix); lf={}; au={}
  for j in range(1024):
    if not has(kl,j>>kl): continue
    if j in ix: lf[j]=(tk(9),tk(NV-2*D))
    for z in range(kl):
      q=j>>z
      if not has(z,q) and has(z,q^1): au[z,q]=tk(9)
      if ~q&1: break
  for z in range(kl,10):
    for q in range(1024>>z):
      if not has(z,q) and has(z,q^1): au[z,q]=tk(9)
  x=hd+h3+ct+rq+v+sum((lf[j][1] for j in ix),[])+sum((lf[j][0] for j in ix),[])+sum((au[k] for k in sorted(au)),[])
  return sum(y<<31*i for i,y in enumerate(x)).to_bytes((31*len(x)+7)//8,'little')
subprocess.check_call(['llvm-objcopy','-O','binary','-j','.text',e+'.elf',e+'.img'])
for i,l in enumerate(subprocess.check_output([BIN,'set='+'cp'[pr],'run=vec','n=%d'%n,'img=%s.img'%e],text=True).split('\n')[:n]):
  k,s=l.split(); o=run(e+'.elf',struct.pack('<I',mode)+bytes([i+1]*32)+struct.pack('<18I',*[1000*i+j for j in range(9)],int(os.environ.get('TEN',0)),*[0]*8)); w=struct.unpack_from('<%dI'%(o['cnt'][-1]//4),o['out']); m=o['marks']
  ok=(host(w).hex()==s if w else None) if mode else list(w)==list(map(int,k.split(',')))[:9]
  if o['waits']: print('waits',*o['waits'])
  if os.environ.get('SALT'): print('salt',w[16:19])
  print('D',D,'commit',m[min(3,len(m)-1)][1]-m[min(2,len(m)-1)][1],'pr',pr,'KL',kl,'two',two,'equal',ok,o['cnt'],'M %.2f'%(m[-1][1]/1e6),[round((y[1]-x[1])/1e6,2) for x,y in zip(m,m[1:])],*(('flash',o['flash'],'RAM',o['ram'],'+',o['stack'],o['top'][:9]) if i==0 else ()),flush=True)
