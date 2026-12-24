# cycles.py [FMT ..] : bare signer on the emulated Cortex-M4: bytes against the reference, millions of cycles (fixed part, search try, mean over reference nonces), flash, RAM
import sys,os
E='../../../shared/cortex-emulator';A='../../../shared/aes-signer/device';sys.path.insert(0,E);from emulator import run,build
P={l.split()[1]:l.split() for l in open('../reference/formats.txt')}
def image(f,x=''):
  k='column_check' if f=='82' else 'nonce_free' if f not in P else 'hidden' if P[f][0]=='2' else 'shown';s=A+'/kernels24.s' if f not in P else 'kernels_k8.s' if P[f][4]=='8' else 'kernels_k16.s'
  return k,build('build/%s.elf'%f,[k+'.c',s],'-Wno-incompatible-pointer-types -DARM -DCK=256 -DVEC -Wa,-defsym,WHOLE=1 -Ibuild -I%s -I%s %s %s'%(E,A,{'82':'-DFAST','69':'-DFAST','70':'-DMID','71':''}.get(f,'-DPAR=p%s.h'%f),x))
for f in sys.argv[1:] or '85 86 87 88 89 92 93 96 97 69 70 71 82'.split():
  k,e=image(f);q=3 if k=='nonce_free' else 600 if k=='hidden' else 1500;L=[l.split() for l in os.popen('build/vectors_%s %s %d'%(k,'plain 1' if f=='82' else f,q))];n=len(L[0][1])//2;b=c=eq=0
  if q>3:ML=2079 if f=='82' else n-2*{'8':55,'16':28,'24':43}[P[f][4]]*int(P[f][10])-8*int(P[f][13]);T=sorted(int.from_bytes(bytes.fromhex(l[1])[ML-3:ML],'little')+1 for l in L)
  for l in L[:3]:
    o=run(e,bytes.fromhex(l[0]));m=o['marks'];j=sum(y[1]-x[1] for x,y in zip(m,m[1:]) if x[0]==8);eq+=o['out'][:n].hex()==l[1];F=m[-1][1]-j
    if q>3:b+=int.from_bytes(o['out'][ML-3:ML],'little')+1;c+=j
  print(f,'bytes',n,'equal',eq,'of 3 fixed %.1f'%(F/1e6),'try %d mean tries %d mean %.1f p99 %.1f'%(c/b/2,sum(T)/q,(F+c/b*sum(T)/q)/1e6,(F+c/b*T[q*99//100])/1e6) if b else 'no search','flash',o['flash'],'RAM',o['ram'],'+',o['stack'],flush=True)
