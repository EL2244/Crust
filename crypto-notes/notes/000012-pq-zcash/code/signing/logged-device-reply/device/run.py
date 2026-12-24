# python3 run.py > run.out : the approval prover on the emulator, against the host prover in ../approval
# The byte count holds the reply and the 112 public bytes that a checker has already.
import subprocess as sp,sys,os,struct,shlex
os.chdir(os.path.dirname(os.path.abspath(__file__)));sys.path.insert(0,'../../../shared/cortex-emulator')
import emulator as em
os.environ['CK']='580';os.makedirs('build',exist_ok=True);py=shlex.quote(sys.executable);D='../../../systems/logged-design/chain/device'
em.sh(f'g++ -std=c++17 -O2 -march=native -fno-strict-aliasing -w tables.cpp -o build/tables && {py} {D}/kernels.py build/kernels.s && {py} {D}/keccak_lanes.py {shlex.quote(em.HERE)}/keccak_asm.h build/keccak_lanes.h')
def test(P,n,X,bad=False,trace=False):
  """P = 'cap bound'; bad: one bit of the known answer or of the build name is flipped; trace: address and branch traces at forced coins."""
  em.sh(f'build/tables t {P} > build/tables.h');e=em.build('build/prover.elf',['prover.c','build/kernels.s'],'-Ibuild '+X);em.sh(f'{py} {D}/stamp.py {e} etx')
  z=em.run(e,bytes(512))['out'];os.environ['BID']=z[0x11020:0x11040].hex();R=[]
  if trace:os.environ['TR']='1'
  for i,ln in enumerate(sp.check_output(f'build/tables v {P} {n}',shell=True,text=True).splitlines()):
    a,b=map(bytes.fromhex,ln.split());a+=z[0x11000:0x11010] if 'KAT' in X else b'';j=480-384*i
    if bad:a=a[:j]+bytes([a[j]^1])+a[j+1:]
    o=em.run(e,a);o['eq']=b==bytes.fromhex(sp.run(f'build/tables c {P}',shell=True,input=a[:480].hex()+' '+o['out'][:40000].hex(),capture_output=True,text=True).stdout);R.append(o)
  os.environ.pop('TR',0);o=R[0];m=o['marks'];c=[r['marks'][-1][1]/1e6 for r in R]
  if trace:return print(P,X,'| distinct traces over',n,'keys:',len({tuple(r['trace']) for r in R}),flush=True)
  if bad:return print(P,X,'| false known answer, false build name: port bytes',[r['cnt'][0] for r in R],flush=True)
  print(P,X,'| equal',sum(r['eq'] for r in R),'of',n,'| bytes',len(b),'port',o['cnt'][0],'| M cycles min %.2f mean %.2f max %.2f'%(min(c),sum(c)/n,max(c)),'| flash',o['flash'],'RAM',o['ram'],'+ stack',o['stack'])
  print('   phases',[(p[0],round((q[1]-p[1])/1e6,2)) for p,q in zip(m,m[1:])],flush=True)
L=' -DPB=1 -DHS=0'
test('129 255',8,'-DKAT=12');test('129 255',8,'-DKAT=12'+L);test('129 255',1,'-DKAT=12 -DNOSW');test('129 255',1,'-DKAT=12 -DNOSW'+L);test('100 3',2,'-DKAT=12'+L);test('120 255',2,'-DKAT=12')
test('129 255',2,'-DKAT=12',bad=True);test('129 255',3,'-DFIXC=999'+L,trace=True);test('129 255',2,'-DFIXC=999',trace=True)
