# Builds the responder's prover and the device's verifier, and measures the check of a receipt. python3 run.py > run.out
import os,sys,struct,random,importlib.util,subprocess as sp; os.chdir(os.path.dirname(os.path.abspath(__file__))); C=os.path.abspath('../../..'); os.makedirs('build',exist_ok=True)
sys.path[:0]=[C+'/shared/device-kit']; import kit; from kit import em; from blake3 import blake3
spec=importlib.util.spec_from_file_location('field',C+'/signing/one-call-device-signatures/device/kernels.py'); k=importlib.util.module_from_spec(spec); spec.loader.exec_module(k)
while len(k.CANTOR)<24: k.CANTOR.append(k.AS(k.CANTOR[-1])&~1)
host=os.environ.get('RECEIPT')
if not host: sp.check_call('cargo build -q --release',shell=True,cwd='host',env=dict(os.environ,RUSTFLAGS='-C target-cpu=native',CARGO_TARGET_DIR=os.path.abspath('build/host'))); host='build/host/release/receipt'
out=lambda *a:sp.check_output([host,*a],text=True); L=out('tables').splitlines(); shape,ID=L[0].split(); _,rows,_,_,_,_,K,_,D,T,G=map(int,shape.split('@')[0].split(','))
tree,tr,start=map(bytes.fromhex,L[1].split()); reg,rc,agg=map(bytes.fromhex,L[2].split()); w=lambda b:'{%s}'%','.join(map(hex,struct.unpack('<%dI'%(len(b)//4),b))); n8=lambda x:x.to_bytes(8,'little')
cls=lambda key,i:bytes(a^b for a,b in zip(key,blake3(n8(i),derive_key_context='pq shielded test proof class').digest())); R={}; co=[]; glue=[]
for l in L[3:]: m,r,c,x=l.split(); R.setdefault((int(m),int(r)),[]).append((int(c),bytes.fromhex(x)))
for (m,r),e in R.items():
  assert m<4 and r<256 and len(e)<63; glue.append(r|m<<8|len(e)<<10)
  for c,x in e:
    kind=next((i for i in range(3) if x==bytes(8*i)+n8(1)+bytes(16-8*i)),3); glue.append(c//256-32|c%256-166<<5|kind<<10)
    if kind==3: co+=[x]*(x not in co); glue.append(co.index(x))
tab=lambda t,n,l:'static const %s %s = {%s};\n'%(t,n,','.join(map(str,l)))
open('build/tables.h','w').write('enum { ID = %s, ROWS = %d, K = %d, D = %d, T = %d, GRIND = %d, DRAWN = %d };\n'%(ID,rows,K,D,T,G,-(-(G+T*D)//64))+''.join('static const u32 %s[8] = %s;\n'%(n,w(b)) for n,b in(('START',start),('REG',reg),('KEY_RC',rc),('KEY_AGG',agg)))
  +tab('u32','STEP_KEY[][8]',[w(cls(tr,i)) for i in range(1,62)])+tab('u32','TREE_KEY[][8]',[w(cls(tree,i)) for i in list(range(D))+[31]])+tab('u32','CANTOR[][2]',[w(n8(x)) for x in k.CANTOR[:D+5]])
  +tab('u32','FIXED[][2]',[w(n8(k.mul(1<<(1<<b),k.inv(1^1<<(1<<b))))) for b in range(6)])+tab('u16','SPREAD[256]',[int(bin(i)[2:],4) for i in range(256)])+tab('u16','GLUE[]',glue+[65535])+tab('u32','COEFFICIENT[][6]',map(w,co)))
fn=lambda n,b:'.section .text.%s,"ax"\n.global %s\n.type %s,%%function\n.thumb_func\n%s:\n%s\n'%(n,n,n,n,b.replace(';','\n'))
open('build/field.s','w').write('.syntax unified\n.thumb\n'+fn('fm',k.product(3,3,[((i,),(i,)) for i in range(3)]+[(p,p) for p in((0,1),(0,2),(1,2))],[[0,1,2,5],[3,0,5],[4,0,1]]))+fn('fk',k.product(3,1,[((i,),(0,)) for i in range(3)],[[0],[1],[2]])))
e=kit.link('build/verify.elf',['device/verify.c','build/field.s'],'-O2 -fno-unroll-loops -Ibuild -DB3_MAXD=2'); print(out('test'),end='')
P=[bytes.fromhex(''.join(l.split())) for l in out('prove','20').splitlines()]; os.environ['WS']='1'; r=[em.run(e,p) for p in P]; t=dict(r[0]['marks']); c=[dict(x['marks'])[99]/1e6 for x in r]
print('device: accepts %d of %d; million cycles %.1f to %.1f, slow flash times %.2f; reads %d bytes; RAM %d + stack %d bytes; flash %d bytes'%(sum(x['cnt'][0] for x in r),len(r),min(c),max(c),r[0]['waits'][1],r[0]['cnt'][1],r[0]['ram'],max(x['stack'] for x in r),r[0]['flash']))
print('  parts: first rounds %.1f, block matrices %.1f, ring switch %.1f, columns %.1f, last row %.1f, glue %.1f, conjugates %.1f, pads and points %.1f'%tuple((t[b]-t[a])/1e6 for a,b in zip(range(8),list(range(1,8))+[99])),'| functions',r[0]['top'][:5])
del os.environ['WS']; Q=random.Random(1); bad=0
for i in range(300): p=bytearray(P[i%20]); p[Q.randrange(len(p))]^=1<<Q.randrange(8); bad+=em.run(e,bytes(p))['cnt'][0]
print('one bit changed in the public words or the proof: accepted %d of 300'%bad)
src=open('device/verify.c').read()
for (name,p),check in zip((l.split() for l in out('spoil').splitlines()),('bad |= d[0] & (1 << GRIND) - 1;','bad |= differ(x8, root, 32);',' | !zero(&claim)'),strict=True):
  assert src.count(check)==1; open('build/less.c','w').write(src.replace(check,'')); less=kit.link('build/less.elf',['build/less.c','build/field.s'],'-O2 -fno-unroll-loops -Ibuild -DB3_MAXD=2')
  v=[em.run(x,bytes.fromhex(p))['cnt'][0] for x in(e,less)]; print('a proof that fails only the test of %s: accepted %d, and without that test %d'%(name,*v)); assert v==[0,1]
