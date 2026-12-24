#!/usr/bin/env python3
# timing.py payments DIR FILES  : witnesses of N payments for the tower's two circuit files (FILES holds V.circ, V.wit, V.vars, S.circ, S.wit), and of the test circuit and three more sample circuits
# timing.py samples DIR         : in place of that, sample circuits with the same numbers of calls (no block proofs)
# timing.py make DIR [row..]    : proofs, verifier programs, encoded proofs, union slots and formats for the rows below, and the errors of each shape at the file's number of rows
# timing.py build DIR [row..]   : the programs that the others run
# timing.py wallet DIR [row..]  : sizes, proving and the lone check, on one core
# timing.py avx2 DIR [row..]    : the three-tree prover and check for AVX2 without GFNI (portable/), beside the AVX-512 ones, on one core
# timing.py miner DIR [row..]   : bulk check and batching, one job on each allowed core at once; core-ms a payment, median over jobs and runs
# timing.py block DIR [row..]   : a block proof over one batch of 1,024 payments
# env JOBS: parallel jobs; N: distinct payments in the rows of the miners' table (64 in the others). The flat proofs use the test builds, which take any circuit file.
import glob,os,re,shutil,struct,statistics as st,subprocess as sp,sys
from concurrent.futures import ThreadPoolExecutor as Pool
H=os.path.dirname(os.path.abspath(__file__)); cmd,D=sys.argv[1],os.path.abspath(sys.argv[2]); A=[os.path.abspath(x) if '/' in x else x for x in sys.argv[3:]]; os.makedirs(D,exist_ok=True); os.chdir(D)
SH=H+'/../../shared'; W=SH+'/wallet-proof'; TW=H+'/../../systems/tower-specification'; TOP=H+'/../short-tower-block'; LV=H+'/../folded-tower-openings'
ROWS={'base-test':'base test','base-signature':'base signature','base-pair':'base value signature',
 'one-tree-test':'one-tree test-30240 / test-28132 / test-27576','dials-test':'dials test-28125 / test-26629','multiplier-test':'multiplier test-37096 / test-35024 / test-38792 / test-36524',
 'one-tree-pair':'one-tree value-37732 signature-36468 / value-34588 signature-33600','dials-pair':'dials value-34965 signature-32417 / value-32437 signature-30181','dials-signature':'dials signature-37597 / signature-34797 / signature-32417 / signature-30181 / signature-29957',
 'one-tree-small':'one-tree calls228-16748 / calls228-15988 / calls594-21508 / calls594-20356','dials-small':'dials calls228-15605 / calls594-19745','one-tree-joined':'one-tree joined-44500 / joined-43348',
 'dials-large':'dials calls5584-42941','three-trees-large':'three-trees calls5584-34688',
 'three-trees-pair':'three-trees value-31990 signature-30990 / value-30518 signature-29634','full-pair':'three-trees value-31698 signature-30690 / value-30486 signature-29618',
 'three-trees-joined':'three-trees joined-36190 / joined-33906 / joined-32972','full-product':'three-trees product-35692 / product-33562'}
BASE={'test':'0,26,10,1,193,2346,15,9,15,1,1,0,0,0','value':'1,25,10,1,177,1878,13,8,15,1,1,0,0,0','signature':'1,25,10,1,187,1985,15,10,15,1,1,0,0,0'}
BATCH='(1,32,20,111)(4,3,17,11)(4,5,17,11)(4,7,16,11)'   # the levels and grinding of the tower's batch
DEPTH='11'; JOBS=int(os.environ.get('JOBS',len(os.sched_getaffinity(0)))); N=int(os.environ.get('N',1024)); MINER=('base-pair','full-pair','full-product')
env=dict(os.environ,OMP_NUM_THREADS='1',OMP_STACKSIZE='64M',TOY='1',KEEP='1')
def run(a,cpu=None,**e):
    r=sp.run(['bash','-c','ulimit -s 262144; exec "$@" 2>&1','-']+(['taskset','-c',str(cpu)] if cpu is not None else [])+[str(x) for x in a],capture_output=True,env=dict(env,**e))
    return r.stdout.decode(errors='replace')
def cases():
    for row in A or ROWS:
        kind,rest=ROWS[row].split(' ',1)
        for names in rest.split(' / '): yield row,kind,names.split()
shape=lambda k,n:BASE[n] if k=='base' else next(l.split()[1] for l in open(f'{H}/{k}/shapes.txt') if l.startswith(n+' '))
pin=lambda k,p:[open(p+'.pin').read().strip()] if k=='three-trees' else []
num=lambda s,o:float(re.findall(s+' ?([0-9.]+)',o)[-1])
batched=lambda row:row.endswith(('pair','product')) or row in('three-trees-joined','base-test','one-tree-test')
def some(c,i,m,out):   # witnesses i, i + 1, .., in a file of their own
    h=struct.unpack('8Q',open(c+'.c','rb').read(64)); L=8*h[2]*h[3]; n=os.path.getsize(c+'.w')//L; f=open(c+'.w','rb')
    with open(out,'wb') as o:
        for j in range(i,i+m): f.seek(j%n*L); o.write(f.read(L))
    return out
def sample(L):
    def one(x): name,d,id,k=x; run(['python3',SH+'/flat-proof/sample_circuit.py',d,id,0,4,name+'.c' if k==0 else os.devnull,f'{name}.w{k}',100*id+1000*k],WIDE='1'*(name in('test','calls5584')))
    list(Pool(JOBS).map(one,[x+(k,) for x in L for k in range(4)]))
    for name,_,_ in L:
        with open(name+'.w','wb') as o:
            for k in range(4): o.write(open(f'{name}.w{k}','rb').read()); os.remove(f'{name}.w{k}')
TEST=[('test',380,9),('calls228',54,8),('calls594',145,9),('calls5584',1393,9)]
def samples(): sample(TEST+[('value',625,8),('signature',677,10)])
def payments():
    F=A[0]; o=run([TW+'/target/release/payments','ledger',f'payments={N}']); id=re.search('chain id (.*)',o)[1]; run(['gcc','-O2','-march=native',TW+'/circuits/fill.c',TW+'/circuits/witness.c','-o','fill'])
    print(run([TW+'/circuits/history/bin/history4096',id,'inputs','ledger',F+'/V.vars',N,'ledger/child.vars']),run(['./fill',F+'/V.wit','value.w','ledger/v.vars','ledger/child.vars']),run(['./fill',F+'/S.wit','signature.w','ledger/s.vars','ledger/s.sig:2']))
    shutil.copy(F+'/V.circ','value.c'); shutil.copy(F+'/S.circ','signature.c'); open('tag','wb').write(b'pq-hash'.ljust(16,b'\0')+struct.pack('2Q',27,1)+bytes.fromhex(id)); sample(TEST)
def prove(k,n,i,m,f,exe=None,**e):
    c=n.split('-')[0]; o=run([exe or f'{H}/bin/{k}/'+('prove' if k=='base' else 'prover_test'),c+'.c',shape(k,n),some(c,i,m,f+'.w'),m,f,i],**e); os.remove(f+'.w'); assert 'med' in o,o; return o
def make():
    if not os.path.exists('product.c'): run(['python3',H+'/three-trees/product.py','value.c','signature.c',11,'product.c','value.w','signature.w','product.w'])
    if not os.path.exists('joined.c'): run(['python3',H+'/three-trees/joined.py','product.c',9,'joined.c',some('product',0,64,'tmp.w'),'joined.w'])
    P={}; step=16
    for row,k,ns in cases():
        for n in ns: P[k,n]=max(P.get((k,n),0),N if row in MINER else 64 if batched(row) else 16)   # base proofs cycle through the 16 witnesses of a part from 'first'
    def part(x):
        (k,n),i=x; f=f'{k}.{n}.{i}'
        if not os.path.exists(f+'.ok'): open(f+'.ok','w').write(prove(k,n,i,step,f))
    list(Pool(JOBS).map(part,[(p,i) for p,m in P.items() if not os.path.exists('%s.%s.r'%p) for i in range(0,m,step)]))
    def close(p):   # .r records, .p program, .e encoded proofs; .rec and .prog in the forms that the tower's batch prover reads
        k,n=p; f=f'{k}.{n}'; c=n.split('-')[0]; h=48*(k!='base')
        if not os.path.exists(f+'.r'):
            with open(f+'.r','wb') as o:
                for i in range(0,P[p],step): b=open(f'{f}.{i}','rb').read(); o.write(b[h:] if i or not h else P[p].to_bytes(4,'little')+b[4:]); os.remove(f'{f}.{i}'); os.remove(f'{f}.{i}.ok')
        open(f+'.rec','wb').write(open(f+'.r','rb').read()[h:])
        if k=='base': return f"{n} {run([H+'/bin/base/emit',c+'.c',shape(k,n),f+'.prog'])}"
        o=run([f'{H}/bin/{k}/verifier_test',c+'.c',shape(k,n),f+'.r',1,DEPTH,f+'.p']); assert 'false rows 0' in o,o; b=open(f+'.p','rb').read(); open(f+'.prog','wb').write(b[:20]+bytes(4)+b[20:])
        if k=='three-trees': open(f+'.p.pin','w').write(run([f'{H}/bin/{k}/check',f+'.p','-']).split()[1]); run([f'{H}/bin/{k}/check',f+'.p',*pin(k,f+'.p'),'W',f+'.r',0,f+'.e'])
        return f"{n} {shape(k,n)} {num('syms',prove(k,n,0,1,f+'.t')):.0f}\n"
    L=list(Pool(JOBS).map(close,P))
    for c,x in('test','id=9'),('calls228','id=8'),('calls594','id=9'),('joined','wide=1'): print('base',c,run(['python3',W+'/shapes.py',*struct.unpack('2Q',open(c+'.c','rb').read(32)[16:]),x]),end='')
    for k in sorted({k for k,_ in P}):
        s=''.join(l for l,p in zip(L,P) if p[0]==k); open(k+'.shapes','w').write(s)
        print(s if k=='base' else s+run(['python3',H+{'three-trees':'/three-trees/certify.py','multiplier':'/multiplier/certify.py'}.get(k,'/certify_single.py'),k+'.shapes']),end='')
    open('reg.txt','w').write('net 1\nbranch 1\n')
    for row,k,ns in cases():
        if batched(row):
            f=[f'{k}.{n}' for n in ns]; u='+'.join(f)
            if len(f)>1: run([W+'/batch/bin/union','join',f[0]+'.prog',f[1]+'.prog',u+'.prog']); run([W+'/batch/bin/union','pair',f[0]+'.prog',f[1]+'.prog',f[0]+'.rec',f[1]+'.rec',u+'.rec'])
            a,b=struct.unpack('2I',open(u+'.prog','rb').read(8)); o=run([W+'/batch/bin/format',u+'.prog',7,(a+63)//64,(a+(b+11)//12+63)//64,4,BATCH,u+'.kf',0,*['tag']*os.path.exists('tag')]); open(u+'.fd','w').write(o.split()[-1])
            print(row,*ns,f'| calls {a} slots {a+(b+11)//12} |',o.split('\n')[1])
def build():
    os.makedirs(H+'/bin/base',exist_ok=True); F=['-O3','-march=native','-fno-strict-aliasing','-w']; run(['gcc',*F,'-I',SH+'/flat-proof','-I',SH+'/binary-kernels','-c',W+'/keccak8.c','-o',H+'/bin/base/keccak8.o'])
    J=[(['g++','-std=c++20',*F,f'{W}/{x}.cpp',H+'/bin/base/keccak8.o','-o',f'{H}/bin/base/{x}'],{}) for x in('prove','emit','check')]+[(['bash',W+'/batch/build.sh'],{}),(['bash',TOP+'/build.sh','block-proof','compile-client'],{})]
    J+=[(['bash','-c',f'python3 {H}/portable/make_portable.py {H}/bin/avx2 && bash {H}/bin/avx2/build.sh a -DHOOKS'],{})]
    J+=[(['bash',H+'/build.sh',k],{}) for k in {k for _,k,_ in cases()}-{'base'}]+[(['bash',H+'/build.sh','bulk',k,f'{k}.{n}.p'],dict(OUT=f'bulk-{k}.{n}')) for row,k,ns in cases() for n in ns if row.startswith('full') and os.path.exists(f'{k}.{n}.p')]
    print(*Pool(JOBS).map(lambda j:run(j[0],**j[1]),J),sep='',end=''); P=SH+'/proof-node'
    print(run(['gcc',*F,'-fopenmp','-mprefer-vector-width=512','-DFB0=1','-DFORM=4','-DNW=6','-I',TOP,'-I',P+'/batch','-I',P+'/common',TOP+'/main.c',P+'/batch/tables.c',*[f'{TOP}/bin/o/{x}.o' for x in 'oracle verify load blake3 transcript prove interpreter commit blake3_batch'.split()],'-lm','-o',H+'/bin/base/block-proof']),end='')
def wallet():
    for row,k,ns in cases():
        T=[]
        for n in ns:
            f=f'{k}.{n}'; t='tmp.'+f; o=prove(k,n,0,25,t,**({} if k in('base','one-tree','multiplier') else dict(PROG=f+'.p',PIN=''.join(pin(k,f+'.p')))))
            if k=='base': v=run([H+'/bin/base/check',f+'.prog','-t',t,4]); assert 'refused 0;' in v,v; T.append((num('bytes',o),num('bytes',o),num('median',o)/1e3,num('one record',v))); continue
            v=run([f'{H}/bin/{k}/check',f+'.p',*pin(k,f+'.p'),'t',t,8]); assert re.search(r' (\d+)/\1;',v),v
            T.append((num('wire',o),num('len',o),(25*num('mean',o)-num('first',o))/24e3,num('; ' if k=='multiplier' else 'warm mean',v)))
        print(row,*ns,'| sent %d record %d B | proving %.3f s | decoding and checking %.2f ms'%tuple(map(sum,zip(*T))),flush=True)
def avx2():
    for row,k,ns in cases():
        if not row.startswith('full'): continue
        T=[]
        for n in ns:
            f=f'{k}.{n}'; e=dict(PROG=f+'.p',PIN=pin(k,f+'.p')[0]); mean=lambda o:(13*num('mean',o)-num('first',o))/12e3
            o=[prove(k,n,0,13,f'tmp{i}.'+f,x,**e) for i,x in enumerate((None,H+'/bin/avx2/prover_a-DHOOKS'))]; assert open('tmp0.'+f,'rb').read()==open('tmp1.'+f,'rb').read()
            T.append([*map(mean,o)]+[num('warm mean',run([x,f+'.p',e['PIN'],'t','tmp0.'+f,8])) for x in(H+'/bin/three-trees/check',H+'/bin/avx2/check_a')])
        a,b,c,d=map(sum,zip(*T)); print(row,*ns,f'| equal bytes | proving {a:.3f} s, on AVX2 {b:.3f} s, ratio {b/a:.2f} | checking {c:.2f} ms, on AVX2 {d:.2f} ms',flush=True)
def miner():
    C=sorted(os.sched_getaffinity(0)); each=lambda f,**e:list(Pool(len(C)).map(lambda c:run(f(c),c,**e),C)); tmp=lambda c:f'/dev/shm/flat.{os.getpid()}.{c}'
    for row,k,ns in cases():
        if not batched(row): continue
        f=[f'{k}.{n}' for n in ns]; u='+'.join(f); s=row+' '+' '.join(ns)+f' | jobs {len(C)}'; t=0
        for x in f*(k!='base' and row in MINER):
            L=each(lambda c:[f'{H}/bin/bulk-{x}/bulk',x+'.p',*pin(k,x+'.p'),x+'.e',tmp(c)],REPS='3'); t+=st.median(num('med',o) for o in L)
            for o in L: assert re.search(r'accepted (\d+) of \1 ',o),o
        if k=='base' and row in MINER:
            L=sum((each(lambda c:[W+'/batch/bin/prove',u+'.kf',u+'.rec']) for _ in range(5)),[]); t=st.median(num('record:',o) for o in L)
            for o in L: assert re.search(r'admitted (\d+) of \1\n',o),o
        if t: s+=f' | bulk check {t:.2f} ms, all {num("(?:accepted|admitted)",L[0]):.0f} accepted'
        L=each(lambda c:[W+'/batch/bin/prove',u+'.kf',u+'.rec',tmp(c),3]); o=L[0]; shutil.copy(tmp(C[0]),u+'.batch'); list(map(os.remove,glob.glob(tmp('*'))))
        print(s,'| batching %.2f ms | distinct %d, refused %d, batch proof %d B, memory %.1f GB'%(st.median(num(' s,',o) for o in L),num('read',o),num('refused',o),num('proof',o),num('memory',o)),flush=True)
def block():
    sys.path.insert(0,LV); from level_bits import way_values,meets_target
    items,index,table=[open('ledger/'+x,'rb').read() for x in('items','index','table')]; n=1024
    cell={items[128*i:128*i+32]:items[128*i+64:128*i+128]+index[8*i:8*i+2] for i in range(n)}; lst=b''.join(items[128*i+64:128*i+96]+items[128*i+32:128*i+64] for i in range(n))
    open('statement','wb').write(struct.pack('2Q',2*n,len(table)//32)+lst+table+bytes(32))
    for row,k,ns in cases():
        if row not in MINER: continue
        u='+'.join(f'{k}.{x}' for x in ns); d=u+'.top'; os.makedirs(d,exist_ok=True); open('reg.txt','w').write('net 1\nbranch 1\nleaf '+open(u+'.fd').read()+'\n')
        o=run([TOP+'/bin/compile-client',u+'.kf','tag',d+'/top.prog',13,*[29,20]*(k=='base')]).split('\n')[0]; c,h=struct.unpack('2I',open(d+'/top.prog','rb').read(8)); s=f"{row} {' '.join(ns)} | client: calls {num('calls',o):.0f} hints {num('hints',o):.0f} slots {num('slots',o):.0f}"
        with open(d+'/levels.tsv','w') as f:   # the tower's formats 0 and 1, with code lengths and grinding kept and the queries solved for the client's size
            for l in open(LV+'/levels.tsv'):
                x=l.split()
                if x[0]=='level' and x[1] in('top0','top1'):
                    g=int(x[1][3]); lv,R,l0,m,_,t,gq,gf,np,cd=map(int,x[2:])
                    if lv==0: seg=(4*c+h+(3>>g)+1<<g)+1; kk=256*seg; up=max(8,(seg-1).bit_length()-1)+17-l0
                    else: kk=-(-kk>>R)
                    a=way_values(2**128,R,l0+up,m,kk,np-3*cd,1<<gf-4,2+2*(R==8),True).A; t=next(t for t in range(1,999) if meets_target(m,a,t,gq))
                    f.write('\t'.join(map(str,['level',x[1],lv,R,l0+up,m,kk,t,gq,gf,np,cd]))+'\n')
        e=run(['python3',TOP+'/make_formats.py',d+'/levels.tsv',d+'/top.prog',d+'/top.fmt']); b=open(u+'.batch','rb').read(); open(u+'.cells','wb').write(b+b''.join(cell[b[64*i:64*i+32]] for i in range(n)))
        o=run([H+'/bin/base/block-proof','prove',d,'statement',u+'.block',u+'.cells'],RUNS='3').strip().split('\n')[-1]
        v=run([H+'/bin/base/block-proof','verify',d,'statement',u+'.block',9]).strip(); assert v.startswith('accepted'),o+v
        print(s,'| queries',*[l.split()[7] for l in open(d+'/levels.tsv') if 'top1' in l],'|',e+o,'|',v,flush=True)
globals()[cmd]()
