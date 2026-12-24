# replay.py : one seed, one fresh value. Equal view gives equal bytes; any change shares no 8 B block; lanes and nets do not cross. Run ../test.sh three-trees first.
import subprocess as sp,os,resource,shutil,product
from multiprocessing.dummy import Pool
os.chdir(os.path.dirname(os.path.abspath(__file__))); resource.setrlimit(resource.RLIMIT_STACK,(1<<26,1<<26))
R=dict(l.split()[:2] for l in open('shapes.txt')); C='../work/three-trees/'; T=C+'replay/'; B='../bin/three-trees/'; os.makedirs(T,exist_ok=True); S,S2=R['product-35692'],R['product-33562']
rd=lambda p:open(C+p,'rb').read(); w,v,s=rd('w'),rd('wa'),rd('wb'); L=len(w)//4; mix=lambda i,j:product.wit(rd('ca'),rd('cb'),11,v[i*len(v)//4:][:len(v)//4],s[j*len(s)//4:][:len(s)//4])
def prog(p,s):   # the verifier refuses the zero record, and writes the program all the same
    open(T+p,'w').close(); sp.run([B+'verifier',C+'c',s,'/dev/null','0','8',T+p],capture_output=True,check=False); assert os.path.getsize(T+p),'no program'; return dict(PROG=T+p,PIN=sp.run([B+'check',T+p,'-'],capture_output=True,text=True).stdout[4:68])
for n,x in('0',w[:L]),('1',mix(1,0)),('2',mix(0,1)): open(T+'w'+n,'wb').write(x)
def run(a):
    n,b,s,W,k,e=a; r=sp.run([B+b,C+'c',s,T+W,'1',T+n,str(k)],capture_output=True,env={**os.environ,'OMP_NUM_THREADS':'1','OMP_STACKSIZE':'64M',**e}); return open(T+n,'rb').read()[112:] if r.returncode==0 else None
def sh(a,b):
    if b is None: return 'refused'
    t={a[i:i+8] for i in range(len(a)-7)}; return 'EQUAL' if a==b else sum(b[i:i+8] in t and b[i:i+8].count(0)<3 for i in range(len(b)-7))
def rep(i,d): a,b=S.split(':'); x=a.split(','); x[i]=str(int(x[i])+d); return ','.join(x)+':'+b
P,P2=prog('pa',S),prog('pb',S2); N=[':1,1,0,2',':2,1,0,2',':1,2,0,2',':1,1,1,2',':1,1,0,0',':1,1,0,15']
J=[('again','prover_seeded',S,'w0',0,P),('parallel','prover_seeded',S,'w0',0,dict(P,OMP_NUM_THREADS='4')),('fresh','prover_seeded',S,'w0',1,P),('other first witness','prover_seeded',S,'w1',0,P),('other second witness','prover_seeded',S,'w2',0,P),('code','prover_test',S,'w0',0,P),('no pin','prover_seeded',S,'w0',0,{}),('other shape','prover_seeded',S2,'w0',0,P2),('program of other shape','prover_seeded',S,'w0',0,P2),('false pin','prover_seeded',S,'w0',0,dict(P,PIN='0'*64)),('second try','prover_test',S,'w0',0,dict(P,FAIL='1')),('three fail','prover_test',S,'w0',0,dict(P,FAIL='3')),('no net','prover_seeded',S.split(':')[0],'w0',0,{}),('lane 16','prover_seeded',S[:-1]+'16','w0',0,{})]+[('uncertified %d'%i,'prover_seeded',rep(i,d),'w0',0,{}) for i,d in((4,-1),(12,-1),(13,1),(14,-1),(21,-1),(25,-4))]
a=run(('a',)+J[0][1:]); o=Pool(4).map(run,J); print({j[0]:sh(a,x) for j,x in zip(J,o)},'second try against first',sh(o[5],o[10]))
d={0:1,1:-1,2:32,3:-1,4:1,5:1,6:-1,9:1,12:-1,13:1,14:-1,15:1,17:-1,18:32,19:-1,20:1,21:1,22:1,23:-1,24:-1,25:-4}; h=run(('h','prover_test',S,'w0',0,{})); print('one number moved',dict(zip(d,[sh(h,x) for x in Pool(4).map(run,[('m%d'%i,'prover_test',rep(i,x),'w0',0,{'TOY':'1'}) for i,x in d.items()])])))
Q=Pool(4).map(run,[('n%d'%i,'prover_seeded',S.split(':')[0]+x,'w0',0,{}) for i,x in enumerate(N)]); print('net, branch, chain, lane: shared',[sh(Q[i],Q[j]) for i in range(6) for j in range(i)])
def ac(i):
    p=prog('p%d'%i,S.split(':')[0]+N[i]); return ''.join(sp.run([B+'check',p['PROG'],p['PIN'],'r',T+'n%d'%j,'0'],capture_output=True,text=True).stdout[0] for j in range(6))
print('accept matrix',Pool(4).map(ac,range(6)))
for x in'','.dec','.tab':
    for e in'','.dec','.tab': shutil.copy(T+'pa'+e,T+'q'+e)
    with open(T+'q'+x,'r+b') as f: f.seek(999); b=f.read(1); f.seek(999); f.write(bytes([b[0]^1]))
    o=sp.run([B+'prover',T+'q',P['PIN']],input='',capture_output=True,text=True).stdout.strip(); print('changed file',x or 'program','pin differs' if o[:4]=='pin ' else o)
