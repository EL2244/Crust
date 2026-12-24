# mutants.py: mutants of the validator text (ledger.py, primitives.py's reader), run against the stub suites but host and founding, single_terms.py, edges.py, edges_bytes.py, reorg_seam.py and both ends of life
import re,ast,copy,os,shlex,subprocess,shutil,sys,glob
from concurrent.futures import ThreadPoolExecutor as TP
H=os.path.dirname(os.path.abspath(__file__))+'/'; B=H+'build/'; os.environ.setdefault('LD',B+'lib'); M=[]; os.makedirs(B+'mu/0',exist_ok=True); [shutil.copy(f,B+'mu/0') for f in glob.glob(H+'*.py')+[H+'../../../wallets/pool-relay-flooding/pool.py']]
def gen(fn):
    src=open(H+fn).read(); T=ast.parse(src); calls=[n for n in ast.walk(T) if isinstance(n,ast.Call) and getattr(n.func,'id','') in('need','must')]
    for ci,c in enumerate(calls):
        k=1 if c.func.id=='need' else 0; e=c.args[k]; alts=[('del',ast.Constant(True))]
        if isinstance(e,ast.BoolOp) and isinstance(e.op,ast.And):
            alts=[]
            for i in range(len(e.values)): x=copy.deepcopy(e); x.values[i]=ast.Constant(True); alts.append(('drop '+ast.unparse(e.values[i]),x))
        cm=[n for n in ast.walk(e) if isinstance(n,ast.Compare)]
        for j,n in enumerate(cm):
            for o in range(len(n.ops)):
                sw={ast.Lt:ast.LtE,ast.LtE:ast.Lt,ast.Gt:ast.GtE,ast.GtE:ast.Gt}.get(type(n.ops[o]))
                if sw: x=copy.deepcopy(e); y=[q for q in ast.walk(x) if isinstance(q,ast.Compare)][j]; y.ops[o]=sw(); alts.append(('edge '+ast.unparse(y),x))
        for nm,x in alts:
            old=c.args[k]; c.args[k]=x; M.append((fn,'L%d %s %s'%(c.lineno,ast.unparse(c.args[0]) if k else 'must '+ast.unparse(old)[:50],nm),ast.unparse(T))); c.args[k]=old
def txt(fn,a,b): s=open(H+fn).read(); s.count(a) or sys.exit('MISSING '+a); M.append((fn,'txt %s -> %s'%(a,b),s.replace(a,b,1)))
gen('ledger.py'); gen('primitives.py')
for k in re.findall(r'\b([A-Z]+)=(\d+)(?=[,)])',open(H+'config.py').read().split('\n')[4])[4:]: txt('config.py','%s=%s'%k,'%s=%d'%(k[0],int(k[1])+1))
for k in dict.fromkeys(re.findall(r'\b(?:r|u|ru|\))\.([A-Z]+)\b',open(H+'ledger.py').read())): s=open(H+'ledger.py').read(); M.append(('ledger.py','use of '+k+' + 1',re.sub(r'((?:P\.ru|ru\(t\)|ru\(s\.t\)|RU\[s\.br-1\]|\br|\bu)\.%s)\b'%k,r'(\1+1)',s))); M[-1][2]!=s or sys.exit('MISSING use of '+k)
for a,b in [('ROOM=1<<14','ROOM=1<<15'),('SCAP=1<<14','SCAP=1<<15')]: txt('config.py',a,b)
for a,b in [('(BD or[Z32])[-1]+',''),("le(b['t0'],4)+",''),("' QM'.index(b['stage']),",''),("J(le(k,2) for k in b['K'])+",''),('J(le(r[k]) for k in RN)+',''),('B.t+1,B.t','0,B.t'),('(t+1)*(not a and','(t+2)*(not a and'),('(not a and on','(on'),('e[:32]+bytes(8)','e[:32]+e[36:44]'),('B.out+B.mint))','B.mint))'),('t%E<LAG','t%E<=LAG'),(' and era(t)<1024',''),('*isQ(t))','*1)'),('s.job=None; y=','y='),('+ctm(S,B.t)',''),('w+=-(-w//32)','w+=w//32'),('r.leb(1<<19)','r.leb(1<<20)'),('r.leb(1<<20) if x','r.leb(1<<21) if x'),('hc(13,BD[s.br-1]+raw','hc(13,raw'),('d.dp-=f.vbal+f.fee','d.dp-=f.vbal'),('d.dp+=sum(x[2] for x in B.mint)','d.dp+=2*sum(x[2] for x in B.mint)'),("+BD[s.br-1]+le(s.n|s.R<<16,4)","+le(s.n|s.R<<16,4)"),("le(s.n|s.R<<16,4)+le(s.vbal","le(s.n,4)+le(s.vbal"),("+le(s.vbal%2**64)+fm","+fm"),("fm(le(s.exp)+s.tp","fm(s.tp"),("+J(s.a)+J(s.cm[1:])+J(s.lam)))","+J(s.cm[1:])+J(s.lam)))"),("+J(s.cm[1:])+J(s.lam)))","+J(s.lam)))"),("+J(s.lam)))","))"),("s.core+rt+zd","s.core+rt"),("s.core+rt+zd","s.core+zd"),("s.aps,J(s.ts)","s.aps"),("s.aps,J(s.ts)","J(s.ts)"),("i%256,v),y)","0,v),y)"),("alm(t-MD,i)","alm(t-MD,0)"),("alm(t-MD,i)","alm(0,i)"),("s.ut.update(sp); ",""),("s.pool-=dp; ",""),("s.F[era(s.t)].pop(nm); ",""),("; del s.mi[s.t]",""),("; del s.A[s.t]",""),("s.R[y-1:],",""),(",s.W[y:]",""),("[x.end() for x in R]; ",""),("; r.end(); must(len(Ls)","; must(len(Ls)"),("x.ty,[i and i[:3] for i in x.inf],x.r[0]","x.ty,[i and i[:3] for i in x.inf],x.r"),("if k>=(e or 0)","if k>(e or 0)"),("s.tp[2:40]","s.tp[2:36]"),("s.tp[2:40]","s.tp[2:34]"),("t+MD<2**DT and ",""),("era(t+MD)<1023","era(t)<1023"),("f.aps[g] if g<f.R","f.aps[g] if g<min(f.R,2)"),("f.stubs[g>>P.sd]","f.stubs[0]")]: txt('ledger.py',a,b)
txt('proofs.py',"need('ftab',nrc(R)==nr); ",''); txt('proofs.py','f*(f>2)','f*(f>1)'); txt('primitives.py','(l+LA-1)//E','(l+LA-2)//E'); txt('primitives.py','(l+LA-1)//E','(l+LA)//E'); txt('primitives.py','max(l-LAG,0)','max(l-LAG+1,0)')
R=[('BR=0:M:2+64+128 SEC=caps','suite'),('BR=0:Q:64 SEC="caps clear"','suite'),('','rivals'),('BR=0:M:64 SEC=validator','suite'),('BR=0:Q:64 SEC=validator','suite'),('BR=0:M:64 SEC="relation device windows misc once"','suite'),('BR=0:M:64 SEC=honest','suite'),('BR=0:Q:64 BIG=20 SEC="honest relation windows"','suite')]+[('BR=%s SEC=branch'%b,'suite') for b in('0:Q:64,40:M:64','0:Q:64,49:M:64','0:M:64,40:M:128','0:M:2,54:M:4','0:Q:64,40:Q:64:PRC=2:NSEAL=2')]+[('','steps'),('RUNS=30','walks'),('RUNS=30 BR=0:Q:64,18:M:64','walks'),('','end_of_life'),('PF=Q','end_of_life')]
def run(d,e,p): r=subprocess.run('%s timeout 400 %s %s 2>&1'%(e,shlex.quote(sys.executable),p if ' ' in p else p+'.py'),shell=True,cwd=d,capture_output=True,text=True); return r.stdout,r.returncode
def bad(o,rc,p,base): return rc or 'Traceback' in o or '\nFAIL' in '\n'+o or 'FAILED' in o or(p in('steps','end_of_life','rivals') and re.sub('[0-9]+','',o)!=re.sub('[0-9]+','',base)) or (p=='walks' and 'events 0' not in o) or (p[:5]=='edges' and 'all as named' not in o)
if len(sys.argv)<2: R=[('FL=300 BIG=70 '+a,b) for a,b in R[:14]+R[-1:]]+[('','single_terms'),('','edges.py M'),('','edges.py Q'),('','edges_bytes.py M'),('TREE=1','end_of_life'),('','reorg_seam')]
else: R=eval(os.environ['RR'])
BASE=[run(B+'mu/0',*r) for r in R]; print('base',[bool(bad(*b,r[1],b[0])) for b,r in zip(BASE,R)],len(M),flush=True); any(bad(*b,r[1],b[0]) for b,r in zip(BASE,R)) and sys.exit('the suites fail on the unaltered source')
def one(i):
    fn,nm,s=M[i]; d=B+'mu/%s%d'%(os.environ.get('TG',''),i+1); os.makedirs(d,exist_ok=True); [shutil.copy(f,d) for f in glob.glob(B+'mu/0/*.*')]; open(d+'/'+fn,'w').write(s)
    for r,b in zip(R,BASE):
        if bad(*run(d,*r),r[1],b[0]): o='kill %d %s | %s'%(i,nm,r); break
    else: o='LIVE %d %s'%(i,nm)
    shutil.rmtree(d); return o
for o in TP(int(os.environ.get('J',2))).map(one,map(int,sys.argv[1:]) if sys.argv[1:] else range(len(M))): print(o,flush=True)
print('end')
