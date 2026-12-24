# deletions.py ledger|once|privacy|flat [SCALE]: deletes one rule (or one set, a+b) at a time and plays the family's games in turn until one reports an event or a mismatch.
# deletions.py aimed: plays one attack against each rule or set that those runs leave idle, and fails if it wins with fewer deletions too.
import ast,os,re,sys,collections,itertools,multiprocessing as mp,subprocess
FAM=dict(ledger=('ledger proofs validator device objects events adversary moves founding',[('moves',60),('aimed',20),('aimed_caps',60),('aimed_caps',60,'tight=1'),('aimed',20,'joiner=1'),('founding',60)]),
 once=('pay_once pay_once_forks',[('pay_once',1500),('pay_once_forks',3000)]),
 privacy=('real simulator ideal privacy privacy_unsound privacy_marks lucky_guesses privacy_depth',[('privacy_objects',100,'byquery=1'),('privacy_parts',60),('privacy',100,'meet=1'),('privacy_depth',10),('privacy_marks',300),('privacy_unsound',1000,'open=.97','eras=1'),('invariant',60,'open=.96'),('lucky_guesses',400,'open=.7')]),
 flat=('flat_ledger flat_privacy',[('flat_privacy',700)]))
SETS=dict(ledger='tape.req+tape.k tape.req+tape.m tape.req+tape.bid tape.req+tape.g A.id0+A.real A.inkd+A.inkeys B.g+B.n m.br+a.ty O.fail+O.again V1.floor+V1.fee V1.vbal+V11.pool Z.key+Z.g G:B.idx G:B.l G:Tr.ripe G:Tr.sig G:V1.Rlo G:V1.br G:V1.exp G:V10.bytes G:V10.groups G:V10.nodes G:V10.room G:V10.seals G:V10.slow G:V10.t G:V10.time',once='',privacy='ck0.cv+tape.req ck1.x+ck1.wit H.B+H.list H.dev+H.name k.Y+k.g P.bpk+P.blb rel.l+rel.roots s.m+s.th',flat='h.a+h.cm')
def keys(fam):      # the screen tests F.name, F.t, F.N, F.cmp are deleted in founding.py
    src=''.join(open(f+'.py').read() for f in FAM[fam][0].split())
    ks=set(re.findall(r"on\(['\"]([\w.']+?)['\"]\)",src))|set(re.findall(r",'([A-Za-z0-9]+\.[A-Za-z0-9']+|V\d+)'\)",src))
    if fam=='ledger': ks|={'tape.'+k for k in 'k m bid req g'.split()}|set(re.findall(r"'(A\.\w+)'",src))|{'m.'+k for k in re.findall(r"\bs\('(\w+)',",src)}
    if fam=='privacy': ks|={'ck0.'+k for k in 'par n ins outs signers bids lent vbal exp tp cv w cap lmax br build fr'.split()}|{'ck1.'+k for k in 'ty build fr x wit'.split()}|{'rel.'+k for k in 'l roots fee build fr tr'.split()}|{'P.meet','P.term'}
    return sorted(k for k in ks if not k.startswith(('Dev.','Dbl.','Lost.','Res.','fmt')) and k not in('A.depkey',)*(fam!='ledger')+('F.name','F.t','F.N','F.cmp'))
def play(mod,n,k,opts):      # first seed with an event; a script that raises an exception is skipped, and never counts as an event
    import importlib,ledger; M=importlib.import_module(mod); ledger.w.cnt=collections.Counter()
    for x in opts: ledger.OPT[x.split('=')[0]]=ast.literal_eval(x.split('=')[1])
    ledger.OPT['gskip']=[x[2:] for x in k.split('+') if x[:2]=='G:']; ledger.OFF.update(k.split('+'))      # G: the rule is dropped from the guard of Frz only
    for sd in range(n):
        try: s=M.play(sd)
        except Exception: continue
        if s.win: return '%s %d %s'%(mod,sd,','.join(sorted(s.win)))
    return ''
def one(a):
    fam,sc,k=a
    for mod,n,*o in FAM[fam][1]:
        r=subprocess.run([sys.executable,__file__,'-',mod,str(max(1,int(n*sc))),k,*o],capture_output=True,text=True).stdout.strip()
        if r: return k,r
    return k,''
def aim(a):      # the first win with the rules of k off, and the smaller sets under which the attack wins too
    k,mod,n,*o=a; p=k.split('+'); run=lambda off: subprocess.run([sys.executable,__file__,'-',mod,str(n),off,'case=%r'%k,*o],capture_output=True,text=True).stdout.strip()
    return k,run(k),[x for i in range(len(p)) for x in map('+'.join,itertools.combinations(p,i)) if run(x)]
def aimed():
    cases=lambda f: re.findall(r"'([^']+)'",''.join(re.findall(r'@case\((.*)\)',open(f+'.py').read())))
    L=[(k,f,n) for f,n in (('aimed_rules',5),('aimed_privacy',30)) for k in cases(f)]+[(k,'aimed_once',200) for k in ('O.fin','W.shallow')]+[(k,'privacy',30,'meet=1') for k in 'A.ek A.ipar A.noprove A.ppar'.split()]
    with mp.Pool(int(os.environ.get('PROCS',2))) as p: R=p.map(aim,L,1)
    idle=[k for f in ('deletions_ledger','deletions_once','deletions_privacy','flat') for l in open(f+'.out') if l[:4]=='idle' for k in l.split()[1:]]
    for k,r,_ in R:
        if k in idle or '+' in k: print('bites',k,r) if r else print('fails',k)
    for k in idle:
        if not re.search('[+:]',k) and not any(k==x and r for x,r,_ in R): print('kept',k,'alone')
    bad=[(k,x) for k,_,x in R if x]; bad and sys.exit('wins with fewer deletions: %s'%bad)
if __name__=='__main__':
    if sys.argv[1]=='aimed': aimed(); sys.exit()
    if sys.argv[1]=='-': print(play(sys.argv[2],int(sys.argv[3]),sys.argv[4],sys.argv[5:])); sys.exit()
    fam=sys.argv[1]; sc=float(sys.argv[2]) if sys.argv[2:] else 1; L=keys(fam); T=SETS[fam].split()
    with mp.Pool(int(os.environ.get('PROCS',2))) as p: R=dict(p.map(one,[(fam,sc,k) for k in ['']+L+T],1))
    print('all rules:',R[''] or 'no event')
    for k in L+T:
        if R[k]: print('bites',k,R[k])
    I=[k for k in L if not R[k]]; J={x for k in T if R[k] and not any(R.get(y) for y in k.split('+') if y!=k) for x in k.removeprefix('G:').split('+')}&set(I)
    print('idle',*[k for k in L+T if not R[k]]); print(fam,len(L),'rules:',len(L)-len(I),'bite alone,',len(J),'in a set of rules idle alone or in the guard,',len(I)-len(J),'not')
