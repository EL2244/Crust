# Which parameters each derived word reads, transitively, on the terms of the construction (H reads the net id by its tag block).
D={}
def d(name,*a,H=1): D[name]=set(['net'] if H else [])|{x for y in a for x in (D[y] if y in D else {y})}; return name
def build(shared,zs):
    D.clear(); d('s1','seed',H=0); d('s2','seed',H=0); lb=['label']+(['alg'] if shared else []); d('sk','s1','kind',*lb); d('r','sk','alg'); d('ask','s2','net','kind','alg',*lb,H=0); d('token key','ask'); d('leaf','r','token key')
    if shared: d('part','s1',*lb,'lz','thr','leaves'); d('vr',*lb,'lz','part')
    else: d('vr','sk')
    d('avk','thr','alg','d','leaves' if shared else 'leaf','vr'); d('tag','s1','kind','avk',*lb,'place','r','lz'); d('hk','vr'); d('hp','vr'); d('ik,ovk,xk','vr','ver'); X='ik,ovk,xk'
    d('index',X,'z_adr','tip'); d('beta,nk','vr','index'); d('pk','avk','beta,nk'); d('KEM keys',X); d('at',X,'index','pk')
    d('z','fresh',*(['signers','lam'] if zs else []),H=0); V=('br','C','lag','avk','lane','id','vb','cap','ex','inputs'); d('memo ck','hk','z',*V,'ver','payees'); d('xi','memo ck'); d('seed of note','xi','payees'); d('rest seed',X,'memo ck')
    d('ck','hk','z',*V,'seed of note','rest seed'); d('theta,s,tau,mask,rcm*,one-time seed','ck'); d('zeta','ck','j'); d('gamma','zeta','range'); d('gamma wide','zeta','j','signers','lam','range'); d('psi','ck'); d('rcm','seed of note','psi'); d('cm','rcm','psi')
    d('A','gamma wide' if shared else 'gamma','avk','ck'); d('KEM coin',X,'payees','cm','j'); d('record pad',X,'A'); d('filler','memo ck','A'); d('eta','ck','A'); d('ot','eta','token key'); d('token coins','s2','ot','tx','fresh'); d('proof coins','fresh','hp','statement','witness')
    d('xk1','vr'); d('mint index, rcm','xk1','d_mint'); d('mint mk','mint index, rcm','avk','mint id'); d('name','cm_in')
PAR='net kind alg d thr label lz leaves place br lam ver signers range j tx'.split()
for sh,zs in((0,0),(0,1),(1,0),(1,1)):
    build(sh,zs); print('shared' if sh else 'single','account; z reads signers and slots:',bool(zs))
    for k,v in D.items(): print('  %-38s misses: %s'%(k,' '.join(p for p in PAR if p not in v and (sh or p not in('lz','leaves','place','signers','thr')))), '| mint id' if k.startswith('mint index') and 'mint id' not in v else '')
