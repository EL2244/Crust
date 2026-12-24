# Toy on free terms, proofs free: chains obey the public rules on pairs and epochs only.
# Claim tested: on a chain with no stray form every true test equals the rule's verdict; control: the fee clause of a stray is dropped.
import random,collections
def mkplan(r,P):
    i=r.randint(0,2);acts=[('s',x) for x in r.sample('ABC',i)]+[('o',j) for j in range(4-i)]
    r.shuffle(acts);return dict(acts=acts,w=r.randint(0,2),A=('A',P))
def terms(P,pl,e,fee):
    ps=[(('nf',a[1],e),('nf',a[1],e+1)) if a[0]=='s' else (('cm',P,a[1]),('psi',P,a[1])) for a in pl['acts']]
    return ps,(('chg',P,pl['w']-fee) if fee<=pl['w'] else None)
def passes(chain):
    F=collections.defaultdict(set);yy=0
    for tx,A,e,f,ps,c,y in chain:
        ws=[t for p in ps for t in p]+[c]
        if len(set(ws))<len(ws) or y<yy or y not in(e,e+1): return False
        yy=y
        for p in ps:
            if p[0] in F[e] or p[1] in F[e+1]: return False
            F[y].add(p[y-e])
    return True
def play(r,mode):
    pl=[mkplan(r,P) for P in range(3)];shown=set();opn=set();co=set();rel=collections.defaultdict(list)
    for P,q in enumerate(pl):
        for a in q['acts']:
            if a[0]=='o' and r.random()<.4: opn.add(('cm',P,a[1]));shown.add(('psi',P,a[1]))
        if r.random()<.3: co.add(P);shown.add(q['A'])
    for _ in range(r.randint(1,5)):
        if r.random()<.7:
            P=r.randrange(3);e=r.randint(0,3);f=r.randint(0,pl[P]['w']);ps,c=terms(P,pl[P],e,f)
            rel[P].append((e,f));shown|={t for p in ps for t in p}|{c,pl[P]['A']}
        else: shown.add(('nf',r.choice('ABC'),r.randint(0,4)))
    isopen=lambda t:t in opn or (t[0]=='chg' and t[1] in co) or t[0]=='x'
    known=sorted(shown|opn|{('chg',P,v) for P in co for v in range(pl[P]['w']+1)})+[('x',i) for i in range(9)]
    chain=[];y=0
    for h in range(r.randint(1,3)):
        y+=r.randint(0,1);e=max(0,y-r.randint(0,1))
        if rel and r.random()<.75:
            P=r.choice(list(rel));e0,f=r.choice(rel[P])
            if r.random()<.6 and e0>=y-1: e=e0;y=max(y,e)
            if r.random()<.5: f=r.randint(0,3)
            tp,tc=terms(P,pl[P],e,f);ps=[tuple(t if t in known else r.choice(known) for t in p) for p in tp]
            c=tc if tc in known else r.choice(known);chain.append((P,pl[P]['A'],e,f,ps,c,y))
        else:
            pool=known if r.random()<.3 else [t for t in known if isopen(t)]
            chain.append((None,r.choice(pool),e,0,[(r.choice(pool),r.choice(pool))],r.choice(pool),y))
    if not passes(chain): return 'no chain'
    hd=lambda t:t in shown and not isopen(t)
    for tx,A,e,f,ps,c,y in chain:
        if tx is None:
            if any(hd(t) or t in opn for t in [A,c]+[t for p in ps for t in p]): return 'stray'
        else:
            tp,tc=terms(tx,pl[tx],e,f)
            if tp!=ps or (tc is not None and tc!=c): return 'stray'
            if tc is None and mode=='full': return 'stray'
    def facts(ch):
        L={};S=set();F=set()
        for h,(e,ps,c,y) in enumerate(ch):
            for p in ps: L.setdefault(p[0],h);S.add((e,p[0]));F.add((y,p[y-e]))
            if c: L.setdefault(c,h)
        v=[]
        for P,q in enumerate(pl):
            for t in [('cm',P,a[1]) for a in q['acts'] if a[0]=='o']+[('chg',P,x) for x in range(q['w']+1)]:
                if not isopen(t): v.append(L.get(t))
        for N in 'ABC':
            for f in range(6): v+=[(f,('nf',N,f)) in S,(f,('nf',N,f)) in F]
        return v
    true=facts([(e,ps,c,y) for tx,A,e,f,ps,c,y in chain])
    rule=facts([(e,[],None,y) if tx is None else (e,)+terms(tx,pl[tx],e,f)+(y,) for tx,A,e,f,ps,c,y in chain])
    rx=any(tx is not None and (e,f) not in rel[tx] for tx,A,e,f,ps,c,y in chain)
    return ('agree' if true==rule else 'WRONG VERDICT, no stray')+(' remix' if rx else '')
for m in ['no fee clause','full']:
    r=random.Random(11);print(m,dict(collections.Counter(play(r,m) for _ in range(300000))))
