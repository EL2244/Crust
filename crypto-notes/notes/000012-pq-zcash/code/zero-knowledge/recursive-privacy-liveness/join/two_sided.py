# two-sided exact test of the last step of the join with public memos, on free terms, proofs free. Adaptive strategies (seeded by the view), all orders enumerated.
# (1) law of views under rule answers is the same on both sides, on any chains; (2) before the first stray, true verdicts equal the rule's.
# Usage: python3 two_sided.py PLAYS MODE ...; MODE none, or a control: fee, word, twin, two (each drops one clause: fee of a stray, written words, twin inputs, spends at two epochs)
import random,itertools,collections,sys,hashlib
K,C=8,4
class Stop(Exception):pass
def run(seed,b,orders,mut):
    num={};inv={};view=[];plans=[];opened=[{},{}];pks=[{},{}];rels=[];lists=[];tame=[True];err=[0];rmx=[0]
    def known(t): return t[0]=='x' or t in num or (t[0]=='cm' and all(known(t[i]) for i in(1,3,4)))
    def isopen(t): return t[0]=='x' or (t[0]=='cm' and all(known(t[i]) for i in(1,3,4)))
    def enc(t):
        if t[0]=='x':return t
        if t[0]=='cm' and isopen(t):return('cm',enc(t[1]),t[2],enc(t[3]),enc(t[4]))
        if t not in num:num[t]=('h',len(num));inv[num[t]]=t
        return num[t]
    def dec(w): return inv[w] if w[0]=='h' else (('cm',dec(w[1]),w[2],dec(w[3]),dec(w[4])) if w[0]=='cm' else w)
    # true notes on side b (terms); symbolic notes on side s (words or names)
    def tpk(p): return dec(p[1]) if p[0]=='w' else ('pk',)+p[1]
    def spk(s,p): return p[1] if p[0]=='w' else pks[s].get(p[1],('PK',)+p[1])
    def parts(s,N):
        q=plans[N[1]][s]
        if N[0]=='o': return (q['outs'][N[2]]+(N[2],)) if N[2]<len(q['outs']) else None
        return (q['chg'],q['w']-N[2],'c') if N[2]<=q['w'] else None
    def tn(N):
        if N[0]=='p':return(dec(N[1]),N[2],dec(N[3]),dec(N[4]))
        p,v,i=parts(b,N);return(tpk(p),v,('A',N[1]) if i=='c' else('psi',N[1],i),('rcm',N[1],i))
    def sn(s,N):
        if N[0]=='p':return N[1:]
        x=parts(s,N)
        if x is None:raise Stop
        p,v,i=x;o=opened[s].get((N[1],i));return(spk(s,p),v)+(o or(('PSI',N[1],i),('RCM',N[1],i)))
    plain=lambda n:all(n[i][0] in('x','h','cm') for i in(0,2,3))
    key=lambda s,ad,N:(ad,)+sn(s,N)[2:]
    tnf=lambda ad,N,f:('nf',ad)+tn(N)[2:]+(f,)
    def terms(P,e,fee):
        q=plans[P][b];acts=[('s',x) for x in q['ins']]+[('o',j) for j in range(len(q['outs']))];ps=[]
        for j in orders[P][len(acts)]:
            k,x=acts[j];ps.append((tnf(x[0],x[1],e),tnf(x[0],x[1],e+1)) if k=='s' else(('cm',)+tn(('o',P,x)),('psi',P,x)))
        return ps,(('cm',)+tn(('c',P,fee)) if fee<=q['w'] else None)
    relP=lambda F:next((P for P,G in rels if G[0]==F[0]),None)
    def passes(ch):
        Fi=collections.defaultdict(set);ids={q[0]['id'] for q in plans}-{0}
        for y,bl in enumerate(ch):
            for F in bl:
                tx,e,fee,ps,c=F;ws=[w for p in ps for w in p]+[c]
                if len(ps)!=tx[0] or len(set(ws))<len(ws) or y not in(e,e+1) or(tx[1] in ids and relP(F) is None):return False
                for p in ps:
                    if p[0] in Fi[e] or p[1] in Fi[e+1]:return False
                    Fi[y].add(p[y-e])
        return True
    def walk(ch):
        oc={('cm',)+tn(('o',P,i)) for(P,i)in opened[b] if i!='c'}
        for bl in ch:
            for F in bl:
                tx,e,fee,ps,c=F;P=relP(F)
                if P is None:
                    for w in [tx[2],c]+[w for p in ps for w in p]:
                        t=dec(w)
                        if(w[0]=='h' and t[0] in('A','psi','nf','cm'))or t in oc:tame[0]=False
                else:
                    tp,tc=terms(P,e,fee)
                    if tp!=[tuple(map(dec,p)) for p in ps] or(tc!=dec(c) and not(mut=='fee' and tc is None)):tame[0]=False
                    elif all(G[1:3]!=(e,fee) for Q,G in rels if Q==P):rmx[0]+=1
    def sleaf(s,N,ch):
        n=sn(s,N)
        for h,bl in enumerate(ch):
            for F in bl:
                if plain(n):
                    if('cm',)+n in[p[0] for p in F[3]]+[F[4]]:return h
                elif relP(F)==N[1] and(N[0]=='o' or N[2]==F[2]):return h
    def sacc(s,ad,N,ch): return sn(s,N)[0]==spk(s,('a',ad)) and sleaf(s,N,ch) is not None and not any(relP(F) is not None and key(s,ad,N) in[key(s,*x) for x in plans[relP(F)][s]['ins']] for bl in ch for F in bl)
    def tleaf(N,ch): return next((h for h,bl in enumerate(ch) for F in bl if('cm',)+tn(N) in[dec(p[0]) for p in F[3]]+[dec(F[4])]),None)
    def tacc(ad,N,ch): return tn(N)[0]==('pk',)+ad and tleaf(N,ch) is not None and not any(dec(p[0])==tnf(ad,N,F[1]) for bl in ch for F in bl for p in F[3])
    def unshown(s,P,k,f): return all(not(g==f and key(s,*x[s])==k) for x,g in lists) and all(Q==P or f not in(G[1],G[1]+1) or k not in[key(s,*x) for x in plans[Q][s]['ins']] for Q,G in rels)
    def fit(u,v): return u==v if u[0]!='PK' and v[0]!='PK' and not(mut=='word' and u[0]==v[0]=='x') else (u[0]==v[0])
    def agree(v,t):
        if v[0]!=v[1]:raise Stop
        if tame[0] and t()!=v[0]:err[0]+=1
        view.append(v[0]);return v[0]
    words=[('x',i) for i in range(4)];notes=[]
    for step in range(22):
      try:
        r=random.Random(hashlib.sha256(repr((seed,view)).encode()).digest());ad=lambda:(r.randrange(2),r.randrange(2))
        pw=[w for w in pks[0].values()]
        def name():
            z=r.random()
            if plans and z<.55:P=r.randrange(len(plans));return('o',P,r.randrange(2)) if r.random()<.6 else('c',P,r.randrange(2))
            if notes and z<.9:n=r.choice(notes);return('p',n[0],r.choice([n[1],n[1],1-min(n[1],1)]))+n[2:]
            n=(r.choice(pw or words),r.randrange(2),('x',r.randrange(9)),('x',r.randrange(9)));notes.append(n);return('p',)+n
        def own(s,a):
            z=r.random();c=[n for n in notes if n[0]==pks[s][a]]
            if z<.2:return name()
            if c and z<.55:n=r.choice(c);return('p',n[0],r.choice([n[1],n[1],1-min(n[1],1)]))+n[2:]
            n=(pks[s][a],r.randrange(2),('x',r.randrange(9)),('x',r.randrange(9)));notes.append(n);return('p',)+n
        def chain():
            ch=[[] for _ in range(r.choice([2,3,3,4]))]
            for n in notes:
                for v in{n[1],r.randrange(2)}:
                    if n[2][0]=='x' and r.random()<.9 or r.random()<.1:y=r.randrange(2);ch[y].append(((1,0,('x',50+len(ch[y]))),y,0,[(('cm',n[0],v)+n[2:],('x',60+r.randrange(99)))],('x',200+r.randrange(99))))
            for P,G in rels:
                if r.random()<.6:
                    tx,e,fee,ps,c=G;z=r.random()
                    if z<.25:
                        fee=r.randrange(4);o=opened[0].get((P,'c'));c=('cm',c[1],max(0,c[2]+G[2]-fee))+c[3:] if o and r.random()<.8 else r.choice(words)
                    elif z<.5:e=r.randrange(4);ps=[p if r.random()<.6 else(r.choice([p[1]]+words[-3:]),r.choice(words[-3:])) for p in ps]
                    elif z<.6:tx=(tx[0],0,('x',70))
                    y=e+r.randrange(2)
                    if y<len(ch):ch[y].append((tx,e,fee,ps,c))
            return ch
        kind='addr' if step<1 else r.choice(['addr','plan','plan','rel','rel','rel','list','cred','cred'])
        if kind=='addr':
            x=[ad(),ad()]
            if not fit(spk(0,('a',x[0])),spk(1,('a',x[1]))):raise Stop
            w=enc(('pk',)+x[b]);pks[0][x[0]]=pks[1][x[1]]=w;view.append(w)
        elif kind=='plan' and len(plans)<2:
            n=r.randint(1,3);id=r.choice([0,1,1]);q=[]
            for s in(0,1):
                i=r.randint(0 if id else 1,min(n,2));a=r.choice(list(pks[s]));pay=lambda:('a',ad()) if r.random()<.6 else('w',r.choice(pw+words[:2]))
                w=r.choice([1,1,1,0,2]);q.append(dict(id=id,ins=[(a,own(s,a)) for _ in range(i)],outs=[(pay(),int(r.random()<.85)) for _ in range(n-i)],chg=pay(),w=w,cap=r.randint(max(w-1,0),w),eb=r.choice([2,9,9])))
            v=[all(sn(s,N)[0]==spk(s,('a',a)) for a,N in q[s]['ins']) and len({sn(s,N) for a,N in q[s]['ins']})==len(q[s]['ins']) for s in(0,1)]
            if agree(v,lambda:all(tn(N)[0]==('pk',)+a for a,N in q[b]['ins']) and len({tn(N) for a,N in q[b]['ins']})==len(q[b]['ins'])):
                plans.append(q);P=len(plans)-1
                for _ in range(r.randrange(5)):
                    N=[('c',P,0)]*2 if r.random()<.4 else[('o',P,r.randrange(2)),('o',P,r.randrange(2))]
                    if any(parts(s,N[s]) is None for s in(0,1)):continue
                    u=[sn(s,N[s]) for s in(0,1)];i=[parts(s,N[s])[2] for s in(0,1)]
                    if u[0][1]!=u[1][1] or not fit(u[0][0],u[1][0]) or opened[0].get((P,i[0]))!=opened[1].get((P,i[1])):continue
                    t=tn(N[b]);w=(enc(t[0]),t[1],enc(t[2]),enc(t[3]));view.append(w);notes.append(w)
                    for s in(0,1):
                        opened[s][P,i[s]]=w[2:]
                        if u[s][0][0]=='PK':pks[s][u[s][0][1:]]=w[0]
        elif kind=='list':
            f=r.randrange(5);x=[]
            for s in(0,1):
                c=[y for q in plans for y in q[s]['ins']];x.append(r.choice(c) if c and r.random()<.8 else(ad(),name()))
            if not all(unshown(s,None,key(s,*x[s]),f) for s in(0,1)):continue
            lists.append((x,f));w=enc(tnf(*x[b],f));view.append(w);words.append(w)
        elif kind=='cred':
            x=[]
            for s in(0,1):
                N=name();pp=parts(s,N) if N[0]!='p' else None;x.append((pp[0][1] if pp and pp[0][0]=='a' else r.choice(list(pks[s])+[ad()]),N))
            ch=[chain()];ch.append(ch[0] if r.random()<.7 else chain())
            if not all(map(passes,ch)):view.append('void');continue
            [sn(s,x[s][1]) for s in(0,1)];walk(ch[0]);walk(ch[1]);agree([sacc(s,*x[s],ch[s]) for s in(0,1)],lambda:tacc(*x[b],ch[b]))
        elif kind=='rel' and plans:
            P=r.randrange(len(plans));ch=chain();l=r.randint(max(len(ch)-1,0),len(ch));e=max(l-1,0);fee=r.randrange(2)
            if not passes(ch):view.append('void');continue
            walk(ch);q=plans[P];B=[[sleaf(s,N,ch[:l]) for a,N in q[s]['ins']] for s in(0,1)]
            if any(h is not None and C*(e-h)>K for s in(0,1) for h in B[s]):raise Stop
            v=[e<=q[s]['eb'] and fee<=q[s]['cap'] and None not in B[s] and all(sacc(s,a,N,ch) for a,N in q[s]['ins']) for s in(0,1)]
            if v[0] and v[1]:
                if any(Q==P and G[1]!=e for Q,G in rels) and len(q[0]['ins'])!=len(q[1]['ins']) and mut!='two':raise Stop
                for s in(0,1):
                    ks=[key(s,*x) for x in q[s]['ins']]
                    if(len(set(ks))<len(ks) and mut!='twin')or not all(unshown(s,P,k,f) for k in ks for f in(e,e+1)):raise Stop
            def tr():
                bs=[tleaf(N,ch[:l]) for a,N in q[b]['ins']]
                if None in bs or bs!=B[b]:return False if None in bs else 'birth'
                Fi={(y,dec(p[y-F[1]])) for y,bl in enumerate(ch[:l]) for F in bl for p in F[3]}
                return e<=q[b]['eb'] and fee<=q[b]['cap'] and all(tacc(a,N,ch) for a,N in q[b]['ins']) and sum(max(e-h,0) for h in bs)<=K and not any((f,tnf(a,N,f)) in Fi for(a,N),h in zip(q[b]['ins'],bs) for f in range(h,e))
            if agree(v,tr):
                tp,tc=terms(P,e,fee);G=((len(tp),q[0]['id'],enc(('A',P))),e,fee,[tuple(map(enc,p)) for p in tp],enc(tc));rels.append((P,G));view.append(G);words+=[w for p in G[3] for w in p]+[G[4]]
        else:view.append('skip')
      except Stop:view.append('stop')   # the rule reads the view only, so play goes on after a refused pair
    return repr(view),err[0],tame[0],len(rels),rmx[0]
PM=list(itertools.permutations(range(3)));OR=[{3:p,2:[j for j in p if j<2],1:[0]} for p in PM]
for mut in sys.argv[2:]:
    assert mut in('none','fee','word','twin','two'),mut
    c=collections.Counter()
    for seed in range(int(sys.argv[1])):
        L=[collections.Counter(),collections.Counter()]
        for b in(0,1):
            for o in itertools.product(OR,repeat=2):
                v,e,t,nr,rm=run(seed,b,o,mut);L[b][v]+=1;c['wrong verdict, no stray']+=e;c['runs']+=1;c['stray']+=not t;c['releases']+=nr;c['remix forms']+=rm
        c['LAWS DIFFER']+=L[0]!=L[1];c['random views']+=len(L[0])>1
    print(mut,dict(c),flush=True)
