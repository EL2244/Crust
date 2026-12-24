#!/usr/bin/env python3
# Is the equality pattern of all released words a function of the leak L that Theorem B lists (flat-ledger-theorems, Section 5)?
# Random scripts with forks, dropped releases, repeated randomness and delegated proofs; the only versions made by others are gifts.
# usage: release_pattern.py SCRIPTS rule|mutant..
import ledger as L, random, copy, hashlib, sys
class PR:
    def __init__(s,*k): s.k=repr(k).encode();s.i=0
    def __call__(s,n): s.i+=1;return hashlib.shake_256(s.k+bytes([s.i&255,s.i>>8])).digest(n)
def run(seed,mut):
    L.M.clear();L.M.update(mut);r=random.Random(seed);L.R=PR('w',seed);A=[L.Acct(),L.Acct()];C=L.Ch()
    assert C.blk([L.form(C,L.gift(A[a])) for a in (0,0,0,1)]);CH=[C];P={};RL=[];T=[];OW=[];OK=set();ref=dup=0;pl={}
    for st in range(110):
        C=r.choice(CH[-3:]);mv=r.random()
        if mv<.25:
            a=r.randrange(2);N=[n for n in L.scan(C,A[a]) if L.live(C,n) and n['v']>=3]
            if not N: continue
            N=r.sample(N,min(len(N),r.choice((1,2))));fr=r.randrange(2);vo=r.choice((0,1,3));lm=r.choice((12,40))
            if sum(n['v'] for n in N)<vo+2: continue
            key=(a,fr,tuple(sorted(n['c'] for n in N)),vo,lm);ck=key[:2] if 'noreq' in mut else key[:4] if 'nolm' in mut else key
            L.R=PR(A[a].hk,'plan',ck);N=sorted(N,key=lambda n:n['c'])+[dict(re=0,v=0)]*(2-len(N))
            if L.R(1)[0]&1: N=N[::-1]
            p=L.plan(A[a],N,[(A[1-a].to(1),vo,None)],lmax=lm,kem=b'k'*16 if 'etak' in mut else None);P[key]=p
            if r.random()<.2: OW+=p[1]['ow'];OK.add(key)      # Job: the prover keeps both ow
        elif mv<.6 and P:
            key=r.choice(list(P));p=P[key];l=r.randrange(max(1,C.t-L.LA+1),C.t+1);fee=r.choice((1,2));fr=r.randrange(2);x=L.ix(l);cr={n['c'] for n in L.scan(C,A[key[0]])}
            if l>p[1]['lmax'] or any(i['re'] and not(i['c'] in cr and L.live(C,i) and C.where(i['c'][:L.OM],l)) for i in p[1]['in']): ref+=1;continue
            stm=(l,fee,C.nt(l)[1][-1][0],tuple(L.filef(C.F.get(f,()))[1][-1][0] for f in range(x)))
            L.R=PR(A[key[0]].hk,'rel',fr,key,stm if 'nostm' not in mut else 0);f=L.form(C,p,fee,l);assert L.rel(C,*f);RL.append(f);b,pt,w=f
            rs=(key,fr,stm if 'prefix' not in mut else (id(C),l,fee))
            T+=[(('a',key),b['a']),(('B',key),pt['B']),(('cm',key),b['cm'][0]),(('e',key),b['memo'][0][0][1]),(('we',key),b['memo'][1]),(('cF',key,fee),b['cF']),(('nu',rs),pt['nu']),(('ct',rs),pt['ct'])]
            for j,i in enumerate(w['in']):
                T.append((('wr',rs,j),pt['wr'][j]))
                if i['re']: pl.setdefault((i['c'],x),set()).add(i['pos'])
                for d,y in enumerate(pt['y'][j]): T.append((('y',i['c'] if i['re'] else (key,j),x+d) if d<=L.pb(l) else ('extra',rs,j),y))
        elif mv<.8 and C.t<24:
            c=[f for f in RL if f[0]['l']<=C.t];r.shuffle(c)
            any(C.blk([f]) for f in c[:3]) or C.idle(1);dup+=C.dup()
        elif mv<.86 and C.t<22: C.idle(1)
        elif mv>.95: CH.append(copy.deepcopy(C))
    s2v={};v2s={};bad=dup
    for s,v in T: bad+=s2v.setdefault(s,v)!=v;bad+=v2s.setdefault(v,s)!=s
    for s,v in s2v.items():       # a past prover tests outputs of plans that it did not prove
        if s[0] in('cm','cF') and s[1] not in OK: bad+=any(v==L.cmf(k,P[s[1]][0]['a'],int(s[0]=='cm'),u) for k in OW for u in range(41))
    return bad>0,len(RL),len(T)-len(s2v),ref,sum(len(v)>1 for v in pl.values())
for m in [tuple(x for x in (a,) if x!='rule') for a in sys.argv[2:]]:
    o=[run(s,set(m)) for s in range(int(sys.argv[1]))];print(m or 'rule','scripts off pattern',sum(x[0] for x in o),'releases',sum(x[1] for x in o),'repeats',sum(x[2] for x in o),'refused',sum(x[3] for x in o),'moved inputs',sum(x[4] for x in o),flush=True)
