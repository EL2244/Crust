# Order of the hops on the call graph of random plays (argument: plays; ROW: mode; openings right after the plan).
# A masked word reads pad and text until its pad is replaced and read once.
import collections, sys
from memo_pairs import *
def hops(P,W_,K):
    v=lambda t,i,ok=lambda a,k:True:(t,i,ok); src=lambda *ts:lambda a,k:k in W_.call and W_.call[k][0] in ts; rl=lambda *r:lambda a,k:a[-1]%8 in r
    kk=lambda n:lambda a,k:k in W_.call and W_.call[k][0]=='mkey' and W_.call[k][1][2:]==(n,0) and W_.call[k][1][0] in W_.vrs
    return [('seed',[v('base',0),v('eo',0)]),('s1',[v('acct',0,src('base'))]),('s2',[v('ask',0)]),('sk',[v('key',0,src('acct'))]),('part',[v('vr',2)]),('vr',[v('key',0),v('hv',0),v('mkey',0,lambda a,k:k in W_.vrs)]),
     ('hk',[v('co',0),v('ck',0)]),('ck',[v('sco',0,src('ck'))]),('fil',[v('sco',0,src('sco'))]),('ik',[v('mkey',0,kk(0))]),('ovk',[v('kcoin',0),v('mpad',0,rl(1,2))]),('xk',[v('mkey',0,kk(2)),v('sco',0,kk(2)),v('mpad',0,rl(4))]),('KEM',None),
     ('ss',[v('mpad',0,rl(5))]),('mu',[v('mpad',0,rl(0,6,7))]),('eta1',[v('al',0),v('tk',0,src('eta'))]),('eta',[v('u',0)]),('th',[v('sq',0)]),('nk',[v('nk',0),v('mk',0)]),('hn',[v('pk',1)]),('mk',[v('ka',0)]),('chi',[v('nf',0)]),('ze',[v('rng',0)]),('ga',[v('rk',0)]),('rk',[v('cell',0)]),('s',[v('pad',1)]),
     ('xi',[v('seed',0),v('mpad',0,rl(3))]),('sd',[v('rcm',0)]),('rcm',[v('own',0)]),('kap',[v('cm',0)])]
def run(seed,perm,cnt):
    W_=World(seed); P,X=W_.P,W_.X; R=random.Random(seed); W_.vrs={a.vr for a in P.accts.values()}; sh=list(W_.init); seen=[]
    for k,(a,x) in W_.ad.items():
        if a=='V': sh.append(x.j)
        if R.random()<.3: sh+=x.values()
    for p in W_.pl:
        for (k,_,_),y,N in zip(p.to,p.d.ys,p.fit):
            m='T' if k!='own' and W_.ad[k][0] in(None,'V') else R.choice('TO--')
            if m!='-': sh+=[N.pk,N.psi,N.rcm]
            if m=='T': h=X.hr(y.a.ek,y.a.pk,y.a.tau); sh+=[y.r,h,y.a.j]; seen+=[h,y.a.ek,P.H('he',y.a.ek)]
            if m=='T' and k!='own' and W_.ad[k][0] in(None,'V'): sh.append(next(m_ for c,(e,m_) in P.kem.items() if W_.call[m_][0]=='kcoin' and W_.call[m_][1][2]==ncm(P,N))); sh+=y.a.values()
        for N in [p.ret,p.d.chg(0)]+p.void:
            if R.random()<.3: sh+=[N.pk,N.psi,N.rcm]
        for f in p.f.values(): sh+=f.As+[f.cmx]+[x for q in f.pairs for x in q]+list(f.memo)+([f.ot] if P.R.eo else [])
    sh+=[P.nf(nmk(P,N),3) for *_,N in W_.lst]; tested=[x.pk for a,x in W_.ad.values()]; big=lambda x:[] if sm(x) or x==X.par else [x]; K=set(sh); op=set(); ch=True
    while ch:
        ch=False
        for v,(t,a) in W_.call.items():
            if v not in op and all(y in K or y%B128 in K for x in flat(a) for y in big(x)): op.add(v); K.add(v); ch=True
    for v,(t,a) in W_.call.items():
        if t=='eta': W_.call[v]=('eta',())   # a coin of the plan
    idx={v%B120:v for v,(t,a) in W_.call.items() if t in('mkey','sco')}; rep={v for v,(t,a) in W_.call.items() if t=='eta'}; bad=set(); H_=hops(P,W_,K); pads=collections.Counter(W_.xor[y][0] for y in set(sh) if y in W_.xor)
    for name,tp in perm(H_):
        live=set(); st=sh+tested; masked=set()
        while st:
            v=st.pop()
            if sm(v) or v in live: continue
            live.add(v)
            if v in W_.xor:
                q,x,fs=W_.xor[v]; st.append(q)
                if q not in rep or pads[q]>1: st+=fs; masked|=set(fs)
            elif v in W_.call:
                if v not in rep: st.extend(flat(W_.call[v][1]))
            elif v%B120 in idx: st.append(idx[v%B120])
        calls=[v for v in live if v in W_.call and v not in rep]
        if tp is None:
            for v in calls:
                t,a=W_.call[v]
                if t in('kct','kK') and a[1] not in K:
                    rep.add(v)
                    if a[1] not in rep or not set(W_.call[a[0]][1])<=rep: bad.add(('KEM','coins not uniform'))
            continue
        mine={v:W_.call[v][1][i] for v in calls for t,i,ok in tp if W_.call[v][0]==t and W_.call[v][1][i] not in K and ok(W_.call[v][1],W_.call[v][1][i])}; keys=set(mine.values()); cnt['keys']+=len(keys)
        for k in keys:
            if k in W_.call and k not in rep: bad.add((name,'not uniform'))
            if k in masked: bad.add((name,'under a live pad'))
            if k in tested: bad.add((name,'read'))
        for v in calls:
            a=flat(W_.call[v][1])
            if v in mine: a.remove(mine[v])
            if keys&set(a): bad.add((name,'feeds',W_.call[v][0]))
        rep|=set(mine)
    for v in sh+tested:
        cnt['roots']+=1; v=W_.xor[v][0] if v in W_.xor else v
        if v in W_.call and v not in op and v not in rep and v not in seen and W_.call[v][0]!='kek': bad.add(('left',W_.call[v][0]))
    return bad
C=collections.Counter; c=C(); n=int(sys.argv[1]); print('order as listed',dict(C(x for s in range(n) for x in run(s,lambda h:h,c))),dict(c),flush=True)
mv=lambda a,b:lambda h:(lambda x,r:r[:[y[0] for y in r].index(b)]+[x]+r[[y[0] for y in r].index(b):])(next(y for y in h if y[0]==a),[y for y in h if y[0]!=a])
for a,b in(('part','s1'),('KEM','ovk'),('ss','KEM'),('mu','ss'),('xi','mu'),('eta','eta1'),('ze','th'),('rcm','nk'),('kap','rk'),('sd','xi')): print('move',a,'before',b,sorted(set(x for s in range(40) for x in run(s,mv(a,b),C())))[:2])
print('omit:',[y for y in 'seed s1 s2 sk part vr hk ck fil ik ovk xk ss mu eta1 eta th nk hn mk chi ze ga rk s xi sd rcm kap'.split() if not any(run(s,lambda h:[z for z in h if z[0]!=y],C()) for s in range(30))],'leave no mark')
