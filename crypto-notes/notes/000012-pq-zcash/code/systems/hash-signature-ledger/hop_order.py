# Order of the PRF hops on the term graph of random plays (no job, no corruption; openings right after the plan).
from privacy import *
HOPS=[('sk',[('key',0)]),('vr',[('key',0)]),('hk',[('co',0)]),('nk',[('nk',0),('mk',0)]),('hn',[('pk',1)]),('mk',[('nf',0)]),('ze',[('rng',0)]),('ga',[('rk',0)]),('rk',[('cell',0)]),('s',[('pad',1)]),('rcm',[('own',0)]),('kap',[('cm',0)])]
def run(seed,hops,cnt,dead=False):
    R=random.Random(seed); s=World((),seed,C=R.choice([1,2,3])); P=s.P; G=Chain(P); ad=[(a,k) for a in s.acc for k in (0,1)]; own={a.pk(k):(a,k) for a,k in ad}; notes=[]; plans=[]; tested=set(own)
    for st in range(18):
        x=R.random(); kw=list(s.place)
        if x<.15: a,k=R.choice(ad); s.show('addr',a.pk(k))
        elif x<.3:
            c=[p for p in own if s.known(p)]
            if c: notes.append(Note(pk=R.choice(c),v=R.randint(0,9),psi=R.choice(kw+[7]),rcm=R.choice(kw+[8])))
        elif x<.6:
            a=R.choice(s.acc); q=rplan(R,s,a,[(own[N.pk][1],N) for N in notes if N.pk in own and own[N.pk][0] is a],list(own)+[55])
            z=s.z()
            if q is None: continue
            try: pl=a.plan(*q,z=z)
            except Refuse: continue
            plans.append(pl); tested|=set(pl.rd)|{ncm(P,N) for _,N in q[0]}
            for N in pl.outs()+[pl.chg(0)]:
                notes.append(N)
                if R.random()<.3: s.show('open',N.pk,N.v,N.psi,N.rcm)
        elif x<.85 and plans: pl=R.choice(plans); fee=R.randint(0,pl.fn[3]); notes.append(pl.chg(fee)); s.show('rel',s.body(pl.form(G,0,fee,e=R.randint(0,3))))
        elif notes: N=R.choice(notes); a,k=R.choice(ad); tested|={ncm(P,N)}|{P.nf(nmk(P,a.full(k,N)),f) for f in range(3)}
    roots=tested|set(s.place); rep=set(); bad=set()
    for name,tp in hops:
        live=set(); st=list(roots)
        while st:
            v=st.pop()
            if v in live or not s.node(v): continue
            live.add(v)
            if v in P.inv and v not in rep: st.extend(flat(P.inv[v][1]))
        if dead: live=set(P.inv)|s.atoms
        calls=[v for v in live if v in P.inv and v not in rep]
        mine={v:P.inv[v][1][i] for v in calls for t,i in tp if P.inv[v][0]==t and not s.known(P.inv[v][1][i]) and (name not in('sk','vr') or (P.inv[v][1][i] in s.atoms)==(name=='sk'))}
        keys=set(mine.values()); cnt['keys']+=len(keys)
        for k in keys:
            if k not in s.atoms and k not in rep: bad.add((name,'not uniform'))
            if k in roots: bad.add((name,'read'))
        for v in calls:
            a=list(flat(P.inv[v][1]))
            if v in mine: a.remove(mine[v])
            if keys&set(a): bad.add((name,'feeds',P.inv[v][0]))
        rep|=set(mine)
    for v in roots:
        cnt['roots']+=1
        if s.node(v) and not s.opn(v) and v not in rep: bad.add(('left',P.inv[v][0]))
    return bad
C=collections.Counter; c=C(); print('order as listed',dict(C(x for s in range(600) for x in run(s,HOPS,c))),dict(c))
print('dead calls counted',dict(C(x for s in range(60) for x in run(s,HOPS,C(),True))))
for i in range(11):
    h=list(HOPS); h[i],h[i+1]=h[i+1],h[i]; print('swap',h[i+1][0],h[i][0],dict(C(x for s in range(40) for x in run(s,h,C()))))
for i in range(12): print('omit',HOPS[i][0],sorted(set(x for s in range(30) for x in run(s,HOPS[:i]+HOPS[i+1:],C())))[:3])
