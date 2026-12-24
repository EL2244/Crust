# Random test of the weight inequality in the extraction proof of the cap: the weight of rows marked false is at most the
# sum of the charged terms, under worst-case flags; each control drops one charged term. Here w-1 = pi, Psi = So(pi) (alpha0=1).
import random
up=lambda S:S+-(-S//32)
def So(p):
    s=p
    while up(s)>p:s-=1
    return s
def trial(R):
    D=3;nodes=[];F=lambda e:hash(e)%2
    for h in range(1,D+1):
        for k in range(3):
            low=[l for l in nodes if l['h']<h]
            pi=[8 if(not low or R.random()<.3) else up(R.choice(low)['S'])+R.choice((0,0,3)) for _ in range(2)]
            l=dict(id=len(nodes),h=h,pi=pi,S=sum(pi),st=[]);
            for v in range(R.choice((1,1,2,3))):
                hd=[]
                for c in range(2):
                    if pi[c]==8:hd.append(('L',R.randrange(12)))
                    else:
                        ch=R.choice([x for x in low if up(x['S'])<=pi[c]]);s=R.choice(ch['st']);hd.append(('N',ch['id'],s[1],s[2]))
                l['st'].append((tuple(hd),R.randrange(2),tuple(F(e) if R.random()<.8 else R.randrange(2) for e in hd)))
            nodes.append(l)
    views=[]
    for v in range(R.randrange(2,7)):
        firm=R.random()<.7;rows={};par={};leaf={}
        def go(l,s):
            rows[l['id']]=s
            for c in range(2):
                if R.random()<.25:continue
                if firm:
                    e=s[0][c]
                    if s[2][c]!=F(e):continue
                    if e[0]=='L':
                        if e[1] not in leaf:leaf[e[1]]=(l['id'],c)
                    elif e[1] not in rows:
                        ch=nodes[e[1]];par[e[1]]=(l['id'],c);go(ch,(R.choice(ch['st'])[0],e[2],e[3]))
                elif l['pi'][c]==8:
                    b=R.randrange(12)
                    if b not in leaf:leaf[b]=(l['id'],c)
                else:
                    o=[x for x in nodes if x['h']<l['h'] and up(x['S'])<=l['pi'][c] and x['id'] not in rows]
                    if o:ch=R.choice(o);par[ch['id']]=(l['id'],c);go(ch,(None,R.randrange(2),None))
        t=R.choice(nodes[3:]);go(t,R.choice(t['st']));views.append((firm,rows,par,leaf,t))
    # extraction: walk each leaf up to the cap, recording which view supplies each slot
    need={};kids={};seen=set();lp={}
    for vi,(firm,rows,par,leaf,t) in enumerate(views):
        for b,x in leaf.items():
            if b in seen:continue
            seen.add(b);nm=('L',b);lp[b]=(x,vi)
            while True:
                kids.setdefault(x,[]).append((vi,nm))
                if x in need:break
                need[x]=dict(v=vi,par=par.get(x[0]),name=('N',x[0],rows[x[0]][1]),child=nm)
                if x[0] not in par:break
                nm=need[x]['name'];x=par[x[0]]
    pi=lambda x:nodes[x[0]]['pi'][x[1]];Ps=lambda x:0 if pi(x)==8 else So(pi(x))
    # slot states top-down: 't' true, 'm' missed, 'f' false; A holds the charged terms
    st={};A=dict(c=0,p=0,f=0,m=0,ch=0,own=0,aft=0);lhs=0;ev=0;sl={}
    for x in sorted(need,key=lambda x:-nodes[x[0]]['h']):
        u=need[x];firm,rows=views[u['v']][:2];P=u['par'];op=False;pair=False
        if P is None:src=(rows[x[0]][1],rows[x[0]][2]) if firm else None;key=('cap',u['v'])
        else:
            key=P;src=None
            if st[P]=='t' and need[P]['child']==u['name']:
                e=views[need[P]['v']][1][P[0]][0][P[1]];assert e[:3]==u['name'];src=e[2:]
        if src:
            hd=sl.setdefault(key,R.choice(nodes[x[0]]['st'])[0] if R.random()<.3 or not firm else rows[x[0]][0])
            pair=firm and hd!=rows[x[0]][0];op=hd[x[1]][:3]==u['child'] and src[1][x[1]]==F(hd[x[1]])
        ca=op and R.random()<.15
        if op and not ca and firm and not pair:st[x]='m' if R.random()<.15 else 't'
        else:st[x]='f';lhs+=pi(x);A['f']+=Ps(x)
        A['c']+=ca*pi(x);A['p']+=pair*pi(x);A['m']+=(st[x]=='m')*Ps(x);A['own']+=(not firm)*pi(x);ev+=ca+pair+(st[x]=='m')
    for x,k in kids.items():
        vs=sorted(set(v for v,_ in k))
        for a,b in zip(vs,vs[1:]):
            if views[a][0] and views[b][0] and views[a][1][x[0]][0][x[1]]!=views[b][1][x[0]][0][x[1]]:A['ch']+=Ps(x);ev+=1
            if not views[a][0]:A['aft']+=Ps(x)
    used={v for _,v in lp.values()};ev+=sum(not views[v][0] for v in used)
    # weight of slots from non-firm views is bounded by 2*D times the cap size of each such view
    capok=A['own']+A['aft']<=sum(2*D*views[v][4]['S'] for v in used if not views[v][0])
    # either some charged event occurs, or every leaf is reached through true slots
    end=ev>0 or all(st[x]=='t' and need[x]['child']==('L',b) for b,(x,v) in lp.items())
    s=sum(A.values());return lhs<=s,capok,end,{k:lhs>s-A[k] for k in A}
R=random.Random(1);n=200000;bad=[0,0,0];ctl={}
for i in range(n):
    a,b,c,d=trial(R);bad[0]+=not a;bad[1]+=not b;bad[2]+=not c
    for k in d:ctl[k]=ctl.get(k,0)+d[k]
print(n,'violations (weight sum, cap bound, event or all true):',bad,'controls (term dropped):',ctl)
