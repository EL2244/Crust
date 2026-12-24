# Signers named by place: Leak's outputs do not read an unsent r; provers of actions do not learn the account.
from leak import *
J=lambda i:(1<<45)+i
def spoil(B):
    o=B.mv('name',1,0,2,[1,(J(1)|1,J(2),J(3))],5); rb,ub=o[0],o[1]
    o=B.mv('name',2,0,2,[0,(pub(rb),ub,J(4))],5); ra,ua=o[0],o[1]; pa=[x for x in o[-3:-1] if x!=J(4)][0]; n=len(B.lk.log)
    o=B.mv('name',3,0,2,[(pub(ra),ua,J(5)),1],5); pb=[x for x in o[-3:-1] if x!=J(5)][0]
    return B.H('vr',0,5,*([pa,pb] if pub(ra)<pub(rb) else [pb,pa])),B.lk.log[n:]
def remote(s):
    B=Both(s); B.mv('name',0,0,2,[0,1],5); B.mv('address',0,0); return any(m[0]=='open' and m[1]==0 and m[2][1]=='pk' for m in spoil(B)[1])
print('pk of the victim must be programmed at a move on another roster:',sum(map(remote,range(100))),'of 100',flush=True)
def unsent(s,rs,by):   # seed 2's r varies, all other r fixed; key moves only on rosters without seed 2
    R=random.Random(s); B=Both(s); h0=B.hl.keys
    def keys(d,ty,lb):
        B.cp.Rr=random.Random(repr((s,d,ty,lb,rs if d==2 else 0))); return h0(d,ty,lb)
    B.hl.keys=keys; ros={0:[0,1,3],1:[0,1,2],2:[0,1,2,3],3:[1,3]}; th={0:2,1:2,2:3,3:2}
    for i in R.sample(list(ros),4): B.mv('name',i,0,th[i],ros[i],5)
    c=chain([]); nt={}; pl=[]
    for i in ros: pk=B.mv('address',i,0)[0]; nt[i]=('w',pk,5,J(20+i),J(30+i)); c.lv.append(B.H('cm',B.H('own',nt[i][4],pk),nt[i][3],5))
    for t in range(20):
        m=R.choice(['plan','plan','release','job','loud','loud']); i=R.choice([0,1,2,2,2,3]); B.cp.Rr=random.Random(repr((s,t)))
        if m=='plan':
            sg=R.sample(range(len(ros[i])),th[i]); sg=[('m',ros[i][u]) for u in sg] if by else sg
            if B.mv('plan',t,i,('f',0),R.choice([2,4,5,5,5]),[(0,nt[i])],[(0,1),(0,0),(0,0),(0,0),(0,0)],3,0,sg,0,set())==[1]: pl.append((t,i))
        elif pl:
            p,i=R.choice(pl)
            if m=='release': B.mv('release',p,c,R.randrange(2),0)
            elif m=='job': B.mv('job',p,R.randrange(3))
            elif 2 not in ros[i]: f=R.choice(['jobs','request','view']); B.mv(f,i) if f=='view' else B.mv(f,p,R.randrange(3))
    return shape(B.lk.log)
for by in(0,1): print('by member' if by else 'by place','outputs depend on the unsent r in',sum(unsent(s,1,by)!=unsent(s,2,by) for s in range(120)),'of 120',flush=True)
def paired(s,side,mut):   # the sides differ in rosters, payers, signers and a renaming of addresses
    R=random.Random(s); B=Both(s); out=[]
    ros=[{0:(0,1,[0]),1:(0,2,[0,1,2]),2:(1,2,[1,2])},{0:(0,2,[3,4]),1:(2,1,[3]),2:(3,1,[3])}][side]
    if mut=='twin' and side: ros={0:(0,2,[3,4]),1:(0,2,[4,3]),2:(3,1,[3])}
    for i,x in ros.items(): B.mv('name',i,*x,5 if len(x[2])>1 else 0)
    grp=[[(0,0),(0,1),(1,0),(1,1),(2,0),(2,1)],[(1,7),(1,8),(0,7),(0,8),(1,5),(1,6)]][side]   # addresses 2g,2g+1 share an account on both sides
    c=chain([]); notes=[]; pl=[]; rel=[]; pk={}
    for t in range(26):
        m=R.choice(['mint','mint','plan','plan','release','mine','job','job','open','list','credit','cache']); a=R.randrange(6); n0=len(B.lk.log); x=None
        if m=='mint': pk[a]=B.mv('address',*grp[a])[0]; n=('w',pk[a],5,J(100+t),J(200+t)); c.lv.append(B.H('cm',B.H('own',n[4],n[1]),n[3],5)); notes.append((a,n))
        if m=='plan':
            ins=[y for y in notes if y[0]//2==a//2][-2:][:R.randrange(3)]; py=[R.choice([0,R.randrange(6),R.randrange(6)]+[('w',u) for u in pk]) for _ in range(4-len(ins))]; br=R.choice([1,2,3,4,5]); lk=R.randrange(2)^side
            i=grp[a][0]; pay=[(pk[u[1]] if isinstance(u,tuple) else grp[u] if v or u else 0,v) for v,u in enumerate(py)]
            x=B.mv('plan',t,i,('f',t),br,[(grp[y[0]][1],y[1]) for y in ins],pay,grp[a][1],0 if ins else 70+t,list(range(ros[i][1])),lk,set())
            if x==[1]: pl.append(t); notes+=[(u,('o',t,v)) for v,u in enumerate(py) if isinstance(u,int)]+[(a,('c',t,0))]
        if pl and m=='release': x=B.mv('release',R.choice(pl),c,R.randrange(3),R.randrange(2)); x!=[0] and rel.append(x)
        if rel and m=='mine':
            y=R.choice(rel); pr=y[10:18]; c.lv+=pr[0::2]+[y[7]]; c.t0+=[(y[5],q) for q in pr[0::2]]; c.F+=[(y[5],q) for q in pr[0::2]]
        if pl and m=='job': x=B.mv('job',R.choice(pl),R.randrange(2))
        if notes:
            u,n=R.choice(notes); e=R.randrange(3)
            if m=='open': x=B.mv('open',n)
            if m=='list': x=B.mv('list',*grp[u],n,e)
            if m=='credit': x=B.mv('credit',*grp[u],n,c)
            if m=='cache': x=B.mv('cache',*grp[u],n,c,e)
        out.append((x if x in([0],[1]) else None,sorted(map(repr,[z for z in B.lk.log[n0:] if z[0]=='open'])) and len([z for z in B.lk.log[n0:] if z[0]=='open']),[z for z in B.lk.log[n0:] if z[0]!='open']))
    return shape(out)
for mut in('','twin'): print('two rosters of one account (control):' if mut else 'distinct accounts:','sides differ in',sum(paired(s,0,mut)!=paired(s,1,mut) for s in range(120)),'of 120',flush=True)
