# flat_directed.py: hand-written scripts for the model of flat_tables.py, each run with and without the
# stop or rule that it aims at. In 'owner no credit' and 'own name, other era' the worlds should agree.
from flat_tables import *
def go(cut,seed,script):
    T=Tab(seed);l=L(T,cut);f=F(T,cut);T.log=l.log;l.scan();n=[0]
    def step(mv,a,nm=()):
        n[0]+=1;l.t=n[0];T.log=l.log
        for B in nm:l.name(B)
        h=l.scan()
        if not h:o=getattr(l,mv)(*a);h=l.scan()
        if h:raise End('halt '+str(sorted(h)))
        T.log=None;o2=getattr(f,mv)(*a)
        if o!=o2:raise End('FAULT at '+mv)
        return o
    try:script(T,l,step);return 'equal'
    except End as e:return str(e)

def fo(a,cm1,E1,k,l):return dict(a=a,cm=[k,cm1,k+1],E=[0,E1,(k,(k,0,0,0))],y=0,id=0,l=l,fee=1,nf=[tuple(k+2+3*i+f for f in range(len(er(l)))) for i in range(3)])
def dep(T,l,s):
    for k in(('mA',0),('mn',(0,1)),('mb',(0,1))):T.t[k]=1
    pk,ek=s('Show',[(0,1),'pk'],[0]);s('Post',[-1,fo(7,T.H('cm',T.H('ow',55,pk),7,1,5),T.enc(ek,5,55,1,9),100,0)]);s('Post',[0,fo(8,1,(1,(1,0,0,0)),200,1)])
    p=s('Plan',[0,1,[1],[],3,2,0,0,True,[0,0,0]]);g=s('Rel',[p,1,2,1,0,True])[0];s('Post',[1,fo(9,2,(2,(2,0,0,0)),300,2)])
    assert s('Post',[2,dict(g,nf=[(n[0],900+i) for i,n in enumerate(g['nf'])])]);s('Scan',[0,3])
def tie(T,l,s):
    T.t[('cap',0)]=1;p=s('Plan',[0,-1,[],[],3,2,1,0,False,[0,0,0]],[0,1]);g=s('Rel',[p,-1,0,1,0,False])[0];T.t[('pd',1,g['a'])]=g['y']^3
    T.t[('H','pl',T.c('s*','cm',('tr',1,l.P[p]['eta']),g['a'],0,2))]=g['cm'][0];s('Post',[-1,g]);s('Scan',[1,0])
def nk(T,l,s):
    for u in((0,1),(0,2)):
        for k in('mn','mb','nk','bl'):T.t[(k,u)]=1
    T.t[('mA',0)]=1;pk,ek=s('Show',[(0,1),'pk'],[0]);e2=s('Show',[(0,2),'pk'])[1];c=T.H('cm',T.H('ow',55,pk),7,1,5)
    s('Post',[-1,fo(7,c,T.enc(ek,5,55,1,9),100,0)]);s('Post',[-1,fo(7,c,T.enc(e2,5,55,1,9),200,0)]);s('Scan',[0,1])
def pk_(T,l,s):
    T.t[('mA',0)]=1
    for k in('mn','mb'):T.t[(k,(0,1))]=1;T.t[(k,(0,2))]=0
    T.t[('hn',(0,2))]=T.c('H','nk',T.c('nk',(0,1)));T.t[('H','pl',T.c('s*','ak',(0,2)))]=T.c('H','ak',T.c('bl',(0,1)),T.c('kd',0))
    pk,ek=s('Show',[(0,1),'pk'],[0]);e2=s('Show',[(0,2),'pk'])[1];c=T.H('cm',T.H('ow',55,pk),7,1,5)
    s('Post',[-1,fo(7,c,T.enc(ek,5,55,1,9),100,0)]);s('Post',[-1,fo(7,c,T.enc(e2,5,55,1,9),200,0)]);s('Scan',[0,1])
def owner(T,l,s):
    T.t[('cap',0)]=1;T.t[('md',(1,1))]=0;p=s('Plan',[0,-1,[],[(('h',(1,1)),2,5)],3,2,1,0,True,[0,0,0]],[0,1]);s('Rel',[p,-1,0,1,0,True]);P=l.P[p];j=P['to'].index(('h',(1,1)))
    pk,ek=s('Show',[(1,2),'pk']);c=T.H('cm',P['ow'][j],77,1,2);s('Post',[-1,fo(77,c,P['E'][j],100,0)]);T.t[('H','ow',55,pk)]=P['ow'][j]
    s('Post',[-1,fo(77,c,T.enc(ek,2,55,1,9),200,0)]);s('Scan',[1,1])
def owner_uncredited(T,l,s):
    T.t[('cap',0)]=1;T.t[('md',(1,1))]=0;p=s('Plan',[0,-1,[],[(('h',(1,1)),2,5)],3,2,1,0,True,[0,0,0]],[0,1]);s('Rel',[p,-1,0,1,0,True]);P=l.P[p];j=P['to'].index(('h',(1,1)))
    pk,ek=s('Show',[(1,2),'pk']);c=T.H('cm',P['ow'][j],77,1,2);s('Post',[-1,fo(77,c,P['E'][j],100,0)]);T.t[('H','ow',55,pk)]=P['ow'][j]
    s('Post',[-1,fo(77,c+1,T.enc(ek,2,55,1,9),200,0)]);s('Scan',[1,1]);s('Scan',[1,0])
def keep(T,l,s):
    T.t[('cap',0)]=1;T.t[('mn',(1,1))]=0;p=s('Plan',[0,-1,[],[],3,2,1,0,True,[0,0,0]],[0,1]);pk,ek=s('Show',[(1,1),'pk']);a=l.P[p]['a'];g=fo(a,T.H('cm',T.H('ow',55,pk),a,1,2),T.enc(ek,2,55,1,9),100,0)
    s('Post',[-1,g]);s('Rel',[p,-1,0,1,0,True]);s('Post',[-1,dict(g,id=3)]);s('Tell',[0,1,True]);s('Tell',[1,1,True])
def unnamed(T,l,s):
    x=('z',)+T.pair((2,1),T.mk((2,1)),2);a=[0,-1,[],[(x,1,1)],3,2,1,0,False,[0,0,0]]
    s('Plan',a,[0]);s('Show',[(2,1),'pk'],[2]);s('Plan',a,[0])
def own(T,l,s):
    for k in(('mA',0),('mn',(0,1)),('mb',(0,1))):T.t[k]=1
    pk,ek=s('Show',[(0,1),'pk'],[0]);s('Post',[-1,fo(7,T.H('cm',T.H('ow',55,pk),7,1,5),T.enc(ek,5,55,1,9),100,0)]);s('Post',[0,fo(8,1,(1,(1,0,0,0)),200,1)])
    p=s('Plan',[0,1,[1],[],3,2,0,0,True,[0,0,0]]);g=s('Rel',[p,1,2,1,0,True])[0];s('Post',[1,fo(9,2,(2,(2,0,0,0)),300,2)])
    P=l.P[p];x=[y for y in P['in'] if y][0];i=P['in'].index(None);nf=list(g['nf']);nf[i]=tuple(x[3][5+d] for d in range(len(nf[i])))
    assert s('Post',[2,dict(g,nf=nf)]);s('Scan',[0,3]);s('Plan',[0,3,[1],[],3,2,0,1,True,[0,0,0]])
for nm,sc,ct in(('wrong second name',dep,'departs'),('tie',tie,'tie'),('nk',nk,'RepNk'),('Pk',pk_,'RepNk'),('owner',owner,'owner'),('owner no credit',owner_uncredited,'owner'),('keep',keep,'keep'),('unnamed',unnamed,'unnamed'),('own name, other era',own,'-')):
    print(nm,dict(collections.Counter(go(set(),z,sc) for z in range(100,150))),'| cut:',dict(collections.Counter(go({ct},z,sc) for z in range(100,150))))
