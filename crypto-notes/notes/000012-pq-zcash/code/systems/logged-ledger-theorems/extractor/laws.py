# laws.py: attacker programs and controls (c_: one rule deleted) for the extractor; usage: laws.py N [names]
# The rules deleted: 1 heads, 8 held openings and 9 second slices are compared with the body; 2 sizes count cut slots; 3 the evaluation
# is tested under false native values; 4 a slot's kind; 5 Val; 6 Col; 7 Bad; 10 a slot's slices pass Check; 11 a node's messages meet its roots.
# Ratios are measured cost or chance over its bound. second256 is c_second with its rule kept.
import os,subprocess,sys
from concurrent.futures import ThreadPoolExecutor as E
K='pd pt pt2 pc pl pf ph pk pv ps pz phd pcut qo plt p2 pcl'.split()
def L(R=64,DL=1,ctl=0,**k):
    d=dict(pcut=.25,qo=1,pv=.4,ps=1,pz=.2); d.update(k); return [ctl,DL,6,10 if DL==1 else 212,R]+[d.get(x,0) for x in K]
d3=lambda x:dict(pd=x,pt=x,pt2=x)
A=dict(honest=L(),coins=L(R=8,pk=.3,pl=.3,pf=.5,ph=.3,ps=.3),digests=L(pk=.15,pl=.1,ps=.5,pf=.5,**d3(.05)),columns=L(pc=.06,ph=.2,pk=.1,ps=.5,pf=.5),heads=L(phd=.2,pv=.6),second=L(p2=1,pcut=0),climb=L(pcl=.08),
 toplies=L(pt2=1,pl=.7),topmiss=L(pt2=1,pl=.3,plt=.87),deep=L(pl=.75,qo=.5,ps=.5,**d3(.8)),mix=L(R=16,pc=.1,pl=.3,pf=.5,ph=.2,pk=.2,ps=.5,phd=.1,qo=.6,**d3(.1)),
 honest32=L(DL=32),toplies32=L(DL=32,pt2=1,pl=.7),lowlies32=L(DL=32,pt2=1,pl=.75,plt=.001,pcut=0,pz=0),mix32=L(DL=32,R=16,pc=.1,pl=.3,pf=.5,ph=.2,pk=.2,ps=.5,phd=.1,qo=.6,**d3(.1)))
A.update(c_head=L(ctl=1,phd=.2),c_held=L(ctl=8,phd=.2,pv=.8),c_second=L(ctl=9,p2=1,pcut=0,pv=0,pz=0,R=256),c_live=L(ctl=2,pcut=0,pz=0),c_live32=L(ctl=2,DL=32,pcut=0,pz=0,pt2=1,pl=.7),c_sum=L(ctl=3,pl=.4),c_kind=L(ctl=4,pv=.6,ps=0,pf=1),
 c_dev=L(ctl=5,pk=.15,pl=.1,ps=.5,pf=.5,**d3(.1)),c_col=L(ctl=6,pc=.1,ph=.2,pk=.1,ps=.5,pf=.5),c_bad=L(ctl=7,R=8,pk=.3,pl=.3,pf=.5,ps=.3),
 second256=L(p2=1,pcut=0,pv=0,pz=0,R=256),c_valid=L(ctl=10,pk=.3),c_root=L(ctl=11,**d3(.1)))
SEED={n:i+9*n.startswith('c_')+11*(n=='second256') for i,n in enumerate(A)}   # the first seed of each program, in thousands
N=int(sys.argv[1]); B='extractor'; names=sys.argv[2:] or list(A); T=10   # T seeds a program
def one(a):
    o=subprocess.run(['./'+B]+[str(x) for x in a],capture_output=True,text=True,check=True).stdout
    return {k:float(v) for k,v in (x.split('=') for x in o.split() if '=' in x)}
def worst(rs):   # largest cost ratio with its standard error over seeds
    b=(0,0,'')
    for a,d in (('devD','forks'),('devO','devOB'),('colD','colB'),('colO','colOB'),('filD','filB'),('filO','filOB'),('bud','Q'),('unc','colL'),('badL','bwL'),('badN','bwN')):
        D=sum(r.get(d,0) for r in rs)
        if D: x=sum(r.get(a,0) for r in rs)/D; se=(sum((r.get(a,0)-x*r.get(d,0))**2 for r in rs)*len(rs)/(len(rs)-1))**.5/D; b=max(b,(x,se,a))
    return '%.2f+-%.2f %s'%b
for n in names:
    with E(int(os.environ.get('JOBS',os.cpu_count()))) as p: rs=list(p.map(one,[[1000*SEED[n]+s+1,N//T]+A[n] for s in range(T)]))
    z={}
    for r in rs:
        for k,v in r.items(): z[k]=z.get(k,0)+v
    g=lambda k:z.get(k,0); q=lambda a,b:'%.2f'%(a/b) if b else '-'; aL,aN=g('alL')/T,g('alN')/T
    print(n,'| trials %d cap %d used %d items %.1f expl %d event %d theft %d | failed steps %d %d %d %d %d %d %d wrong %d'%(g('N'),g('cap'),g('used'),g('items')/max(g('N'),1),g('expl'),g('any'),g('theft'),*[g('F%d'%i) for i in range(1,8)],g('wrongread')),
      '| D %d C %d pairs %d+%d head %d held %d 2nd %d ff %d wit %d'%tuple(g(k) for k in('D','C','pW','pC','phead','pheld','p2nd','ff','wit')),
      '| miss %d+%d ratio'%(g('misL'),g('misN')),q(g('misL'),aL*g('falL')),q(g('misN'),aN*g('falN')),'W',q(g('misL')+g('misN'),g('cw')),'noW',q(g('misL')+g('misN'),aN*g('cn')),
      '| bad',q(g('badL'),g('bwL')),q(g('badN'),g('bwN')),'unc %d'%g('unc'),q(g('unc'),g('colL')),'bud',q(g('bud'),g('Q')),'rd',q(g('rd'),g('rdB')),'dev',q(g('devD'),g('forks')),q(g('devO'),g('devOB')),'col',q(g('colD'),g('colB')),q(g('colO'),g('colOB')),'fill',q(g('filD'),g('filB')),q(g('filO'),g('filOB')),'ext',q(g('ext'),g('extB')),
      '|','mw/fw',q(g('mw'),g('fw')),'fw/cw',q(g('fw'),g('cw')),'| worst cost',worst(rs),'| recut %d cont %d full %d sim %d cut %d mark %d'%tuple(g(k) for k in('recut','cont','full','sim','cut','mark')),'runs %.3g'%g('runs'),flush=True)
