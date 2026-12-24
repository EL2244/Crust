# On-chain (kept) bytes per payment with and without a cap, counts of batches (tuples), nodes (lanes) and grinding tries,
# bytes by listed batches, the times of the cap from cap/times.out, and the fit of left-filled trees.
# Figures for the cap count one extra byte per bundle (848 for 847), as in cap_rows.py.
import os,re,sys
import numpy as np
sys.path.insert(0,os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../shared/logged-design'))
from block_bytes import *
from cap_size import cap_size
RATE=43.3    # million grinding tries a core-second (grind_rate.out)
# Times of the base, from the design's prototype: core-seconds at 910 payments for direct proofs, for the block proof over one tree and for all merges; seconds for one node
CHAIN=os.path.join(os.path.dirname(os.path.abspath(__file__)),'../../systems/logged-design/chain/')
T910={q:re.search(r'TIME %s +910 payments: proving ([0-9.]+).*merging ([0-9.]+)'%q,open(CHAIN+'run_times.out').read()).groups() for q in 'QM'}
DIRECT,BLOCK_PROOF,MERGES=float(T910['Q'][0]),float(T910['M'][0]),float(T910['M'][1])
NODE=float(re.search(r'four-slot merge proof.*proving s [0-9.]+ / ([0-9.]+)',open(CHAIN+'times.out').read())[1])

sm=lambda f,n,w:np.mean([f(m)/m for m in range(max(1,n-w),n+w+1)])
def keptJ(n,mu):
    T,nd,nb=tree(n,mu); c=cap_size(n,ceil(n*max(.44,nd/n)))[2]
    z=lambda p:size(c+n*(12+2*p),[0,0,0,0,0,1,0,0])
    return 16*66+245+10+544*nb+(1-PI)*z(0)+PI*z(1), nb, nd

for n in (910,75,16):
    print(n,'unsmoothed base/cap',[(mu,round(float(847+merged(n,S['N'],mu)/n),1),round(float(848+keptJ(n,mu)[0]/n),1),int(keptJ(n,mu)[1])) for mu in ('all',64,16,4,'solo')])
    print(n,'direct seals, stage 2 and stage 1',round(float(847+direct(n,S['N'])/n),1),round(float(847+direct(n,S['Q'])/n),1))
# a single fixed shape sized for n=910, used at small n
def fixed(n,mu,c):
    T,nd,nb=tree(n,mu); z=lambda p:size(c+n*(12+2*p),[0,0,0,0,0,1,0,0]); return 1311+544*nb+(1-PI)*z(0)+PI*z(1)
for n,w in ((75,12),(16,3)):
    for c in (cap_size(910,401)[2],cap_size(910,607)[2]): print(n,c,'fixed shape',[(mu,round(float(1+sm(lambda m:fixed(m,mu,c),n,w)-sm(lambda m:merged(m,S['N'],mu),n,w)),1)) for mu in ('all',64,16,4)])
# trees with even d, one pattern per tuple, contents only in pi=8 slots; tuples, lanes, grinding
B4=(10,20,14,14,14,9,18,17)   # grinding bits of the base's four-slot node (S10); V7' adds y in round 2 and x in the others
tries=lambda x,y:sum(2.**(b+(y if i==1 else x)) for i,b in enumerate(B4))/1e6
ADD={0:(2,2),2:(2,3),4:(3,4),6:(3,6),8:(4,8)}; TR={d:round(tries(*a),1) for d,a in ADD.items()}
print('million tries: base',round(tries(0,0),1),'by depth',TR,'share saved by three bits fewer in round 2',[round(1-tries(x,y-3)/tries(x,y),2) for x,y in ADD.values()])
up=lambda s:s-(-s//32)
def lev(T,st):
    while len(T)>1 or T[0][0]==8:
        if any(t[0]==8 for t in T):
            c=[t for t in T if t[0]==8]; o=[t for t in T if t[0]!=8]
            if len(T)<=4: G=[T];o=[]
            else: G=[c[i:i+4] for i in range(0,len(c),4)]
        else:
            G=[T[i:i+4] for i in range(0,len(T),4)]; o=[]
            if len(G[-1])==1: o=G.pop()
        d=next(d for d in TR if 2**d>=len(G)); S_=sum(max((g[c][0] for g in G if len(g)>c),default=0) for c in range(4)); ht=1+max(t[1] for g in G for t in g)
        assert S_*2**d<=2**15 and ht<=8,(S_,d,ht)
        st[0]+=1; st[1]+=len(G); st[2]+=TR[d]; T=[(up(S_) if up(S_)>8 else 9,ht)]*len(G)+o
    return T
def capt(n,mu):
    st=[0,0,0.]; mu=n if mu=='all' else mu; T=[]
    for i in range(0,n,mu):
        k=min(mu,n-i); T+= lev([(8,0)]*k,st) if k>1 else [(8,0)]
    T=lev(T,st); return st,T[0]
for n,w in ((910,90),(75,12)):
  for mu in ('all',64,16,4):
    ex=np.mean([544*(capt(m,mu)[0][0]-tree(m,mu)[2])/m for m in range(n-w,n+w+1)])
    s=capt(n,mu)[0]; print(n,mu,'J lanes Mtries',s,'base J nodes Mtries',tree(n,mu)[2],tree(n,mu)[1],1.5*tree(n,mu)[1],'extra core-s',round((s[2]-1.5*tree(n,mu)[1])/RATE,1),'extra B',round(ex,2))
print(910,'solo nodes, Mtries a node with and without a cap',tree(910,'solo')[1],TR[0],1.5,'extra core-s',round(tree(910,'solo')[1]*(TR[0]-1.5)/RATE,1))
print('seconds for a node alone in its batch',round(NODE+(TR[0]-1.5)/RATE,2))
# measured times of the cap, in seconds: all, the switch rounds (gradients, products, folds at the last point), the rest; the validator's folds and its other work
L=open(os.path.dirname(os.path.abspath(__file__))+'/cap/times.out').read().split('\n'); print(L[0])
ms=lambda l:{k.strip():float(v)/1e3 for k,v in re.findall(r'([a-z(][a-z0-9() ]*) ([0-9.]+),',l.split(':')[1])}
LIST=[tuple(map(int,x)) for x in re.findall(r'contents (\d+), batches (\d+)',open(os.path.dirname(os.path.abspath(__file__))+'/cap/sizes.out').read())]
for i in range(1,len(L)-2,3):
    p,v=ms(L[i+1]),ms(L[i+2]); sw=sum(p[k] for k in('gradients','gradients 1','switch','final folds'))
    print(L[i],'cap',round(p['all'],2),'switch',round(sw,2),'rest',round(p['all']-sw,2),*(['with the block proof',round(p['all']+BLOCK_PROOF,1)] if '910:' in L[i] else []),'validator folds',round(v['v folds'],3),'side',round(v['v side'],4),'equations',round(v['v equations'],4),
          'these three as a share of the charge in V10',round((v['v folds']+v['v side']+v['v equations'])/(.0004*(LIST[i//3][0]+LIST[i//3][1])+.0105),2))
# block proofs over a cap and its heads: measured lengths less the model's, and the prover's seconds
HERE=os.path.dirname(os.path.abspath(__file__))+'/cap/'
print('block proofs, measured less model',[round(int(b)-size(int(s),[0,0,0,0,0,1,0,0])) for s,b in re.findall(r'(\d+) sites, block proof (\d+)',open(HERE+'block.out').read())])
print('block proofs at 910, seconds',[round(float(x)/1e3,1) for x in re.findall(r'block 910.*prover (\d+)',open(HERE+'block_times.out').read())])
print('the base at 910: direct',DIRECT,'one finished tree',BLOCK_PROOF,'merging afresh',round(MERGES+BLOCK_PROOF,1),'a node in the tree',round(MERGES/tree(910,'all')[1],2))

# the number of listed batches from which a cap at 910 keeps more bytes than direct proofs
b,nb,_=keptJ(910,64); print('batches at which direct proofs are smaller',next(J for J in range(320) if 848+(b+544*(J-nb))/910>847+direct(910,S['N'])/910))
# tops left by mergers of 64, 16 and 4, and the nodes that join them
above=lambda mu:tree(910,mu)[1]-sum(own(min(mu,910-i),99)[1] for i in range(0,910,mu))
print('tops, nodes above them, core-seconds',[(mu,ceil(910/mu),above(mu),round(above(mu)*MERGES/tree(910,'all')[1],1)) for mu in (64,16,4)])
# grinding by fill
t=TR
def lad(n):
    a=b=0
    while True:
        n=-(-n//4); d=min(x for x in t if 2**x>=n); a+=t[d]; b+=1.5*n
        if n==1:return round(a),round(b)
print('grinding by fill',{n:lad(n) for n in(4,10,40,120,300,910)},'padded ladder M',sum(t[d] for d in(2,4,6,8)),'core-s',round(sum(t[d] for d in(2,4,6,8))/RATE,1))

# left-filled trees against the size bound S_0 and the height bound; extra tuples
for n,w_,Sm,hm in((30,2,2**11,5),(75,12,2**11,5),(140,10,2**11,5),(300,40,2**12,6),(910,90,2**15,8)):
    for mu in('all',30,16):
        if mu!='all' and mu>=n: continue
        R=range(n-w_,n+w_+1); o=[capt(m,mu) for m in R]
        print(n,mu,'extra B',round(np.mean([544*(a[0][0]-tree(m,mu)[2])/m for a,m in zip(o,R)]),2),'left-fill unfit',sum(a[1][0]>up(Sm) or a[1][1]>hm for a in o),'of',len(R))
