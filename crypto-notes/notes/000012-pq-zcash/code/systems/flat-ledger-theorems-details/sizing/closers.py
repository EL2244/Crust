#!/usr/bin/env python3
# Simulation of block provers ("closers") for S4. Blocks (mean 75 s) and payments (mean N per block) arrive as Poisson processes.
# C provers see the same payments, list up to 1,024 in order of arrival, and prove their open list again every tau seconds, each at its own phase. A random one supplies each block.
# rule 0: a mined block voids the lists that it touches. rule 1: a list may keep versions already mined. twin is the probability that a block brings a rival version into each list of the other provers.
# The table of S4 is the lines with rule 0 and tau 15. wait is the mean time to inclusion in seconds, and x is the work per payment mined, in slots.
# tipKB is the kB of block proofs per block, and kept B the on-chain bytes per payment mined, each for unique decoding, the cube-root bound, and polynomial multipliers on seven rounds.
# Sizes for unique decoding are those of shared/keccak-block-proof, by the entry of its level list; the other two come from the model. The work is a line through that prover's times.
import json,random,math,bisect,re,os
os.chdir(os.path.dirname(os.path.abspath(__file__)))
WORK,FIXED=.049,1.0   # core-seconds a slot and a list
PACE,LIST=.1*75/1024,.3   # assumed delay a slot (a tenth of the block interval at 1,024 slots) and a list, in seconds
BUILT={int(n):int(b)/1e3 for n,e,b in re.findall(r'^base, keyed, K = 256, (\d+) payments, entry base-(\d+): mean (\d+)',open('../../../shared/keccak-block-proof/means.out').read(),re.M) if n==e}
R=json.load(open('block_sizes.json')); T={}
for l,r,n,o in R: T.setdefault(l+r,[]).append((n,o[0]))
def S(k,n):
    if k=='PU': return BUILT[min(x for x in BUILT if x>=n)]
    n=-(-n//16)*16; t=T[k]; i=bisect.bisect_left([x for x,_ in t],n)
    if t[i][0]==n: return t[i][1]
    (a,x),(b,y)=t[i-1],t[i]; return x+(y-x)*math.log(n/a)/math.log(b/a)
def run(N,rule,tau,twin,nb=6000,C=3,seed=1):
    r=random.Random(seed); lam=N/75; t=0; arr=[]; na=r.expovariate(lam); mined=0   # payments 0..; mined = prefix length
    cl=[dict(fin=[],job=None,nxt=r.random()*tau,work=0) for _ in range(C)]
    st=dict(wait=0,pf=0,emp=0); sz={k:0 for k in T}
    def adv(c,to):
        while True:
            if c['job'] and c['job'][2]<=to:
                a,b,e=c['job']; c['fin']=[x for x in c['fin'] if not(a<=max(x[0],mined) and x[1]<=b)]+[(a,b)]; c['job']=None; c['nxt']=max(c['nxt'],e)
                if b-a>=1024: c['nxt']=e
            elif not c['job'] and c['nxt']<=to:
                s=c['nxt']; hi=bisect.bisect_right(arr,s); a=mined
                for x in sorted(c['fin']):
                    if x[1]-x[0]>=1024 and x[0]<=a<x[1]: a=x[1]
                b=min(hi,a+1024); c['nxt']=s+tau
                if b>a and not any(x[0]<=a and x[1]>=b for x in c['fin']):
                    n=-(-(b-a)//16)*16; c['job']=(a,b,s+LIST+n*PACE); c['work']+=n*WORK+FIXED
            else: return
    for _ in range(nb):
        t+=r.expovariate(1/75)
        while na<=t: arr.append(na); na+=r.expovariate(lam)
        for c in cl: adv(c,t)
        w=r.randrange(C); a=mined; use=[]
        for x in sorted(cl[w]['fin']):
            if x[0]<=a<x[1]: use.append(x[1]-x[0]); a=x[1]
        if len(arr)>mined and t-arr[mined]>tau+8: st['emp']+=(a==mined)
        st['wait']+=sum(t-arr[i] for i in range(mined,a)); st['pf']+=len(use)
        for n in use:
            for k in T: sz[k]+=S(k,n)
        old=mined; mined=a
        for i,c in enumerate(cl):
            f=[x for x in c['fin'] if x[1]>mined]; kill=lambda x:(rule==0 and x[0]<mined) or (i!=w and x[0]<mined and r.random()<twin)
            g=[x for x in f if not kill(x)]; dead=len(g)<len(f); c['fin']=g
            if c['job'] and (c['job'][1]<=mined or kill(c['job'])): c['job']=None; dead=True
            if dead or (rule==0 and mined>old): c['nxt']=t
    base={'PU':566,'PP':566,'LO':618}   # form and stub, bytes
    print('N',N,'rule',rule,'tau',tau,'twin',twin,'wait %.0f proofs %.2f stalled %.1f%% core-s/block/closer %.1f x%.1f'%(st['wait']/mined,st['pf']/nb,100*st['emp']/nb,cl[0]['work']/nb,cl[0]['work']/mined/WORK),
      'tipKB',[round(sz[k]/nb) for k in('PU','PP','LO')],'kept B',[round(base[k]+sz[k]*1e3/mined) for k in('PU','PP','LO')],flush=True)
for N in (1,10,75,910):
    for rule,tau,tw in ((0,15,0),(1,15,0),(1,15,1),(0,40,0),(1,40,0)): run(N,rule,tau,tw,nb=6000 if N<100 else 1500)
