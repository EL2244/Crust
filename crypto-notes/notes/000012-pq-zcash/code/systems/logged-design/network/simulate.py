# simulate.py [rate..]: Poisson blocks, rival miners, mergers, cuts, hostile share. Ideal proofs; sizes from block_bytes.py, times from COST.
# Miners: F holds all bodies and seals directly, O merges for itself, B is bodiless and takes public mergers' objects, H is hostile.
import numpy as np, math, os, sys
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__))+'/../../../shared/logged-design'); import block_bytes as sz
# Input costs, read from the chain's timed runs: core-seconds of a block proof by its hash calls (proportional past the largest run), and seconds of a one-slot merge proof
# and of a four-slot one within a tree. A merger and a block prover have eight cores.
import re
CH=os.path.dirname(os.path.abspath(__file__))+'/../chain/'
runs=[(s,int(n),float(t)) for s,n,t in re.findall(r'TIME (\w) +(\d+) payments: proving ([\d.]+)',open(CH+'run_times.out').read())]
seal=sorted((n*(1856 if n>2 else 1819) if s=='Q' else 953+11.28*n,t) for s,n,t in runs); seal=[(c,max(t for _,t in seal[:i+1])) for i,(c,_) in enumerate(seal)]; seal+=[(8e6,seal[-1][1]*8e6/seal[-1][0])]
proofs=re.search(r'910 payments: (\d+) merge proofs',open(CH+'times.out').read())[1]; secs=re.search(r'TIME M +910 .*merging ([\d.]+)',open(CH+'run_times.out').read())[1]
COST=dict(seal=seal,one=float(re.search(r'one-slot merge proof.*proving s \S+ / (\S+)',open(CH+'times.out').read())[1]),node=float(secs)/int(proofs),mc=8,sp=8)
P0=dict(seed=1,F=847,memo=0,leafc=1792,pc=1769,topc=1901,headc=11.28,head=.31,leafKB=185.5,topKB=232,
 f=4,nu=30.1,r=8,root=64.125,dead=51,tn=COST['node'],P=10.,k=1,minb=2,jit=1.,net=1.,cad=10.,sp=COST['sp'],cap=1170,
 room=8192,Bmax=4e6,b0=64,age=30.,band=0,rebuild=True,q=0.,sh=dict(B=1.),hm='half',stop=False,solo=False,vict=.01,up=1)
TM=COST['seal']; SZ=[(e[0]*.96,sz.size(e[0],[0,0,0,0,0,1,0,0])/1e3) for e in sz.ENT]
def fin(p,nt,nh,nb):   # tops, heads, full pairs -> seal B, log B of the wrap, sites of the last list, wraps
    cap=p['cap'];fu=max(0,(nb-1)//cap) if not nt else nb//cap;nb-=fu*cap;c=p['pc'];st=p['leafc']
    u=np.array([nb==1,nb==2,nb>2,(nb>2)*sz.lg(max(nb,1)),0,0,sz.lg(max(nt,1)),p.get('Q',0)],float);b=nb*(c if nb<3 else st)+nh*p['headc']
    z=fu*sz.size(cap*st,[0,0,1,sz.lg(cap),0,0,0,p.get('Q',0)])
    if not nt: return z+sz.size(b,u),0,b,0
    f=lambda t,i:(sz.size(min(b+nt*t,2**21),u) if nb else sz.size(b+nt*t,u+np.eye(8)[i]))
    a,o=f(p['topc'],5),f(953+6*(nt>1)*4,4);w=385+28.4*nt
    return (z+o,w,b+nt*960,nt) if p.get('one',1) and o+w<a else (z+a,0,b+nt*p['topc'],0)
def ip(t,c,lg=False):
    x=np.log([a for a,b in t]);y=[b for a,b in t]
    return float(np.exp(np.interp(math.log(max(c,1)),x,np.log(y)))) if lg else float(np.interp(math.log(max(c,1)),x,y))
def shape(m,p):  # m live mask in slot order -> bytes of nodes, dead, roots; tops; nodes; depth
    if p.get('lists'): return fin(p,0,0,len(m))[0],int((~m).sum())*(p['F'] if p['q'] else 4),0,0,0,0
    f=p['f'];lv=m;nd=dd=rt=0;d=0
    while len(lv)>1:
        n=-(-len(lv)//f)*f;a=np.zeros(n,bool);a[:len(lv)]=lv;e=np.zeros(n,bool);e[:len(lv)]=True
        a=a.reshape(-1,f);e=e.reshape(-1,f);real=e.sum(1)>1;up=a.any(1);L=up&real;c=int(L.sum())
        nd+=c;dd+=int((e[L]&~a[L]).sum());rt+=(c if p['solo'] else -(-c//256));lv=up;d+=1
    return nd*p['nu'],dd*p['dead'],rt*p['r']*p['root'],int(lv.sum()),nd,d
class Lin:
    def __init__(s,p,ph,shard,rng): s.p=p;s.nx=ph;s.sh=shard;s.pend=np.zeros(0,int);s.seen=np.zeros(0);s.ob=[];s.free=0;s.cpu=0;s.up=0;s.rng=rng
    def add(s,ids,t): s.pend=np.r_[s.pend,ids];s.seen=np.r_[s.seen,t]
    def run(s,t1,G):
        p=s.p
        while s.nx<t1:
            t=max(s.nx,s.free);s.nx+=p['P']
            if t>=s.nx or t>=t1: continue
            ok=(G.kill[s.pend]>t)&~G.mined[s.pend];s.pend=s.pend[ok];s.seen=s.seen[ok]
            m=s.seen<=t
            if m.sum()<p['minb']: continue
            i=np.where(m)[0];i=i[np.argsort(s.seen[i])][:1024];ids=s.pend[s.rng.permutation(i)];k=np.ones(len(s.pend),bool);k[i]=False;s.pend=s.pend[k];s.seen=s.seen[k]
            sh=shape(np.ones(len(ids),bool),p);w=ip(TM,len(ids)*p['leafc'],True) if p.get('lists') else sh[4]*p['tn'];s.cpu+=w;s.up+=sh[3]
            s.free=t+w/p['mc']+sh[5]*p['tn'];s.ob.append([s.free+p['net'],ids,sh[3]])
    def tip(s,t,G):
        p=s.p;o=[]
        for rd,ids,tp in s.ob:
            m=~G.mined[ids]&(G.kill[ids]>t);n=int(m.sum())
            if n==0: continue
            if n<len(ids):
                a=shape(m,p)
                if p['rebuild'] and sum(a[:3])>p['band']*n: s.add(ids[m],np.full(n,t));continue
                tp=a[3]
            o.append([rd,ids,tp])
        s.ob=o
class G_: pass
def sim(**kw):
    p=dict(P0);p.update(kw);rng=np.random.default_rng(p['seed']);lam=p['lam']*(1+p['q'])
    gaps=rng.exponential(75,p['NB']);T=gaps.sum();n=rng.poisson(lam*T);G=G_();G.arr=np.sort(rng.uniform(0,T,n));G.mined=np.zeros(n,bool)
    junk=rng.random(n)<p['q']/(1+p['q']);G.kill=np.where(junk,G.arr+rng.uniform(5,30,n),1e18);pr=G.arr
    vic=rng.random(n)<p['vict'];mt=np.full(n,np.nan);k=p['k'];shard=rng.integers(0,k,n)
    pub=[Lin(p,rng.uniform(0,p['P']),j,rng) for j in range(k)] if ('B' in p['sh'] and not p['stop']) else []
    own=[Lin(p,rng.uniform(0,p['P']),None,rng) for _ in range(3)] if 'O' in p['sh'] else []
    ty=list(p['sh']);w=np.array([p['sh'][x] for x in ty]);pool=np.zeros(0,int);t0=0;lo=0
    cpu={x:0 for x in ty};by=dict(seal=0,node=0,dead=0,root=0);byt={x:[0,0] for x in ty};emp=0;bare=np.zeros(n,bool);pk=[];mx=0
    per=p['F']+p['memo'];room=min(p['room'],int((p['Bmax']-40e3)/(per+(100 if 'F' in p['sh'] and not p.get('least') else 45))))
    def seal(c):
        L=p['cap']*p['leafc'];fu=int(c//L);ta=c-fu*L
        return 1e3*(fu*ip(SZ,L)+(ip(SZ,ta) if ta else 0))
    def upm(nt,c,no=0):  # the sealer merges the tops on own roots if that is shorter
        if not p.get('up') or nt<2: return 0,c,nt,0
        u=max(1,-(-no//1400))  # S <= 2^14
        if nt<=u: return 0,c,nt,0
        a=list(shape(np.ones(-(-nt//u),bool),dict(p,solo=False)));a[0]*=u;a[4]*=u;c2=c-(nt-u)*p['topc']
        return (sum(a[:3]),c2,u,a[4]) if sum(a[:3])+seal(c2)<seal(c) else (0,c,nt,0)
    for g in gaps:
        t1=t0+g;hi=np.searchsorted(G.arr,t1);new=np.arange(lo,hi);lo=hi;pool=np.r_[pool,new]
        for L in pub+own:
            ids=new if L.sh is None else new[shard[new]==L.sh]
            L.add(ids,G.arr[ids]+rng.exponential(p['jit'],len(ids)));L.run(t1,G)
        win=ty[rng.choice(len(ty),p=w)];seenF=G.arr[pool]+rng.exponential(p['jit'],len(pool))+p['net'];sel=None
        for x in ty:
            if x=='H':
                if win=='H':
                    m=(seenF<t1-3)&(G.kill[pool]>t1)
                    m&= (rng.random(len(pool))<.5) if p['hm']=='half' else ~vic[pool]
                    ids=pool[m][:room];sel=([],ids)
                continue
            Ls=pub if x=='B' else ([own[rng.integers(3)]] if x=='O' else [])
            obs=sorted([o for L in Ls for o in L.ob],key=lambda o:o[0]);cov=np.full(len(pool),1e18)
            for o in obs:
                j=np.searchsorted(pool,o[1]);j=j[(j<len(pool))];j=j[np.isin(pool[j],o[1])];cov[j]=o[0]
            s=t0+p['net'];last=None;full=0;Lc=p['cap']*p['leafc']
            while s<t1:
                al=G.kill[pool]>s;inob=al&(cov<=s);br=al&(cov>s)&(seenF<=s)
                if x=='B' or (x=='O' and p.get('oall')): br&=(seenF<=s-p['age'])
                use=[o for o in obs if o[0]<=s];no=int(inob.sum())
                if no>room:
                    u=[];c=0
                    for o in use:
                        z=int((~G.mined[o[1]]&(G.kill[o[1]]>s)).sum())
                        if c+z<=room: u.append(o);c+=z
                    use=u;no=c
                b=pool[br];lim=min(room-no,p['b0'] if x=='B' else 1<<30)
                if len(b)>lim: b=b[np.argsort(pr[b])[:lim]]
                nt=sum(o[2] for o in use);c=nt*p['topc']+no*p['headc']+len(b)*p['leafc']
                ub,c,n2_,un=upm(nt,c,no);wr=0
                if n2_ and not p.get('lists'): y=fin(p,n2_,no,len(b));wr=y[3]*COST['one'];c-=y[3]*(p['topc']-960)
                if p.get('least'): nb=len(b);d=(nb*p['tn']/3*p['sp']/p['mc']+(lambda y:ip(TM,y[2],True)+y[3]*COST['one']*p['sp'])(fin(p,-(-nb//1024),nb,0) if nb else [0,0,1,0]))*(nb>0);lw=(nb*p['tn']/3)*(1-p['sp']/p['mc']);part=None
                elif c-full*Lc>Lc and x=='F': d=ip(TM,Lc,True);part=(full+1)*p['cap']   # full lists are kept
                else: d=ip(TM,max(c-full*Lc,1),True) if c>full*Lc else 0;part=None
                d+=un*p['tn']+wr;e=s+d/p['sp']+.05;cpu[x]+=(d+(lw if p.get('least') else 0))*min(1,(t1-s)/(e-s))
                if x=='B': bare[b]=True
                if e>t1: break
                if part: full+=1;bb=b[np.argsort(pr[b],kind='stable')[:part]];last=(s,[],bb) if (last is None or len(last[2])<part) else last;s=e
                else: last=(s,use,b);s=max(e,s+p['cad'])
            if x==win and last: sel=([(o[1],~G.mined[o[1]]&(G.kill[o[1]]>last[0])) for o in last[1]],last[2])
        if sel and p.get('least'): b=sel[1];u=-(-len(b)//1024);sel=([(y,np.ones(len(y),bool)) for y in np.array_split(b,u)] if len(b)>0 else [],b[:0])
        pk.append(len(pool));N=0
        if sel:
            c=len(sel[1])*p['leafc'];nt=len(sel[1]);cb=0;ids=[sel[1]]
            for o,m in sel[0]:
                if not m.any(): continue
                a=shape(m,p);by['node']+=a[0];by['dead']+=a[1];by['root']+=a[2];cb+=sum(a[:3]);c+=a[3]*p['topc']+m.sum()*p['headc'];nt+=a[3];ids.append(o[m]);mx=max(mx,sum(a[:3])/m.sum())
            ids=np.concatenate(ids);N=len(ids);nb=len(sel[1]);ub,c,n2,_=upm(nt-nb,c,N-nb);by['root']+=ub;cb+=ub;Y_=fin(p,n2,(N-nb)*(not p.get('lists')),nb) if c else None
            if Y_: by['root']+=Y_[1];cb+=Y_[1]
            if N: sb=Y_[0] if Y_ else 0;by['seal']+=sb;G.mined[ids]=True;mt[ids]=t1;byt[win][0]+=cb+sb;byt[win][1]+=N
        if N==0 and (seenF<t1-5).any(): emp+=1
        pool=pool[~G.mined[pool]&(G.kill[pool]>t1)]
        for L in pub+own: L.tip(t1,G)
        t0=t1
        if len(pool)>3000*p['lam']+20000: break
    M=G.mined.sum();wt=(mt-G.arr)[G.mined&~junk];wv=(mt-G.arr)[G.mined&vic&~junk]
    up=sum(L.up for L in pub)
    return dict(thr=round(M/t0,2),wait=round(wt.mean()),p95=round(np.percentile(wt,95)),vwait=round(wv.mean()) if len(wv) else None,empty=round(emp/len(pk),3),
      kept=round(per+sum(by.values())/M),parts={a:round(b/M) for a,b in by.items()},byty={a:round(per+b[0]/b[1]) for a,b in byt.items() if b[1]},worst=round(mx),
      sealer_ms={a:round(1e3*b/M) for a,b in cpu.items() if a!='H'},merger_ms=round(1e3*sum(L.cpu for L in pub)/M),own_ms=round(1e3*sum(L.cpu for L in own)/3/M),
      thinKB=round((up*p['topKB']+bare.sum()*p['leafKB'])/M+p['head']+per/1e3+.08,1))
def jobs():
    J=[];sp=COST['sp'];F=dict(F=1);O=dict(O=1)
    for lam,NB,mc,Ps in ((12.13,700,COST['mc'],(10,5,30)),(1,1500,2,(30,10,90))):
        A=lambda n,**k:J.append((lam,n,{'lam':lam,'NB':NB,'mc':mc,**k}))
        for P in Ps:
            A('own merging every %d s'%P,sh=O,oall=1,P=P,age=P+15,cad=min(P,10))
            if P in(10,30):
                for m in((8,) if lam<5 else (8,32)): A('one tree at sealing every %d s, %d cores'%(P,m),least=1,sh=F,cad=P,mc=m,up=0)
        P=Ps[0];u=dict(P=P,age=P+15);o=dict(oall=1,**u);v=dict(P=3*P,age=3*P+15);li=dict(lists=True,headc=0,head=0,tn=0,up=0)
        A('public merger',**u)
        for h in(.9,.7,.5): A('memos, no public merger, share with bodies %.1f'%h,sh=dict(O=h,B=1-h),stop=True,memo=1702,**o)
        A('memos, public merger',memo=1702,**u)
        A('own merging, signature in proof',sh=O,**o,F=667,headc=89.28,leafc=1536,pc=1536,head=10.9);A('own merging, four-slot tops',sh=O,**o,one=0)
        A('stage 2 direct',sh=F);A('stage 2 direct, reseal 30 s',sh=F,cad=30)
        Q=lambda n,**k:A('stage 1'+n,leafc=1856,pc=1819,cap=1129,Q=1,leafKB=186.9,**k)
        Q('',sh=F);Q(', reseal 30 s',sh=F,cad=30);Q(', memos',sh=F,memo=1702);Q(', 2 MB',sh=F,Bmax=2e6);Q(', .3 censor',sh=dict(F=.7,H=.3),hm='cens');Q(', .3 take half',sh=dict(F=.7,H=.3))
        for m,hs in((0,(.5,.3,.1)),(1702,(.9,.7,.5))):
            for h in hs: Q(', memo %d, share with bodies %.1f'%(m,h),sh=dict(F=h,B=1-h),stop=True,age=45,memo=m)
        for m in(0,1702):
            for h in(4,1): Q(', memo %d, sealer cores %d'%(m,h),sh=F,sp=h,memo=m)
        for h in(10,30,75): Q(", one sealer's lists every %d s"%h,mc=sp,P=h,age=h+15,**li)
        for n,hm in(('take half','half'),('censor','cens')): A('own merging, .3 '+n,sh=dict(O=.7,H=.3),hm=hm,**o);A('public merger, cuts kept, .3 '+n,sh=dict(B=.7,H=.3),hm=hm,rebuild=False,**u)
        for q in(.1,1): A('own merging, rivals %g'%q,sh=O,q=q,**o)
        for h in(.5,.3,.1): A('no public merger, share with bodies %.1f'%h,sh=dict(O=h,B=1-h),stop=True,**o)
        A('4 mergers',k=4,**u);A('4 mergers, slow clock',k=4,**v);A('16 mergers, slow clock',k=16,**v);A('own roots a node',solo=True,band=900,**u)
        A("4 sealers' lists, slow clock",mc=4,k=4,**v,**li)
        if lam>10: A('own merging, 2 MB',sh=O,Bmax=2e6,**o);A('own merging, memos',sh=O,memo=1702,**o)
    return J
def go(j):
    x=sim(**j[2]);f=lambda d:','.join('%s:%s'%y for y in d.items())
    return '%s %s | %s w%s/%s/v%s e%s k%s[%s] %s wo%s se%s m%s o%s kb%s'%(j[0],j[1],x['thr'],x['wait'],x['p95'],x['vwait'],x['empty'],x['kept'],'+'.join(map(str,x['parts'].values())),f(x['byty']),x['worst'],f(x['sealer_ms']),x['merger_ms'],x['own_ms'],x['thinKB'])
if __name__=='__main__':
    print('rate case | mined a second, w wait s mean/95%/victims, e empty blocks, k kept B [seal+node+cut+root], by miner, wo worst cover B, model ms a payment: se sealer, m merger, o own merging; kb KB a payment to a bodiless miner')
    J=[j for j in jobs() if len(sys.argv)<2 or str(j[0]) in sys.argv[1:]];J or sys.exit('no such rate')
    with Pool() as Z:
        for r in Z.imap(go,J): print(r,flush=True)
