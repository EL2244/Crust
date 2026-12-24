#!/usr/bin/env python3
# tails.py KIND:BLOCKS:TAIL[:TAIL..] ms=BUDGET [option=value..] : shape search for proofs of the recursive design; bytes, verifier calls, model time.
# KIND p payment upload, s seal, i inner, z release, w wide. TAIL: F or K (three words a symbol, one row), then A multipliers, N samples, K clear row, C clear fold; a digit fixes kappa_0.
# options: src (root of the radius: 2 Johnson, 3 cube root), unev, grp, iid (uneven groups, groups, one tree), codec, tag, acc (codecs), chain (chained states), ter (three-child nodes), deg3 (degree-3 adders), ns (salt words), wd (words a block), one, two (blocks beside one and two children), span (block counts tried)
import sys
from math import log2,ceil,sqrt,lgamma,log
from functools import lru_cache
from itertools import product
cd=lambda a,b:-(-a//b)
CH=0
st=lambda w:max(1,cd(w,8)) if CH else sum(cd(4+min(124,w-i),8) for i in range(0,max(w,1),124))
@lru_cache(None)
def sibg(q,e,d):
    O=lambda N:N*(1-(1-1/N)**q); N=2<<e; s=N-O(N)
    for i in range(d-1): s+=2*O(N)-O(2*N); N*=2
    return s
ob=lambda w:max(0,cd(w-4,8))      # output blocks beyond the state for w coin words
lc=lambda n,k:(lgamma(n+1)-lgamma(k+1)-lgamma(n-k+1))/log(2) if 0<=k<=n else -1e9
T=132; E=4; TAU=5; CD=3
@lru_cache(None)
def foldA(n,k,src,l0,prev):
    "least A with folds, ring, sample rounds >= T (src 2: Johnson radius, closed count after 2026/2056; 3: cube-root radius, a count with a proof of a few lines, at more bytes)"
    D=k-1; r=D/n; best=n
    if src==2:
        for e in range(2,11):
            m=1<<e; a=ceil(sqrt(r)*(1+.5/m)*n)
            if a>=n: continue
            L=n*(a-D)/(a*a-n*D)
            if 192-log2(8/3*n*(m+.5)**3/r+L*(2**(36 if k>1e5 else 31) if l0 else L*prev))>=T: best=min(best,a)
    else:
        a0=int((D*n*n)**(1/3))
        for a in range(a0-1,a0+64):
            if a**3>D*n*n and a<n:
                eta=(a**3-D*n*n)/n**3
                if 192-log2(8*n/eta)>=T: return a
    return best
def up(x,ok):
    s=1
    while not ok(x+s-1): s*=2
    lo,hi=x+s//2,x+s-1
    while lo<hi:
        m=(lo+hi)//2
        if ok(m): hi=m
        else: lo=m+1
    return hi
@lru_cache(None)
def rowA(n,c,mu,a):
    "hand-down step: threshold at the points, folds' threshold a, c cells; eps' = eps'' = 2^-133.2, chi round 132.1"
    j=next(j for j in range(E,999) if lc(n,E)-lc(j+1,E)<=64*E-192); eta=TAU*(log2(c+3*(3*mu+E))-191); x=max(a+j,ceil(sqrt(n*c))+j+1,c+2*j)
    L=lambda A,d:log2(n*(A-d+1)/(A*A-n*(d-1)))
    return up(x,lambda x:eta+1+max(2*(192+L(x-j,c+1)),4*(L(x,c)+133.2)+133.2)<=-132.1)
@lru_cache(None)
def pinth(n,k,w,rho,mm):
    r=rho-1; mu=1<<mm; k2=k+3*mu-1; top=rho*(64-log2(w))-lc(n,k+2*r+1); A=k+3*rho-2
    if A>=n: return None
    if top+lc(A-rho,k+r)<T:
        lo,hi=A,A+3000
        if top+lc(hi-rho,k+r)<T: return None
        while lo<hi:
            m=(lo+hi)//2
            if top+lc(m-rho,k+r)>=T+.001: hi=m
            else: lo=m+1
        A=lo
    return max(A,k2+r)-1
@lru_cache(None)
def samp(n,k,w,A,mm):
    "samples in F needed at threshold A: d = k+3mu-1, pair count b(rho)^2"
    de=3<<mm; d=k+de-1; b=lambda v:lc(n,d+v)-lc(A-v,d)
    rho=next((x for x in range(1,A-d) if b(x)-64*x<=-T-1.6),0)
    if not rho: return None
    r=rho-1; need=2*(b(rho)+.01+T+1.6)+T; s=0;l=0
    while s<need: s+=192-log2(d+de+2*r+w); l+=1
    return l
def iid(t,H):
    n=2**H; s=0; N=n
    while N>1.0001:
        P=max(N/2,1); o=lambda x:x*(1-(1-1/x)**t) if x>1 else 1; s+=N/P*o(P)-o(N); N=P
    return s
MS=3.1e-6;NONCE=7.3e-6;BLOCK=.034;MASK=60   # unit costs, from unit-costs/: ms a coded word, a nonce and a block, and the further words of a masked column
def opts(k,W,tw,thr,o,lam,last=None,w=0,tmax=99):
    "pareto options (ms, bytes + lam calls, info) of one level: W words a column, tw time words, thr(n) = Theta or None"
    out=[]; lg=k.bit_length()
    for d in range(max(6,lg-(9 if tmax>99 else 3)),13 if W>100 and tmax>99 else min(lg+9,19)):
        for g in range(12,24):
            NS=[(c<<d,0,1) for c in(16,18,20,22,24,26,28,30)] if o.get('iid') else [(0,0,1)]+([(0,1,3),(0,2,3),(0,2,5),(0,2,6),(0,2,7),(0,2,4),(0,1,2),(0,1,4),(0,1,5),(0,0,2),(0,2,8),(0,2,9),(0,2,10),(0,2,11),(0,2,12),(0,2,13),(0,1,6),(0,1,7),(0,0,3)] if o.get('grp') else [])
            if o.get('unev'): NS=[(0,e,-G) for e in(0,1,2) for G in range(1+(e==0),33 if e==0 else 17)]   # G groups, t mod G of them one point more
            for n0,e,q in NS:
                found=0
                for t in range(max(6,-q),tmax+1):
                    if q>0 and t%q: continue
                    s_=t//q<<e if q>0 else -q<<e; n=n0 or s_<<d; qs=[(j+1)*t//-q-j*t//-q for j in range(-q)]; ls=sum(x*log2(-q*x/t) for x in qs)
                    if q<0 and (n*(tw+16)*MS>900 or t>-q*14): break
                    if n<1.5*k or W>100 and tmax>99 and n>1<<19: continue
                    th=int(n*2**(-(T-g+ls)/t)); ex=[]
                    if last in('A','N'):
                        if th<k+20 or t>24: continue
                        for mm in (2,3,4,5):
                            if k%(1<<mm): continue
                            mu=1<<mm; k2=k+3*mu-1; bw=6*mm+3*(k>>mm); bc=mm*st(6)+st(3*(k>>mm)); kap=(w-1).bit_length()
                            if last=='A':
                                lo=int(lc(n,k)/64); rho=next((x for x in range(max(2,lo-12),lo+45) if (y:=pinth(n,k,w,x,mm)) and y<=th),0)
                                if not rho: continue
                                mp=(max(k+rho-1,k2)-1).bit_length(); lr=kap+mp-mm
                                ex.append((bw+k+rho+k2+1+6*lr,bc+st(k+rho)+ob(2*rho)+st(k2+1)+st(6)*lr,('A',rho,th+1,mm)))
                            else:
                                l=samp(n,k,w,min(th+1,3*k),mm)
                                if not l: continue
                                mp=(k2-1).bit_length(); lr=max(kap,mp-mm)
                                c=bc+st(3*l+1)+ob(4+6*l)+st(6)*lr+st(2*t)+ob(4+3*l)+st(k2+1)
                                ex.append((bw+3*l+1+k2+1+6*lr,c,(last,l,th+1,mm)))
                    else:
                        x=thr(n)
                        if x is None or x>th: continue
                        ex=[(0,0,None)]
                    if not ex: continue
                    sib=iid(t,log2(n)) if n0 else t//q*sibg(q,e,d) if q>0 else sum(sibg(x,e,d) for x in qs)
                    for bw,bc,inf in ex:
                        by=8*(t*W+bw)+32*sib-(o.get('codec',0) and last and t*{'A':16,'C':24,'K':8}.get(last,8) or 0); ca=t*(cd(W+1-o.get('tag',0),8)+d-1-o.get('ter',0)*((d-1)//3))+s_+cd(s_,16)-1+max(0,cd(cd(g+t*(d+e),64)-1,8))+bc
                        out.append((n*(tw+16)*MS+NONCE*2**g,by+lam*ca,by,ca,(d,t,g,n,n>>d,e,inf)))
                    found+=1
                    if found>=(3 if last in('A','N') else 1): break
    r=[];m=1e18
    for x in sorted(out,key=lambda x:x[:2]):
        if x[1]<m: r.append(x); m=x[1]
    return r
CA={}
def copts(key,*a,**kw):
    if key not in CA: CA[key]=opts(*a,**kw)
    return CA[key]
def shape(blk,words,zk,k0,plan,last,src,o,lam,cap,acc=1320):
    "plan: [(hand 'F' or log mu, kappa)], last in A N C (clear F row) or ('K', log mu) (clear K row)"
    R=cd(words,1<<8-k0); nb=(blk-1).bit_length(); ns=o.get('ns',8)*zk; k=blk<<8-k0
    fw=([6]*(nb+5)+[21,2295]+[9]*(nb+4)+[21] if k0==7 else [378]+[9]*(nb+8+zk)+[24] if o.get('deg3') else [189]+[6]*(nb+8+zk)+[18])+[6]*8+[3]*zk+[192]+[6]*k0+[6]*zk; key=zk*(R+2+ns) if ns else 0
    B=8*sum(fw)+acc-378*o.get('acc',0)+32+8*key; C=sum(map(st,fw))+4+3*(k0==7)+st(4+key); t0=BLOCK*blk; W=R+3*zk+ns; tw=R+zk*(3+ns+MASK*(R+11)/63); L=[]; ks=[]
    hs=[p[0] for p in plan]+[last[1] if last[0]=='K' else 'F']; prev=0; w=0
    for l in range(len(plan)+1):
        h=hs[l]; fin=l==len(plan)
        if h!='F':
            mu=1<<h; k=cd(k,mu)*mu; H=k//mu; N1=k+CD*mu+E-1; B+=8*(3*CD*TAU+6*h+3*H); C+=ob(4+3*TAU)+st(3*CD*TAU+6)+st(6)*(h-1)+st(3*H)+ob(4+3*E); t0+=k*2e-4
        if not fin:
            ka=plan[l][1]; al=8 if l+1==len(plan) and last in('A','N') else 1
            if hs[l+1]!='F': al=1<<hs[l+1]
            k1=cd(cd(N1 if h!='F' else k,1<<ka),al)*al; pad=k1<<ka
            B+=32+48*ka; C+=1+st(6)*ka
            if not(l+1==len(plan) and last in('A','N')): B+=32; C+=1
        else:
            pad=N1 if h!='F' else k
            if last=='C': B+=8*(3*k+1)+48*(k-1).bit_length(); C+=st(3*k+1)+st(6)*(k-1).bit_length()
            if last[0]=='K': B+=8*(N1+1)+48*(N1-1).bit_length(); C+=st(N1+1)+st(6)*(N1-1).bit_length()
        kk,pp,hh,pv=k,pad,h,prev
        if h=='F': thr=lambda n,kk=pp,l=l,pv=pv:foldA(n,kk,src,l==0,pv)-1
        else: thr=lambda n,kk=kk,pp=pp,hh=hh,l=l,pv=pv:rowA(n,pp,1<<hh,foldA(n,kk,src,l==0,pv))-1
        la=(last if last in('A','N','C') else 'K') if fin else None
        L.append(copts((k,pad,h,W,tw,l==0,la,src,lam,tuple(sorted(o.items()))),k,W,tw,thr,o,lam,la,w,63 if l==0 and zk else 400 if k0==7 else 99)); ks.append((k,W))
        if not fin: prev=pad; k=k1; w=W=tw=(3 if h=='F' else 1)<<ka
    cur=[(t0,0,B,C,())]
    for l in L:
        n=sorted((a[0]+f[0],a[1]+f[1],a[2]+f[2],a[3]+f[3],a[4]+(f[4],)) for a in cur for f in l if a[0]+f[0]<=cap); cur=[]; m=1e18
        for z in n:
            if z[1]<m-16: cur.append(z); m=z[1]
    def name(x):
        J=lambda v:','.join(map(str,v)); p=x[-1][6]; s=J([nb,R,1,zk,ns,1+2*o.get('ter',0),ks[-1][0]]+[y for ka,z in zip([k0]+[q[1] for q in plan],x) for y in (ka,)+z[:3]])+('/'+J(p[1:])+',1'*(p[0]!='A') if p else '')
        if o.get('iid') or o.get('grp'): s+='~'+J(z[4] for z in x)+('!'+J(z[5] for z in x))*o.get('grp',0)
        return s+'^256'*o.get('tag',0)+('%'+J([ks[0][0]]+[h for h in hs if h!='F']) if hs[0]!='F' else '')
    return [(round(x[0]),round(x[2]),x[3],blk,name(x[4])) for x in cur]
def best(blks,words,zk,K0,plans,lasts,src,o,t0,need,hs=(1,),acc=1320,lams=(0,20)):
    res=[]
    for blk,k0,p,la,lam in product(blks,K0,plans,lasts,lams):
        k=(blk<<8-k0)>>sum(x[1] for x in p)
        if not 90<=k<=(5000 if la[0]=='K' else 1300): continue
        res+=[x for x in shape(blk,words(blk) if callable(words) else words,zk,k0,p,la,src,o,lam,t0*max(hs)*1.004,acc) if need(x[2])<=blk]
    return [min((x for x in res if x[0]<=h*t0*1.004),key=lambda x:x[o.get('obj',1)],default=None) for h in hs]
if __name__=='__main__':
    w=sys.argv[1]; assert w[:2] in('p:','s:','i:','z:','w:'),'KIND is p, s, i, z or w'; O={x.split('=')[0]:int(x.split('=')[1]) for x in sys.argv[2:]}; CH=O.get('chain',0); ov=54*CH
    F1=[(('F',a),) for a in(4,5)]
    KL=[('K',m) for m in(4,5)]; K1=[((m,a),) for m in((8,9) if w[0]!='w' else (8,9,10,11,12)) for a in(4,5,6)]; KL+=[('K',6)]*(w[0]=='w'); src=O.pop('src',2); t0=O.pop('ms'); one=O.pop('one',2166); hs=(.8,1,1.25,1.5,2)
    M={'FA':((6,),F1,['A']),'FN':((6,),F1,['N']),'KA':((5,6),K1,['A']),'KN':((5,6),K1,['N']),'KK':((5,6),K1,KL),'FC':((6,),[(('F',4),('F',3)),(('F',3),('F',3)),(('F',4),)],['C'])}
    for nm in w.split(':')[2:]:
        K0,P,La=M[nm[:2]]; K0=(int(nm[2]),) if nm[2:] else K0; base=int(w.split(':')[1])
        if w[0]=='p': r=best(range(cd(base,64)*64,base+O.get('span',700),64),lambda b:O.get('wd',204),1,K0,P,La,src,O,t0,lambda c:max(base,O.get('two',368)-ov+2*c,one-ov+c),hs[:3],lams=(0,20))
        elif w[0]=='i': r=best([base],O.get('wd',204),0,K0,P,La,src,dict(O,obj=2),t0,lambda c:0,(.9,1,1.15),lams=(500,))
        elif w[0]=='z': r=best([base],O.get('wd',204),1,K0,P+[((7,4),),((7,5),)]*(nm[0]=='K'),La,src,O,t0,lambda c:0,(.83,1,1.33,1.66),lams=(0,5))
        elif w[0]=='w': r=best([base],212,0,(7,),P+[(('F',4),('F',4)),(('F',5),('F',4)),(('F',5),)]*(nm[0]=='F'),La,src,dict(O,obj=2),t0,lambda c:0,(.9,1,1.1),lams=(500,))
        else: r=best([base],O.get('wd',204),0,K0,P,La,src,O,t0,lambda c:0,hs[1:],lams=(0,))
        for x in r: print(nm,x,flush=True)
