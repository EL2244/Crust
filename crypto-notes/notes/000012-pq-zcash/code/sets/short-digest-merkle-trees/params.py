# Integer parameters for each level of the tree. Evaluates the error terms of Theorem 1, and mean path bits by Lemma 1.
from math import log2,expm1,exp,ceil,e,comb,log
from shapes import leaf_work,blocks,SORT,BUDGET
def rice(N):  # min over k of 2+log2(y)+1/(e^y-1), y=N*2^k
    return min(2+log2(y)+1/expm1(y) for y in (N*2.0**k for k in range(-60,3)) if y<8)
def mm(w,u):
    lo,hi=8.,w*u+300.
    for _ in range(80):
        m=(lo+hi)/2
        if m*log2(m/e)>=w*u+128: hi=m
        else: lo=m
    return ceil(hi)
def solve(n0,h,q,w,g,Y0,B,th,X,f,cmax=2**15,slow=True,e1=2**-7,e2=2**-5,mode='s'):  # mode: s sorted, p positional, c positional with no collision allowed
    n=[n0*2**j for j in range(h+1)]; ev=[x*(1-(1-1/x)**q) for x in n]
    cnt=[n0-ev[0]]+[2*ev[j-1]-ev[j] for j in range(1,h+1)]
    m=[mm(w,n[h]*(1+Y0))]*h+[mm(w,1)]
    opts=[]; again=blocks(h,q)[1] if mode=='s' else 0   # the budget B covers calls, sorting and rebuilt blocks
    for j in range(h+1):
        blk=n[j]/2**f if j>h-f else n[j]; o=[]
        for s in range(150,340):
            # minimal work Wk=c*2^b; xi=1.002*expm1(th/n)*2^255/(Wk^2 2^s)<=X ; 2^128 m delta<=e1 ; 2^384 2^-g delta^2/6<=e2
            a=max((log2(1.002*(expm1(th/n[j])/X if mode!='c' else 1/.083))+255-s)/2, 128+log2(m[j]*n[j]*(1+Y0)/e1)-s, log2(n[j]*(1+Y0))-s+(384-g-log2(6*e2))/2,0)
            if a>45 or (a>0 and (j==h or not slow)): continue
            b=max(0,ceil(a-log2(cmax))); c=ceil(2**(a-b)*(1+1e-12)) if a>0 else 1
            bits=cnt[j]*(s if j==0 or mode!='s' else s-log2(blk)+rice(blk))+(ev[j]*(b+1/expm1(.5)) if b else 0)
            o.append((bits,n[j]*(c*2**b+(SORT if mode=='s' else 0))*(1+(again if j>h-f else 0)),s,c,b))
            if a==0: break
        opts.append(o)
    lo,hi=-60,5;best=None
    for _ in range(50):
        mu=(lo+hi)/2; ch=[min(o,key=lambda z:z[0]+2**mu*z[1]) for o in opts]
        if sum(z[1] for z in ch)>2**B and slow: lo=mu
        else: hi=mu;best=ch
    if best is None: return None
    hdr=3+11*(q-ev[0])+(q>8)*(1+q-ev[0]) if mode=='s' else 0; tot=sum(z[0] for z in best)+hdr
    dl=[log2(n[j]*(1+Y0)/(z[3]*2**z[4]))-z[2] for j,z in enumerate(best)]
    Xr=max(1.002*expm1(th/n[j])*2**(255-z[2])/(z[3]*2**z[4])**2 for j,z in enumerate(best))
    t=(expm1(Xr)/expm1(th*Y0) if mode!='c' else .083,max(2**(128+dl[j])*m[j] for j in range(h+1)),2**(384-g+2*max(dl))/6)
    return dict(bytes=tot/8,nodes=sum(cnt),bits=tot/sum(cnt),terms=t,P=log2(sum(x*z[3]*2**z[4] for x,z in zip(n,best))),V=log2(sum(min(q,n[j])*z[3] for j,z in enumerate(best))),mins=min(z[2] for z in best),maxs=max(z[2] for z in best),minsb=min(z[2]+z[4] for z in best),maxsb=max(z[2]+z[4] for z in best),lv=' '.join('%d/%d/%d'%z[2:] for z in best),th=th,X=X,z=[z[2:] for z in best],wide=max(2*best[j+1][2]+(best[j][4]+7 if best[j][4] else 0)+ceil(log2(best[j][3])) for j in range(h)),mass=max(2**(255-z[2])/(z[3]*2**z[4])**2/n[j]/Y0 for j,z in enumerate(best)))
def opt(n0,h,q,w,g,Y0,B,f,slow=True,mode='s',cmax=2**15):
    r=[solve(n0,h,q,w,g,Y0,B,round((X+log(12))/Y0,1),X,f,slow=slow,mode=mode,cmax=cmax) for X in (2,3,5,7,10,14,20,30)]
    return min((x for x in r if x and sum(x['terms'])<=1-2**-.2),key=lambda x:x['bytes'])
def show(tag,r): print(tag,'bytes %.0f nodes %.1f bits %.1f th %g X %g terms %.4f %.1e %.1e logP %.2f logV %.2f s %d..%d s+b %d..%d'%(r['bytes'],r['nodes'],r['bits'],r['th'],r['X'],*r['terms'],r['P'],r['V'],r['mins'],r['maxs'],r['minsb'],r['maxsb']));print('   ',r['lv'])
def kraft(kap,q,a): return next(D for D in range(300) if D+q-1+log2(comb(D+q-1,q-1))-log2(q)-log2(a//q)>=kap)
print('rice',[round(rice(x),3) for x in (4,5,6,7)],'nonce',1/expm1(.5))
v=.715;F=lambda v:-log(1-v)/v**2;print('f',F(v),1/((1-v)*v*v)+2*log(1-v)/v**3)
# rows of shapes.out
import ast,random
from code_params import algebraic_grinding
random.seed(1)
def eps1(n,r,k,e,s0,lq):  # first-round error of the underlying argument, exact binomials
    v=[log2(comb(n,k+e+s0))-lq*(s0+1),-lq*r*e]
    for j in range(1,min(r,s0//e+1)):
        for s in range(s0-j*e+1): v.append(log2(comb(n,k-1+(j+1)*(min(s,e-1)+1)+s))-lq*(j*e+s))
    m=max(v);return m+log2(sum(2**(x-m) for x in v))
def q99(n0,h,q,f,z,T=20000):  # simulated path bytes: mean, median, 99%
    o=[]
    for _ in range(T):
        c={random.randrange(n0<<h) for _ in range(q)};b=3+(q>8)
        for j in range(h,0,-1):
            N=(n0<<j)>>(f if j>h-f else 0);y=n0/8;p={x>>1 for x in c};b+=(11+(q>8))*(len(c)-len(p))
            b+=sum(z[j][0]-log2(N/y)+2+int(random.expovariate(y)) for _ in range(2*len(p)-len(c)))
            if z[j-1][2]: b+=sum(z[j-1][2]+int(random.expovariate(.5)) for _ in p)
            c=p
        o.append((b+(n0-len(c))*z[0][0])/8)
    o.sort();return sum(o)/T,o[T//2],o[int(.99*T)]
def quantum(n0,z):  # Section I: log2 queries to find n_j collisions at the cheapest level j, with large and small quantum memory
    lv=[(log2(n0)+j,s,log2(c)+b/2) for j,(s,c,b) in enumerate(z)]
    return min(w+2*l/3+s/3 for l,s,w in lv),min(.8*(w+l)+.4*s for l,s,w in lv)
def incomplete(n0,z):  # log2 probability that a quotient exceeds 255 or two digests of a level tie
    return log2(sum((n0<<j)**2/2**(s+1)+2*(n0<<j)*exp(-122) for j,(s,c,b) in enumerate(z)))
rows=[l.split(' ',4) for l in open('shapes.out')]
base={(a,b):int(t) for a,b,m,t,d in rows if m=='base'}
for W,t,m,tot,d in rows:
    d=ast.literal_eval(d[:d.index('}')+1]);tot=int(tot);B=BUDGET[t]
    n0,h,q,L,D,k,r,g,g1,Y0,pa=(d[x] for x in 'n0 H q L D k r gx g1 Y0 path'.split());n=n0*2**h
    e1=[eps1(int(n*(1+y)),r,k,d['e'],d['s0'],d['eta']*L)-g1 for y in ((Y0,1.1*Y0) if Y0 else (0,))]
    if m=='base': print('W',W,t,'base',tot,'path share %.2f'%(pa/tot),'eps1 %.1f'%e1[0]);continue
    gw=4.6*(2**g+2**g1)+algebraic_grinding(ceil(float(W)),D*L,128.2)[1]
    f,again=blocks(h,q); w=(r+1)*L; R={}
    left=lambda mo:log2(2**B-gw-n*leaf_work(r,L,k,True)*(1+(again if mo=='s' else 0)))
    for mo in 'spc':
        for sl in (1,0): R[mo,sl]=opt(n0,h,q,w,g1,Y0,left(mo),f,sl,mo)
    a=R['s',1];c13=opt(n0,h,q,w,g1,Y0,left('s'),f,1,'s',2**13);b=base[W,t]
    print('W',W,t,'n0,h,q',n0,h,q,'w',w,'g*',g1,'g',g,'k',k,'Y0',Y0,'f',f,'grind99 %.2f'%log2(gw),'tree share %.2f'%(2**(a['P']-B)),'256 path %.0f'%(a['nodes']*32),'base',b,
          'eps1 %.1f, at 1.1 Y0 %.1f (loss %.1f)'%(e1[0],e1[1],e1[1]-e1[0]),'kraftD',kraft(128.2-g,q,k-1))
    print('  path(bits)/proof/saving',{''.join(map(str,x)):'%.0f(%.1f)/%.0f/%.0f'%(y['bytes'],y['bits'],tot-pa+y['bytes'],b-tot+pa-y['bytes']) for x,y in R.items()},'s1 saves %.1f%%'%(100*(1-(tot-pa+round(a['bytes']))/b)))
    print('  widest inner input',a['wide'],'mass/Y0 %.2f'%a['mass'],'sim mean,median,99%%: %.0f %.0f %.0f'%q99(n0,h,q,f,a['z']),
          'cmax13 +%.0f B logV %.2f'%(c13['bytes']-a['bytes'],c13['V']),'total %.3f'%(2**-.2+sum(a['terms'])),'mem GB %.1f'%((4 if f else 3)*n/2**f*32/1e9),
          'rebuilt %.1f%%'%(100*again),'fast calls %.0f'%2**R['s',0]['V'],'incomplete %.1f'%incomplete(n0,a['z']),'quantum %.1f %.1f'%quantum(n0,a['z']))
    show(' slow',a);show(' fast',R['s',0])
    if (W,t)==('18.0','S'): first=128.2-g,k
print('kraftD of the first row with 30 queries',kraft(first[0],30,first[1]-1))
print('Theorem 2: 6 t^2 eta = 1/2 at %.1f,'%((128.2-log2(12))/2),'needs s+b >= %.1f;'%(128.2+63+log2(7)),'one 256-bit collision %.1f %.1f'%(256/3,.4*256))
# Theorem 4 at m = 2 and a = 1.3 sqrt(kN), with the least D: log2 of the bound, J, and the bound over N sqrt(N/k) with D = floor(beta y)
for ln,lk in ((24,10),(32,9),(70,24)):
    N=2**ln;k=2**lk;a=ceil(1.3*(k*N)**.5);m=2;J=(m*a-1)//(k-1);U0=(J+1)*m*a-(k-1)*J*(J+1)//2;U1=m*a*J*(J+1)//2-(k-1)*J*(J+1)*(2*J+1)//6
    bad=lambda D:D+2*J*D+(4*(k-1)*J*D+J)*N/(a-k+1)+J*N
    gam=1.69*m/(m+1);print('Theorem 4',ln,lk,'%.1f'%log2(bad(U1//(U0-3*N))),J,'%.1f'%(bad(int(gam/(3*gam-3)*m*a/(k-1)))/(N*(N/k)**.5)))
