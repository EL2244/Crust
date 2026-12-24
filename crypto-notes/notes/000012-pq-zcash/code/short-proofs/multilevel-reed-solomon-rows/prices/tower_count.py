# tower_count.py < towers: for each optimiser row, true row counts, bytes, modelled time, verifier work, and the errors of the counted rounds (points, folds, z, zeta, lists, names).
# Binomials: exact integers when the lower argument is at most 12000 for the leading terms (printed 'x'), else Robbins bounds in 60-digit decimals ('r'); sums in doubles with 0.01 bit of slack; Lambda by monotone cells.
import sys,re,math,numpy as np
from scipy.special import gammaln
from decimal import Decimal as De,getcontext
getcontext().prec=60
LAM=132;BF=.125e-9;HS=14e-9;GT=25e-9;B1=.6e-9;CP=.2e-9;XO=.6e-9;CM=.4e-9;CF=1.5e-9  # constants of the cost model, in seconds
l2=math.log2;cd=lambda a,b:-(-a//b);cl=lambda x:max(0,math.ceil(l2(x)-1e-12))
lf=lambda x:gammaln(np.asarray(x,float)+1)/math.log(2)
lc=lambda n,k:lf(n)-lf(k)-lf(np.asarray(n,float)-k)
lb=lambda n,A,d,v:lc(n,d+v)-lc(A-v,d)
def lse(x): x=np.asarray(x,float).ravel(); m=x.max(); return float(m+l2(np.sum(2.0**(x-m))))+.01
PI=De('3.14159265358979323846264338327950288419716939937510582097494')
def rf(n,up): # log2 n! bound
    if n<2: return De(0)
    n=De(n); return (n*n.ln()-n+(2*PI*n).ln()/2+(1/(12*n) if up else 1/(12*n+1)))/De(2).ln()
def LB(n,A,d,v): # rigorous upper bound on log2 C(n,d+v)/C(A-v,d)
    if d<=12000:
        a,b=math.comb(n,d+v),math.comb(A-v,d); s=a.bit_length()-b.bit_length()-70
        return l2(((a>>s if s>0 else a<<-s)+1)//b+1)+s,'x'
    return float(rf(n,1)-rf(d+v,0)-rf(n-d-v,0)-rf(A-v,0)+rf(d,1)+rf(A-v-d,1)),'r'
def J(n,a,k):
    if a<k: return 1e18
    best=float(lc(n,k)-lc(a,k)); den=n+k-1-2*a; j0=max(0,(n*(k-1)-a*a)//den+1) if den>0 else 0
    for j in (j0,j0+1,j0+2,j0+4,j0+8,j0+16):
        dd=(a-j)**2-(n-j)*(k-1-j)
        if j<k and dd>0: best=min(best,float(lc(n,j)-lc(a,j))+l2((n-j)*(a-k+1)/dd))
    return best+1e-4
def grid(m):
    g=[0]
    while g[-1]<=m: g.append(g[-1]+1+(g[-1]//12 if g[-1]>48 else 0))
    return g
def Lam(n,k,A,r,N,pb,lo,tgt): # log2 sum over types lo<=nu<=r; p(nu)=2^(-pb nu)
    v=np.arange(0,r+1); f=lb(n,A,N,v)-pb*v; bad=np.nonzero(f>tgt-l2(r+1)-8)[0]; v1=int(bad[-1])+1 if len(bad) else 0
    t=[lse(f[max(v1,lo):])] if max(v1,lo)<=r else []
    g=grid(v1)
    for d0,d1 in zip(g,g[1:]):
        for u0,u1 in zip(g,g[1:]):
            if d0+u0>=v1: break
            if d1+u1-2<lo: continue
            d,u=min(d1-1,r),min(u1-1,r); x=J(n,A-u,k+2*d)+float(lc(n,u0))-pb*(d0+u0)+l2((d1-d0)*(u1-u0)); t.append(x)
    return lse(t)
def sib(n,t): # mean number of siblings for t independent uniform leaves, shared paths
    s=0;m=n
    while m>=2: s+=m*((1-1/m)**t-(1-2/m)**t);m/=2
    return s
def GV(n,A,k): i=np.arange(k,min(A,k+4000)+1); return float(lc(n,A))-lse(lc(A,i)+lc(n-A,A-i))
gz=lambda a:max(0,math.ceil(LAM-128+l2(a)+1e-9)); nonce=lambda g:0 if g<=0 else 2 if g<=10 else 3 if g<=18 else 4
def eps1(n,k,A,e,rho,s,md):
    r=rho-1;N=k+e-1
    if md==4: assert e==2*rho-1 and A>=k+3*r+1; x,m=LB(n,A,N,rho); return x-30*s*rho,m
    assert r<=2*e-2 and A>=k+e+r
    x,m=LB(n,A,N,rho); t=[x-32*s*rho]
    if r>=e: om=np.arange(0,r-e+1); y=lb(n,A,k+om,2*om+1)-32*s*(e+om); y[0]=LB(n,A,k,1)[0]-32*s*e; t.append(lse(y))
    return lse(t),m
def deep(n,k,a,w,p,t0,l1=124,th=27): # quotient form, eta=1, L=32, D=4, packed, one set K; projection round ground 8 bits; sums in doubles
    d=k-1;m=a-d;wp=cd(w,4);s=np.arange(t0)[:,None];u=np.arange(min(t0,40))[None,:];mp=np.minimum(2*s+1,m-u);ep=lambda z:p*(np.log2(z+2*(p-1)+wp)-128)
    x=np.where(s+u<t0,lc(n,d+mp)-lc(a-u,d+mp)+32*(2*s+1-mp)-32*(s+u)+u*l2(n)-lf(u)+1.45*n/2**32+ep(d)/2+p*np.log2(1+s/d),-1e9)
    r=np.arange(t0);o=2*l2(n)-1+ep(r)+32*r+lb(n,a,d,r);mq=np.minimum(m,2*r+th+1);q=np.where(r+2<=m,lc(n,d+mq)-lc(np.maximum(a-r-2,m-mq),m-mq)+32*(2*r-mq+th+1)+np.log2(mq*(mq+1)/2+1)+ep(mq)+l2(p+1),1e9)
    return lse([2*lse(x)+2*(l1+1),l1+3+lse(np.minimum(o,q))]),lse([LB(n,a,d,t0)[0]-32*t0,-l1-3,-l1-1,-127.99])-.01-(LAM-l1)
nn=lambda t,d:t<<d if d<100 else (t*(d%100)<<d//100)>>3
def fold_err(n,k,R,gf,nv,A): # sampled folds: least fold error (in units of 1/q) with agreement <= A, R+3 pins
    best=None
    for f in range(2,9):
        for lL in range(2,41):
            Dd=2**gf>>f;Lm=int(2**(lL/2))
            if Dd<1: continue
            lp=3*(128+l2(Lm)-l2(Dd))-(R+3)*(128-l2(nv));th=sum(2.**min(200,128+lp/i) for i in range(1,R+1));lo,hi=math.isqrt(n*(k-1)),n
            while hi-lo>1:
                a=(lo+hi)//2;de=a*a-n*(k-1)
                if de>0 and n*(a-k+1)//de<=Lm: hi=a
                else: lo=a
            d=(A-hi)//R
            if d>=1 and A-2*R*d>=k:
                x=n/d+Dd+2+th
                if best is None or x<best: best=x
    return best
def seedb(rho,w,d0,n,A,Qb=64): # seed bound: best (bits, omega, d1, d2); the interpolation count is checked in exact integers
    best=(-1e9,);m=2
    while m<400:
        d1=(m*A-1)//d0;s1=d1*(d1+1)//2;sl=(d1+1)*m*A-d0*s1-n*(m*(m+1)//2)
        if sl>0:
            d2=2*rho*w*max(d1*sl,m*A*s1-d0*s1*(2*d1+1)//3)//sl+1;G=l2(max(2*(d0+1)*d2*n/(A-d0),n*w));best=max(best,(Qb*rho-l2((d2+1)*d1*d2)-(rho-1)*G-max(G,rho*l2(w))-1e-6,m,d1,d2))
        m=math.ceil(m*1.15)
    _,m,d1,d2=best;ka=2*rho;assert d1*w<=d2 and sum((m*A-d0*j)*math.comb(d2-w*j+ka,ka) for j in range(d1+1))>n*(m*(m+1)//2)*math.comb(d2+ka,ka)
    return best
def run(W,sh,mask=0,salt=0,verb=1):
    L=[(m[0],{a:int(b) for a,b in re.findall(r'([A-Za-z]+0? ?)(\d+)',m[1].replace('+',' ww').replace('t0 ','T'))},m[2]) for m in re.findall(r'([A-Za-z])\(([^)]*)\)[^ ]* ?(&?)',sh)]
    polys=[math.ceil(2**W/32-1e-6)];side=None;B=T=co=mu_=ca=0;worst=999;pend=[];out=[]
    for i,(c,p,sep) in enumerate(L):
        k,d,t,g,Th=p['k'],p['d'],p['t'],p['g'],p['Th'];n=nn(t,d);d=cl(n/t);A=Th+1;first=i==0;mr=mask*first;isd=sep=='&';src=[side] if isd else polys+[side]*(c=='B');lk=l2(k);mu=p.get('mu',1);H=k//mu
        w=cd(sum(cd(x,mu) for x in src),H);S=sum(src);w2=cd(cd(side,mu),H) if p.get('ww') else 0;s=p.get('s',0);bits={}
        if c=='B': w=sum(cd(x,k) for x in src)  # each tree has its own rows
        if c=='E': w*=p['m']
        if c in 'JSUAFIKE' and not first: w=cd(w,4)*4
        if c=='V': w=cd(w,2)*2
        wm=w+mr*(4 if c in 'JUAFIKE' else 6 if c in 'PMV' else 4+2*s);col=4*wm+salt*first;R=cl(wm+w2);nc=2*t+2+p.get('tau',0)*(c!='O')+p.get('tp',0)+p.get('ou',0)+2*p.get('ow',0)*p.get('ot',0)
        by={'root':32+50*(w2>0),'cols':t*(col+4*w2),'paths':round(32*sib(n,t))*(1+(w2>0)),'nonces':nonce(g)}
        tm=n*((wm+w2)*lk*BF+(cd(col,64)+1+(cd(4*w2,64)+1 if w2 else 0))*HS)+2**g*GT+(S+(side if w2 else 0))*CF
        bits['q']=g-l2((Th/n)**t+cl(nc)*2.**-128);v=2*t*(wm+w2);cn=0
        if not isd: # work to close the claims handed down
            for (tq,dd,Np,defer) in pend:
                assert c in 'PB' or (defer-16)//34<=R+cl(mu)+7*(i>1 and L[i-1][0]=='B')  # a deferred sum rides on the rounds below it; after folds it runs on into the next level
                if c=='P': v+=dd*Np*(l2(max(Np,2))/2+3)+tq*S; by['defer']=by.get('defer',0)+defer
                else: v+=(4*dd+4)*Np*(dd>0)+tq*(R+cl(mu)+(H if c in 'NOGDSKMV' else 0))
            above=pend;pend=[]
        if c in 'NOGD':
            e,rho,md=p['e'],p['rho'],p['md'];r=rho-1;N=k+e-1;k2=k+3*mu;assert k%mu==0 and k2+r-1<=Th and n<=2**32
            e1,m=eps1(n,k,A,e,rho,s,md);z=gz(H+r);bits['zeta']=z+128-l2(H+r-1)-1e-9;em=min(e,rho);w1=2**((cl(wm)+1)//2);nf=w1+cd(wm,w1) if md==4 else wm+2*w2
            by['rounds']=34*(R+cl(mu));by['h']=16*(H-1);by['nonces']+=nonce(z);tm+=2**z*GT
            cn=4*s*nf*em; ln=t*nf*em*s>1500000; v+=s*em*(nf+t*(1+(md==4))) if ln else t*nf*em*s
            if c=='G':
                bits['z'+m]=-e1;by['g']=4*s*N*(1+(w2>0));by['g2']=4*(k2-4);by['defer']=by.get('defer',0)+ln*(34*R+16);tm+=nf*s*((k+e)*(l2(e+1)*BF+CM/2)+4*e*XO+ln*t*e*CM/2);v+=t*(s*N*(1+(w2>0))+k2)
            else:
                dd,tau,tp=p['dd'],p['tau'],p['tp'];ov=p.get('ov',0);ou=p.get('ou',0)
                if ov==2: tau=ou
                if ov==3: dd=0
                kb=64 if s==2 else 32;Np=N if s==2 else s*N;pb=31*s if md==4 else 32*s;T0=J(n,A,k);pbit=128-l2(Np)
                tm+=N*(w*s*CM/2+(nf+1*(md==4))*s*l2(em+1)*BF+s*lk*B1)+dd*(N+tau*kb/32/s)*((15 if s==3 else s+4)*lk*B1+4*s*XO)+nf*s*em*4*XO+tp*N*s*2e-9+ln*t*nf*em*s*CM/2+(dd>0)*(N+tau*kb/32/s)*((1+(ov==1))*(s*lk*B1+4e-9+dd*(s*CM/2+1e-9))+(ov==1)*dd*4*s*XO)
                if c=='D': bits['z'+m]=-e1;side=s*N;info=''
                elif ov in (2,3):
                    bits['z'+m]=-e1;info='';cn+=kb//8*dd*(Np+tau-1)
                    if dd>1: bits['xi']=tp*pbit+1-2*(dd-1)*l2((n-N+1)/(A-N+1))
                elif dd==0:
                    v0=next(x for x in range(1,60) if Lam(n,k,A,r,N,pb,x+1,-LAM-2)<=-LAM-2);lL=J(n,A-v0,k+2*v0);bits['z'+m]=-lse([e1,Lam(n,k,A,r,N,pb,v0+1,-LAM-2),2*lL-1-tp*pbit]);info=f' nu0 {v0} logL {lL:.1f}'
                else:
                    la=Lam(n,k,A,r,N,pb,0,T0);lL=(tau*dd*kb-LAM-1+float(lf(dd+1)))/(dd+1);bits['z'+m]=-lse([e1,la-lL,-LAM-1]);info=f' logJ {T0:.1f} Lam-J {la-T0:.3f} greedy {GV(n,A,k):.0f} name/J {(tau*kb+128*tp)/T0:.3f} cells/k {(s*N+k2)/k:.2f} s {s} response {4*s*N}'
                    if dd>1: bits['xi']=tp*pbit+1-2*(dd-1)*l2((n-N+1)/(A-N+1))
                    cn+=kb//8*dd*(Np+tau-1);assert Np+tau<2**32
                by['name']=16*tp+(tau*kb//8 if c!='O' else 0)
                if ov:
                    ok,ot,oh=p['ok'],p['ot'],p['oh'];on=nn(ot,p['od']);ce=s*N if ov in (2,3) else tau*kb//32;d2=p.get('ob',dd);ow=cd(cd(ce,ok),2)*2;assert oh+1>=ok and on<2**32;To=min(J(on,oh+1,ok),LB(on,oh+1,ok,0)[0])+(ov==1)*(dd-1)*l2((n-N+1)/(A-N+1))
                    f2=(lambda u:u*(128-l2(ow))+1-2*To) if ov in (3,4) else (lambda u:u*d2*kb-(d2+1)*To+float(lf(d2+1)))
                    bits['key2']=f2(ou);bits['qo']=g-l2((oh/on)**ot+cl(nc)*2.**-128);by['oroot']=32;by['ocols']=4*ow*ot;by['opaths']=round(32*sib(on,ot));by['oname']=ou*(16 if ov in (3,4) else kb//8);by['orounds']=34*cl(ow)*(ov>3)
                    to=on*(ow*l2(ok)*BF+(cd(4*ow,64)+1)*HS)+(ov in (3,4))*ow*(ok+ou)*(2e-9+4*l2(ok)*BF)+(ov>3)*ce*8e-9+(ov==5)*d2*ce*(5*l2(ce)*B1+4*XO+1.2e-9);tm+=to;ca+=ot*(cd(4*ow,64)+cl(on/ot)+1);v+=ot*(ow+ok)
                    if ov==1: cn+=kb//8*dd*(Np+tau-1);v+=(dd+5)*(Np+tau)
                    if ov in (3,4): cn+=32*(ok+ou);v+=(ok+ou)*(2*cl(ow)+l2(ok)+8)
                    if ov==5: cn+=kb//8*d2*(tau+ou);v+=(4*d2+4)*(tau+ou);bits['xi']=tp*pbit+1-2*(dd-1)*l2((n-N+1)/(A-N+1))-2*(d2-1)*l2((on-ok+1)/(oh+2-ok))
                    info+=f' | e {e} rho {rho} mu {mu} beta {dd} tau {tau} tp {tp} | oracle ov {ov} beta {d2} tau {ou} w {ow} k {ok} n {on} t {ot} Th/k {oh/ok:.2f} b/q {l2(on/oh):.2f} logJ {To:.0f} {to*1e3:.0f} ms'
                polys=([N]*s if c!='D' else [])+[k2];pend=[(2*t+tp+1,dd,Np+tau,ln*(34*R+16))]
                out.append(info)
        elif c in 'MV':
            e,rho,md,v0,gr,z=p['e'],p['rho'],p['md'],p['nu'],p['gr'],p['gz'];nr=R+cl(mu)-(c=='V');by['name']=32+48*first;by['rounds']=(32+nonce(gr))*nr+nonce(gr+2);by['h']=16*(H-1);by['nonces']+=nonce(z);tm+=(nr+4)*2**gr*GT+2**z*GT+(2+3*first)*S*CP;lm=l2(cl(6 if first else sum(x[0] for x in above)+2))  # merging coin in its own round, gr+2 bits
            if c=='V': # packed rows: height 2(r+c), c=2, r=rho-1; list at excess 16
                lL=J(n,A,k+4*mu+32);eh=lambda x:lL+l2(H+2*x+1)-128;lw=cd(wm,2);rho=next(x for x in range(max(4,rho-2),18) if x==17 or z-lse([eh(x),-seedb(x,lw,k+2*mu+x-2,n,A)[0]])>=LAM);ez=eh(rho);assert A>=k+6*mu+3*rho;bj=seedb(rho,lw,k+2*mu+rho-2,n,A)
                bits['ood']=2*(128-l2(lw*k))+1-2*lL;bits['rnd']=gr+127-lL;bits['gam']=gr+130-lL-lm;bits['z']=z-lse([ez,-bj[0]]);polys=[k+2*mu+rho-1]*2;tm+=(k+2*mu)*(w*(.625*CM+l2(rho)*BF)+6*lk*B1);pend=[(t+1,0,0,0)];v+=(t+1)*rho*lw;cn=16*rho;out.append(f' rho {rho} epsJ 2^-{bj[0]:.1f} m {bj[1]} d1 {bj[2]} d2 {bj[3]} logL {lL:.1f} mu {mu} gr {gr} gz {z}')
            else:
                kk=k+4*mu;N=kk+e-1;w1=2**((cl(wm)+1)//2);nf=w1+cd(wm,w1) if md==4 else wm;ln=t*nf*rho>1500000;tm+=N*(w*CM/2+nf*l2(rho+1)*BF+3*lk*B1)+nf*rho*4*XO+ln*t*nf*rho*CM/2;cn=4*nf*rho;v+=rho*(nf+t*(1+(md==4))) if ln else t*nf*rho
                lL=J(n,A,k+8*mu+2*v0);e1,m=eps1(n,kk,A,e,rho,1,md);bits['ood']=2*(128-l2(wm*k))+1-2*lL;bits['rnd']=gr+127-lL;bits['gam']=gr+130-lL-lm;bits['z'+m]=z-lse([e1,Lam(n,kk,A,rho-1,N,32-(md==4),v0+1,-LAM-2),lL+l2(H+v0+4)-128]);polys=[N];pend=[(t+1,0,0,ln*(34*R+16))];out.append(f' nu0 {v0} logL {lL:.1f} e {e} rho {rho} md {md} mu {mu} gr {gr} gz {z}')
        elif c in 'PQX':
            pp,t0=p['p'],p['T']
            while t0<3000 and deep(n,k,A,wm,pp-1,t0)[0]<=-LAM: pp-=1
            while deep(n,k,A,wm,pp,t0)[0]>-LAM: pp+=1+pp//2000
            a,b=deep(n,k,A,wm,pp,t0);z=gz(math.sqrt(2*k)+4);bits['pin']=-a;bits['proj']=-b;by['y']=16*pp;by['z']=4*(k-1);by['fold']=math.ceil(16*math.sqrt(2*k))+54;by['nonces']+=nonce(z)
            tm+=S*min(pp*.9e-9,12*lk*BF+4*CM)+2**z*GT;cn=48*pp;v+=t*pp*(w/4+3)+6*S
            if c!='P':
                by['z']=0;by['defer']=34*R+16;polys=[k-1];pend=[(t,0,0,0)]
                if c=='X':
                    ok,ot,oh,d2,ou=p['ok'],p['ot'],p['oh'],p['ob'],p['ou'];on=nn(ot,p['od']);ow=cd(4*pp,ok);by['y']=32+4*ow*ot+round(32*sib(on,ot))+4*ou+16*p['tp'];polys+=[4*pp];bits['key2']=ou*d2*32-(d2+1)*J(on,oh+1,ok)+float(lf(d2+1));bits['qo']=g-l2((oh/on)**ot+cl(nc)*2.**-128)
                    tm+=on*(ow*l2(ok)*BF+(cd(4*ow,64)+1)*HS)+d2*4*pp*(5*l2(4*pp)*B1+4*XO+1.2e-9)
        elif c in 'JUAFIKBE':
            if c=='B': by['paths']*=2;by['root']=96;tm+=1.5*n*HS
            m=p.get('m',1);R=max(1,cl(w/m)+mr if first or c=='B' else cl(w/4/m));NP=p['np'];tm+=n*w*l2(m)*BF;gf=p['gf'];by['pins']=16*NP*(R+1);by['rounds']=(32+nonce(gf+4))*R+3*(NP>0);tm+=(R+(NP>0))*2**(gf+4)*GT+NP*S*CP;polys=[4*k*m];cn=16*NP*cl(S);pend=above+[(t*m+NP,0,0,0)]
            if c=='B': bits['early']=2*(128-l2(cl(side)+1))+1-2*J(n,math.isqrt(n*(k-1))+1+(A-math.isqrt(n*(k-1)))//8,k)  # list at an agreement below A1
            if c in 'JKB' and verb: bits['fold']=132+gf-l2(fold_err(n,k,R,gf,cl(S),A-(c=='K')*(11+cd(n,65536))))
            if c in 'KE': sg=p['sg'];z=16;by['pins2']=64*sg+8+50*(not first);by['rounds']+=34*cl(mu);by['h']=16*(H-1);by['nonces']+=nonce(z);tm+=2**z*GT+3*2**14*GT+k*(4e-9*sg+8*lk*B1);polys=[k+4*mu+8];pend=[(t+sg+1,0,0,0)];cn+=16*sg+128;v+=60*(t+sg)+NP*(cl(S)+R)
        elif c=='S': by['g']=16*(k+p['rho']-1);by['h']=16*k;by['rounds']=34*cl(w//4)+2;tm+=256*GT;cn=32*p['rho'];v+=t*p['rho']*w/4;bits['z']=8-(LB(n,Th,k+p['rho']-1,p['rho'])[0]-(128-cl(w//4))*p['rho'])
        b=sum(by.values());B+=b;T+=tm;co+=cn;mu_+=v;worst=min(worst,*bits.values());ca+=t*(cd(col,64)+d+1)*(1+(w2>0))
        if verb: print(f"  {c}{'(side)' if isd else ''} w {w}+{w2} k {k} n {n} t {t} g {g} rate 2^{l2(k/n):.2f} Th/k {Th/k:.3f} b/q {l2(n/Th):.2f} (J {l2(n/k)/2:.2f}) | {b} B {by} | {tm*1e3:.0f} ms | coins {cn/1e3:.0f} KB prod {v/1e6:.2f}M | "+' '.join(f'{a} {x:.2f}' for a,x in bits.items())+(out.pop() if out else ''))
    vt=mu_*1e-6+co*XO*1e3+(ca+B/64)*60e-6
    print(f"W 2^{W}: {B} B, {T:.3f} s, least round {worst:.3f}, coins {co/1e6:.2f} MB, products {mu_/1e6:.2f} M, V about {vt:.1f} ms"); return B,T,worst
if __name__=='__main__':
    for ln in sys.stdin:
        m=re.match(r'W 2\^([\d.]+) (.*?)T [\d.]+: .*? s: (.*)',ln)
        if m: print(ln.split(':')[0],'| model',ln.split(':')[1]); run(float(m[1]),m[3],int(' mask=1' in ' '+m[2]),80*('salt=80' in m[2]))
